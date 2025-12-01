-- Directed Graph file
-- Written by Sorrachai Yingchareonthawornchai

import Mathlib.Tactic
import Mathlib.Order.WithBot
import Lectures.Week08.API
import Std.Tactic.Do
open Std.Do


set_option tactic.hygienic false

variable {α β: Type*} [DecidableEq α] [DecidableEq β]

structure Edge (α β  : Type*) where
  id : β
  head : α
  tail : α
deriving DecidableEq

structure DirectedGraph (α β  : Type*) where
  vertexSet : Finset α
  edgeSet : Finset (Edge α β)
  incidence : ∀ e ∈ edgeSet, e.head ∈ vertexSet ∧ e.tail ∈ vertexSet

-- instance instDirectedGraphFintype : Fintype (DirectedGraph α β) := by sorry
namespace DirectedGraph

open Finset

/-- `V(G)` denotes the `vertexSet` of a graph `G`. -/
scoped notation "V(" G ")" => DirectedGraph.vertexSet G

/-- `E(G)` denotes the `edgeSet` of a graph `G`. -/
scoped notation "E(" G ")" => DirectedGraph.edgeSet G

abbrev InIncidentEdgeSet (G : DirectedGraph α β )( s : α) : Finset (Edge α β) := {e ∈ E(G) | e.tail = s}

/-- `δ_in(G,v)` denotes the `in-edge-incident-set` of a graph `G`. -/
scoped notation "δ_in(" G "," v ")" => DirectedGraph.InIncidentEdgeSet G v

abbrev inNeighbors (G : DirectedGraph α β )( s : α) : Finset α := {u ∈ V(G) | ∃ e ∈ E(G), e.head = u ∧ e.tail = s}

/-- `N_in(G,v)` denotes the `in-neighbors` of a graph `G`. -/
scoped notation "N_in(" G "," v ")" => DirectedGraph.inNeighbors G v

/-- `deg_in(G)` denotes the `in-degree` of a graph `G`. -/
scoped notation "deg_in(" G "," v ")" => #δ_in(G,v)
abbrev subgraphOf (H G : DirectedGraph α β) : Prop :=
  V(H) ⊆ V(G) ∧ E(H) ⊆ E(G)

scoped infix:50 " ⊆ᴳ " => DirectedGraph.subgraphOf

-- Vertex-induced subgraph
abbrev induce (G : DirectedGraph α β) (S : Finset α) : DirectedGraph α β where
  vertexSet := S ∩ V(G)
  edgeSet := { e ∈ E(G) | e.head ∈ S ∧ e.tail ∈ S }
  incidence := by aesop (add simp [G.incidence])


/-- A walk is an alternating sequence of vertices and incident edges.  For vertices `u v : V`,
the type `walk u v` consists of all walks starting at `u` and ending at `v`.
Note that this definition does not depend on the graph.
-/

inductive Walk (α β : Type*) : α → α → Type _
  | nil {v : α} : Walk α β v v
  | cons {u v w : α} (e : Edge α β)
         (h_tail : e.tail = u)
         (h_head : e.head = v)
         (rest : Walk α β v w) :
         Walk α β u w

scoped notation:50 "(" u "," v ")-Walk-("a "," b ")" => Walk a b u v

@[trans]
def Walk.append {u v w : α} : (u,v)-Walk-(α,β) → (v,w)-Walk-(α,β) → (u,w)-Walk-(α,β)
  | nil, q => q
  | cons e ht hh p, q => cons e ht hh (p.append q)

def Walk.InGraph (G : DirectedGraph α β) :  (u,v)-Walk-(α,β) → Prop
  | Walk.nil => u ∈ V(G)  --
  | Walk.cons e _ _ rest => e ∈ E(G) ∧ rest.InGraph G

example {H G u v} (h:H ⊆ᴳ G) (p : (u,v)-Walk-(α,β)) (hp: p.InGraph H): p.InGraph G := by
  induction' p <;> aesop (add simp [subgraphOf, Walk.InGraph])


def Reachable (G : DirectedGraph α β )(u v : α) : Prop := ∃ p : (u,v)-Walk-(α,β), p.InGraph G
def PreConnected (G : DirectedGraph α β ) : Prop := ∀ u v : α, Reachable G u v

section NegativeWeight

variable {R} [AddCommMonoid R] [InfSet (WithBot (WithTop R))] [LinearOrder R]

def Walk.weight [AddCommMonoid R] (w : Edge α β → R) : (u,v)-Walk-(α,β) → R
  | nil => 0
  | cons e _ _ p => w e + p.weight w

def ewdist (G : DirectedGraph α β) (w : Edge α β → R) (u v : α) : WithBot (WithTop R) :=
  sInf ((fun p : (u,v)-Walk-(α,β) ↦ ↑(p.weight w)) '' {p | p.InGraph G})

def SSSP_ewdist (G : DirectedGraph α β) (w : Edge α β → R) (s : α) : α → WithBot (WithTop R) := fun v ↦ G.ewdist w s v

#check SSSP_ewdist

def Bellman_Ford (G : DirectedGraph α β) (w : Edge α β → R) (s : α): TimeM (α → WithBot (WithTop R)) := do
  let mut dist: α → WithBot (WithTop R) := fun v ↦ if v = s then 0 else ⊤
  for i in [0:V(G).card - 1] do
    let dist' := dist
    dist := fun v ↦
      if h: δ_in(G,v) = ∅ then dist' v
      else
      have h1: (image (fun e ↦ dist' e.tail + ↑↑(w e)) δ_in(G,v)).Nonempty := by
        simp [Finset.nonempty_iff_ne_empty]
        trivial
      min (dist' v) (( δ_in(G,v).image (fun e ↦ dist' e.tail + (w e)) ).min' h1)
  return dist

theorem Bellman_Ford_correct (G : DirectedGraph α β) (w : Edge α β → R) (s : α): (Bellman_Ford G w s).ret = SSSP_ewdist G w s := by
  simp [Bellman_Ford, SSSP_ewdist]
  mvcgen

end  NegativeWeight

section Nonnegativeweight

-- This one requires that the addition is monotone
variable {R} [AddCommMonoid R] [InfSet (WithTop R)] [LinearOrder R] [CovariantClass R R (· + ·) (· ≤ ·)]

def ewdist_nonneg (G : DirectedGraph α β) (w : Edge α β → R) (u v : α) : (WithTop R) :=
  sInf ((fun p : (u,v)-Walk-(α,β) ↦ ↑(p.weight w)) '' {p | p.InGraph G})

def SSSP_ewdist_nonneg (G : DirectedGraph α β) (w : Edge α β → R) (s : α) : α → (WithTop R) := fun v ↦ G.ewdist_nonneg w s v

end Nonnegativeweight

end DirectedGraph
