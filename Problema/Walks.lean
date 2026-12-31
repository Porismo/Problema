import Problema.Rationals
/-!
Walks in a graph whose moves have costs. The definition lists all walks with a given number of
moves. The calculation never lists them. For every number of remaining moves it keeps, for each
node, how many walks there are and which of them is the first one with the least cost.
-/

namespace Problema.Walks

/-! ### Definition -/

/-- A move from one node to another. A node is an integer. Two equal moves are two choices. -/
structure Move (Cost : Type) where
  source : Int
  target : Int
  cost : Cost

/-- A walk: the positions of its moves in the list of moves, counted from 0, and its cost. -/
structure Walk where
  moves : List Nat
  cost : Rat

/-- All walks with this number of moves from a node to one of the nodes `ends`. First come the
walks that begin with the first possible move, then those that begin with the next one. -/
def walks (moves : List (Move Rat)) (ends : List Int) : Nat → Int → List Walk
  | 0, node => if node ∈ ends then [⟨[], 0⟩] else []
  | steps + 1, node => moves.zipIdx.flatMap fun (move, position) =>
    if move.source = node then
      (walks moves ends steps move.target).map fun walk =>
        ⟨position :: walk.moves, move.cost + walk.cost⟩
    else []

/-- What a question can ask about the walks. Walks and their moves are numbered from 0. -/
inductive Query where
  /-- How many walks there are. -/
  | count
  /-- The least cost of a walk. -/
  | least
  /-- The greatest cost of a walk. -/
  | greatest
  /-- The number of the first walk that has the least cost. -/
  | cheapest
  /-- The number of the first walk that has the greatest cost. -/
  | dearest
  /-- The cost of this walk. -/
  | cost (walk : Int)
  /-- The position, in the list of moves, of this move of this walk. -/
  | step (walk move : Int)

/-- The entry with this number, counted from 0. -/
def entry {α : Type} (xs : List α) (number : Int) : Option α :=
  if number < 0 then none else xs[number.toNat]?

/-- The number of the first walk with this cost. -/
def first (walks : List Walk) (cost : Rat) : Option Rat :=
  (walks.findIdx? (·.cost = cost)).map fun (number : Nat) => (number : Rat)

/-- The answer to a query. There is none if it needs a walk or a move that does not exist. -/
def Query.value (walks : List Walk) : Query → Option Rat
  | .count => some (walks.length : Rat)
  | .least => (walks.map Walk.cost).min?
  | .greatest => (walks.map Walk.cost).max?
  | .cheapest => (walks.map Walk.cost).min?.bind (first walks)
  | .dearest => (walks.map Walk.cost).max?.bind (first walks)
  | .cost walk => (entry walks walk).map Walk.cost
  | .step walk move => ((entry walks walk).bind fun walk => entry walk.moves move).map
      fun (position : Nat) => (position : Rat)

/-- The moves, if all costs are defined. -/
def defined (moves : List (Move (Option Rat))) : Option (List (Move Rat)) :=
  moves.mapM fun move => move.cost.map fun cost => ⟨move.source, move.target, cost⟩

/-- One answer for each query. There are none if a cost is undefined. No walk has a negative
number of moves. -/
def reading (moves : List (Move (Option Rat))) (ends : List Int) (start steps : Int)
    (queries : List Query) : List (Option Rat) :=
  match defined moves with
  | some moves =>
    queries.map (Query.value (if steps < 0 then [] else walks moves ends steps.toNat start))
  | none => []

/-! ### What the list contains

These theorems are not needed for a certificate. They confirm that the definition means what it
says: the list has exactly the walks, each one once, in dictionary order. -/

/-- The moves at these positions lead from the node to one of the nodes `ends`, each one from
where the move before it ended, and this is the sum of their costs. -/
def Leads (moves : List (Move Rat)) (ends : List Int) : Int → List Nat → Rat → Prop
  | node, [], cost => node ∈ ends ∧ cost = 0
  | node, position :: positions, cost => ∃ move rest, moves[position]? = some move ∧
    move.source = node ∧ Leads moves ends move.target positions rest ∧ cost = move.cost + rest

theorem listed (moves : List (Move Rat)) (ends : List Int) (steps : Nat) (node : Int)
    (walk : Walk) : walk ∈ walks moves ends steps node ↔
      walk.moves.length = steps ∧ Leads moves ends node walk.moves walk.cost := by
  induction steps generalizing node walk with
  | zero =>
    obtain ⟨positions, cost⟩ := walk
    cases positions <;> simp only [walks] <;> split <;> simp_all [Leads]
  | succ steps ih =>
    simp only [walks, List.mem_flatMap, Prod.exists, List.mem_zipIdx_iff_getElem?]
    constructor
    · rintro ⟨move, position, found, member⟩
      split at member
      · obtain ⟨rest, inner, rfl⟩ := List.mem_map.mp member
        obtain ⟨length, leads⟩ := (ih ..).mp inner
        exact ⟨congrArg (· + 1) length, move, rest.cost, found, ‹_›, leads, rfl⟩
      · simp at member
    · obtain ⟨positions, cost⟩ := walk
      rintro ⟨length, leads⟩
      cases positions with
      | nil => simp at length
      | cons position positions =>
        obtain ⟨move, rest, found, source, leads, rfl⟩ := leads
        refine ⟨move, position, found, ?_⟩
        rw [ite_eq_left source]
        exact List.mem_map.mpr ⟨⟨positions, rest⟩, (ih ..).mpr ⟨by simpa using length, leads⟩, rfl⟩

theorem ordered (moves : List (Move Rat)) (ends : List Int) (steps : Nat) (node : Int) :
    ((walks moves ends steps node).map Walk.moves).Pairwise (· < ·) := by
  induction steps generalizing node with
  | zero => simp only [walks]; split <;> simp
  | succ steps ih =>
    rw [walks, List.map_flatMap, List.pairwise_flatMap]
    constructor
    · rintro ⟨move, position⟩ _
      dsimp only
      split
      · rw [List.map_map]
        have := ih move.target
        rw [List.pairwise_map] at this ⊢
        exact this.imp fun less => List.cons_lt_cons_iff.mpr (.inr ⟨rfl, less⟩)
      · simp
    · have increasing : (moves.zipIdx.map Prod.snd).Pairwise (· < ·) := by
        rw [List.zipIdx_map_snd]
        exact List.pairwise_lt_range'
      refine (List.pairwise_map.mp increasing).imp fun {a b} less x hx y hy => ?_
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
      dsimp only at hu hv
      split at hu <;> split at hv <;> simp only [List.mem_map, List.not_mem_nil] at hu hv
      obtain ⟨u, _, rfl⟩ := hu
      obtain ⟨v, _, rfl⟩ := hv
      exact List.cons_lt_cons_iff.mpr (.inl less)

/-! ### Calculation

The kernel calculates a number only when it has to decide something about it. `natural` makes it
do so at once, or a sum of many numbers would grow into one long expression. -/

/-- Calculate a number, then go on. -/
def natural {α : Type} (n : Nat) (next : Nat → α) : α :=
  match n with
  | 0 => next 0
  | .succ n => next (.succ n)

/-- Calculate the entries of a list, then go on. -/
def each {α β : Type} (settle : α → (α → β) → β) : List α → (List α → β) → β
  | [], next => next []
  | x :: xs, next => settle x fun x => each settle xs fun xs => next (x :: xs)

/-- A move for the calculation: its position in the list of moves, the number of its target in a
list of nodes, and its cost as a natural number. -/
structure Edge where
  position : Nat
  target : Nat
  cost : Nat

/-- Calculate the numbers of a move, then go on. -/
def Edge.settle {β : Type} (edge : Edge) (next : Edge → β) : β :=
  natural edge.position fun position => natural edge.target fun target =>
    natural edge.cost fun cost => next ⟨position, target, cost⟩

/-- A node with the moves that start there. A walk can end in it if it is `final`. -/
structure Node where
  final : Bool
  edges : List Edge

/-- Calculate the moves of a node, then go on. -/
def Node.settle {β : Type} (node : Node) (next : Node → β) : β :=
  match node.final with
  | true => each Edge.settle node.edges fun edges => next ⟨true, edges⟩
  | false => each Edge.settle node.edges fun edges => next ⟨false, edges⟩

/-- A node without walks. -/
def dead : Node := ⟨false, []⟩

/-- What the calculation keeps about a list of costs. -/
structure Summary (α : Type) where
  /-- For the empty list. -/
  nothing : α
  /-- For the cost 0 of a walk without moves. -/
  rest : α
  /-- For two lists, one after the other. -/
  join : α → α → α
  /-- For the list in which every cost has grown by this number. -/
  move : Nat → α → α
  /-- Calculates the numbers in a summary, then goes on. -/
  settle : α → (α → List (Nat → α)) → List (Nat → α)

/-- A table with one more entry in front. A table is a function of the numbers of the nodes. -/
def cons {α : Type} (x : α) (table : Nat → α) (node : Nat) : α := node.casesOn x table

/-- Calculate a table with these entries, then go on. -/
def tabulate {α β : Type} (other : α) (settle : α → (α → β) → β) :
    List α → ((Nat → α) → β) → β
  | [], next => next fun _ => other
  | x :: xs, next => settle x fun x => tabulate other settle xs fun table => next (cons x table)

/-- The summary for a node, from the table for one move less. -/
def total {α : Type} (s : Summary α) (table : Nat → α) : List Edge → α
  | [] => s.nothing
  | edge :: edges => s.join (s.move edge.cost (table edge.target)) (total s table edges)

/-- Put the tables for the next numbers of moves in front of the others. -/
def grow {α : Type} (s : Summary α) (graph : List Node) :
    Nat → (Nat → α) → List (Nat → α) → List (Nat → α)
  | 0, table, tables => table :: tables
  | .succ steps, table, tables =>
    tabulate s.nothing s.settle (graph.map fun node => total s table node.edges) fun next =>
      grow s graph steps next (table :: tables)

/-- The tables for all numbers of moves down from `steps`. -/
def tables {α : Type} (s : Summary α) (graph : List Node) (steps : Nat) : List (Nat → α) :=
  tabulate s.nothing s.settle (graph.map fun node => bif node.final then s.rest else s.nothing)
    fun table => grow s graph steps table []

/-- The walks of a graph, as positions and a cost. Only the proofs use them. -/
def paths (graph : List Node) : Nat → Nat → List (List Nat × Nat)
  | 0, node => bif (graph.getD node dead).final then [([], 0)] else []
  | steps + 1, node => (graph.getD node dead).edges.flatMap fun edge =>
    (paths graph steps edge.target).map fun path => (edge.position :: path.1, edge.cost + path.2)

/-- The costs of these walks. -/
def costs (graph : List Node) (steps node : Nat) : List Nat := (paths graph steps node).map Prod.snd

theorem natural_eq {α : Type} (n : Nat) (next : Nat → α) : natural n next = next n := by
  cases n <;> rfl

theorem each_eq {α β : Type} {settle : α → (α → β) → β} (h : ∀ x next, settle x next = next x)
    (xs : List α) (next : List α → β) : each settle xs next = next xs := by
  induction xs generalizing next with
  | nil => rfl
  | cons x xs ih => rw [each, h, ih]

theorem Edge.settle_eq {β : Type} (edge : Edge) (next : Edge → β) : edge.settle next = next edge :=
  by simp only [settle, natural_eq]

theorem Node.settle_eq {β : Type} (node : Node) (next : Node → β) : node.settle next = next node :=
  by obtain ⟨final, edges⟩ := node; cases final <;> simp only [settle, each_eq Edge.settle_eq]

theorem tabulate_eq {α β : Type} {other : α} {settle : α → (α → β) → β}
    (h : ∀ x next, settle x next = next x) (xs : List α) (next : (Nat → α) → β) :
    tabulate other settle xs next = next fun node => xs.getD node other := by
  induction xs generalizing next with
  | nil => rfl
  | cons x xs ih =>
    rw [tabulate, h, ih]
    exact congrArg next (funext fun node => by cases node <;> rfl)

/-- `of` is a summary that can be calculated in this way. -/
structure Summary.Law {α : Type} (s : Summary α) (of : List Nat → α) : Prop where
  nothing : of [] = s.nothing
  rest : of [0] = s.rest
  join : ∀ xs ys, of (xs ++ ys) = s.join (of xs) (of ys)
  move : ∀ c xs, of (xs.map (c + ·)) = s.move c (of xs)
  settle : ∀ x next, s.settle x next = next x

section
variable {α : Type} {s : Summary α} {of : List Nat → α} (law : s.Law of) (graph : List Node)
include law

theorem total_eq (steps : Nat) (edges : List Edge) :
    total s (fun node => of (costs graph steps node)) edges =
      of ((edges.flatMap fun edge => (paths graph steps edge.target).map fun path =>
        (edge.position :: path.1, edge.cost + path.2)).map Prod.snd) := by
  induction edges with
  | nil => exact law.nothing.symm
  | cons edge edges ih =>
    rw [total, ih, List.flatMap_cons, List.map_append, law.join, ← law.move, costs, List.map_map,
      List.map_map]
    rfl

/-- The tables for less than `steps` moves, the largest number first. -/
def below (graph : List Node) (of : List Nat → α) : Nat → List (Nat → α)
  | 0 => []
  | steps + 1 => (fun node => of (costs graph steps node)) :: below graph of steps

theorem grow_eq (more steps : Nat) :
    grow s graph more (fun node => of (costs graph steps node)) (below graph of steps) =
      below graph of (steps + more + 1) := by
  induction more generalizing steps with
  | zero => rfl
  | succ more ih =>
    rw [grow, tabulate_eq law.settle]
    have next : (fun node => (graph.map fun node =>
        total s (fun node => of (costs graph steps node)) node.edges).getD node s.nothing) =
          fun node => of (costs graph (steps + 1) node) := by
      funext node
      simp only [costs, paths, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases graph[node]? with
      | some node => exact total_eq law graph steps node.edges
      | none => exact law.nothing.symm
    rw [next, show steps + (more + 1) = steps + 1 + more by omega]
    exact ih (steps + 1)

theorem tables_eq (steps : Nat) : tables s graph steps = below graph of (steps + 1) := by
  rw [tables, tabulate_eq law.settle]
  have base : (fun node => (graph.map fun node =>
      bif node.final then s.rest else s.nothing).getD node s.nothing) =
        fun node => of (costs graph 0 node) := by
    funext node
    simp only [costs, paths, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases graph[node]? with
    | some node =>
      obtain ⟨final, edges⟩ := node
      cases final
      · exact law.nothing.symm
      · exact law.rest.symm
    | none => exact law.nothing.symm
  have := grow_eq law graph steps 0
  rw [Nat.zero_add] at this
  rw [base]
  exact this

end

/-! The number of walks. -/

/-- How many costs there are. -/
def number : Summary Nat := ⟨0, 1, Nat.add, fun _ n => n, natural⟩

theorem number_law : number.Law List.length :=
  ⟨rfl, rfl, fun _ _ => List.length_append, fun _ _ => List.length_map .., natural_eq⟩

/-! The first walk with the least cost. -/

/-- What the calculation keeps about a list of costs to find the least one: how many costs there
are, the least cost and the number of the first one that is as small. -/
inductive Best where
  | nothing
  | found (count cost number : Nat)

/-- For two lists, one after the other. If their least costs are equal, the first list has it. -/
def Best.join : Best → Best → Best
  | .nothing, b => b
  | a, .nothing => a
  | .found n x i, .found m y j =>
    bif Nat.ble x y then .found (Nat.add n m) x i else .found (Nat.add n m) y (Nat.add n j)

/-- For the list in which every cost has grown by this number. -/
def Best.move (cost : Nat) : Best → Best
  | .nothing => .nothing
  | .found n x i => .found n (Nat.add cost x) i

/-- Calculate these numbers, then go on. -/
def Best.settle {β : Type} (best : Best) (next : Best → β) : β :=
  match best with
  | .nothing => next .nothing
  | .found n x i => natural n fun n => natural x fun x => natural i fun i => next (.found n x i)

/-- How to find the first walk with the least cost. -/
def best : Summary Best := ⟨.nothing, .found 1 0 0, .join, .move, Best.settle⟩

/-- What the calculation should keep about a list of costs. -/
def Best.of : List Nat → Best
  | [] => .nothing
  | x :: xs => .join (.found 1 x 0) (.of xs)

theorem Best.join_assoc (a b c : Best) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> simp only [join, cond_eq_ite, Nat.ble_eq, Nat.add_eq] <;>
    grind [join]

theorem best_law : best.Law .of where
  nothing := rfl
  rest := rfl
  join xs ys := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact (congrArg _ ih).trans (Best.join_assoc ..).symm
  move cost xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons, Best.of, ih, Best.of]
      cases Best.of xs <;> simp only [best, Best.join, Best.move, cond_eq_ite, Nat.ble_eq] <;> grind
  settle x next := by cases x <;> simp only [best, Best.settle, natural_eq]

/-- The least cost and the number of the first one that is as small. -/
def Best.least : Best → Option (Nat × Nat)
  | .nothing => none
  | .found _ cost number => some (cost, number)

theorem least_none {xs : List Nat} (h : (Best.of xs).least = none) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [Best.of] at h
    cases hx : Best.of xs <;> simp only [hx, Best.join, cond_eq_ite] at h
    · cases h
    · split at h <;> cases h

theorem least_some {xs : List Nat} {x i : Nat} (h : (Best.of xs).least = some (x, i)) :
    xs[i]? = some x ∧ (∀ y ∈ xs, x ≤ y) ∧ ∀ j < i, ∀ y, xs[j]? = some y → x < y := by
  induction xs generalizing x i with
  | nil => cases h
  | cons z zs ih =>
    rw [Best.of] at h
    cases hz : Best.of zs with
    | nothing =>
      rw [hz] at h
      cases h
      simp [least_none (congrArg Best.least hz)]
    | found n y k =>
      obtain ⟨found, le, less⟩ := ih (congrArg Best.least hz)
      simp only [hz, Best.join, cond_eq_ite, Nat.ble_eq] at h
      split at h <;> cases h
      · refine ⟨rfl, ?_, by simp⟩
        rintro w (_ | ⟨_, member⟩)
        · exact Nat.le_refl _
        · exact Nat.le_trans ‹_› (le w member)
      · rw [Nat.add_eq, Nat.add_comm]
        refine ⟨found, ?_, ?_⟩
        · rintro w (_ | ⟨_, member⟩)
          · omega
          · exact le w member
        · rintro (_ | j) before w found
          · cases found; omega
          · exact less j (by omega) w found

/-! One walk. -/

/-- The first move of walk number `walk`, and the number of this walk among those that begin with
the same move. The table has the number of walks for one move less. -/
def choose (table : Nat → Nat) : List Edge → Nat → Option (Edge × Nat)
  | [], _ => none
  | edge :: edges, walk =>
    bif Nat.ble (table edge.target) walk then
      natural (Nat.sub walk (table edge.target)) fun walk => choose table edges walk
    else some (edge, walk)

/-- The moves of walk number `walk` from a node. -/
def trace (graph : List Node) : List (Nat → Nat) → Nat → Nat → List Edge
  | [], _, _ => []
  | table :: tables, node, walk =>
    match choose table (graph.getD node dead).edges walk with
    | some (edge, walk) => edge :: trace graph tables edge.target walk
    | none => []

/-- The sum of the costs. -/
def spent : List Edge → Nat → Nat
  | [], sum => sum
  | edge :: edges, sum => natural (Nat.add sum edge.cost) fun sum => spent edges sum

theorem spent_eq (edges : List Edge) (sum : Nat) :
    spent edges sum = sum + (edges.map Edge.cost).sum := by
  induction edges generalizing sum with
  | nil => rfl
  | cons edge edges ih =>
    rw [spent, natural_eq, ih, List.map_cons, List.sum_cons]
    exact Nat.add_assoc ..

theorem choose_eq {α : Type} (table : Nat → Nat) (walks : Edge → List α) (edges : List Edge)
    (h : ∀ edge, (walks edge).length = table edge.target) (walk : Nat)
    (less : walk < (edges.flatMap walks).length) :
    ∃ edge rest, choose table edges walk = some (edge, rest) ∧ rest < (walks edge).length ∧
      (edges.flatMap walks)[walk]? = (walks edge)[rest]? := by
  induction edges generalizing walk with
  | nil => simp at less
  | cons edge edges ih =>
    rw [List.flatMap_cons, List.length_append] at less
    rw [choose, natural_eq, List.flatMap_cons, ← h]
    by_cases le : (walks edge).length ≤ walk
    · rw [Nat.ble_eq.mpr le, List.getElem?_append_right le]
      exact ih _ (Nat.sub_lt_left_of_lt_add le less)
    · rw [Bool.eq_false_iff.mpr (mt Nat.le_of_ble_eq_true le),
        List.getElem?_append_left (by omega)]
      exact ⟨edge, walk, rfl, by omega, rfl⟩

theorem trace_eq (graph : List Node) (steps node walk : Nat)
    (less : walk < (paths graph steps node).length) :
    let edges := trace graph (below graph List.length steps) node walk
    (paths graph steps node)[walk]? =
      some (edges.map Edge.position, (edges.map Edge.cost).sum) := by
  induction steps generalizing node walk with
  | zero =>
    simp only [paths] at less ⊢
    cases h : (graph.getD node dead).final <;>
      simp only [h, Bool.cond_true, Bool.cond_false] at less ⊢
    · simp at less
    · obtain rfl : walk = 0 := by simpa using less
      rfl
  | succ steps ih =>
    obtain ⟨edge, rest, chosen, less, same⟩ := choose_eq
      (fun node => (costs graph steps node).length) _ (graph.getD node dead).edges
      (fun edge => by rw [List.length_map, costs, List.length_map]) walk less
    rw [List.length_map] at less
    simp only [below, trace, chosen, paths, same, List.getElem?_map, ih _ _ less, Option.map_some,
      List.map_cons, List.sum_cons]

/-! From the question to a graph. -/

/-- The graph for the calculation. A node has its place in `nodes` as its number, and `price`
turns a cost into a natural number. -/
def graph (moves : List (Move Rat)) (ends nodes : List Int) (price : Rat → Nat) : List Node :=
  nodes.map fun node => ⟨decide (node ∈ ends), moves.zipIdx.filterMap fun (move, position) =>
    if move.source = node then
      some ⟨position, nodes.idxOf move.target, price move.cost⟩
    else none⟩

/-- The graph in which every price has its distance from `span` instead. -/
def turn (span : Nat) (graph : List Node) : List Node :=
  graph.map fun node => ⟨node.final, node.edges.map fun edge =>
    ⟨edge.position, edge.target, span - edge.cost⟩⟩

theorem graph_turn {moves : List (Move Rat)} {ends nodes : List Int} {price other : Rat → Nat}
    {span : Nat} (turned : ∀ move ∈ moves, span - price move.cost = other move.cost) :
    turn span (graph moves ends nodes price) = graph moves ends nodes other := by
  simp only [turn, graph, List.map_map]
  refine List.map_congr_left fun node _ => congrArg (Node.mk _) ?_
  have turned (x : Move Rat × Nat) (member : x ∈ moves.zipIdx) :=
    turned _ (List.fst_mem_of_mem_zipIdx member)
  generalize moves.zipIdx = xs at turned
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ih := ih fun y member => turned y (.tail _ member)
    by_cases h : x.1.source = node <;> simp [h, ih, turned x (.head _)]

theorem flatMap_filterMap {α β γ : Type} (f : α → Option β) (g : β → List γ) (xs : List α) :
    (xs.filterMap f).flatMap g = xs.flatMap fun x => ((f x).map g).getD [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h, ih]

/-- The walks that these paths stand for, when `cost` turns a sum of prices into a cost. -/
def priced (cost : Nat → Rat) (list : List (List Nat × Nat)) : List Walk :=
  list.map fun path => ⟨path.1, cost path.2⟩

/-- The graph has the walks of the question, if `nodes` has all targets and `cost` gives the cost
of a walk back from its number of moves and the sum of its prices. -/
theorem walks_eq {moves : List (Move Rat)} {ends nodes : List Int} {price : Rat → Nat}
    {cost : Nat → Nat → Rat} (zero : cost 0 0 = 0)
    (next : ∀ move ∈ moves, ∀ steps sum,
      cost (steps + 1) (price move.cost + sum) = move.cost + cost steps sum)
    (closed : ∀ move ∈ moves, move.target ∈ nodes) (steps : Nat) {node : Int}
    (known : node ∈ nodes) : walks moves ends steps node =
      priced (cost steps) (paths (graph moves ends nodes price) steps (nodes.idxOf node)) := by
  have place {node : Int} (known : node ∈ nodes) : nodes[nodes.idxOf node]? = some node := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem known), List.getElem_idxOf]
  induction steps generalizing node with
  | zero =>
    simp only [walks, priced, paths, graph, List.getD_eq_getElem?_getD, List.getElem?_map,
      place known, Option.map_some, Option.getD_some]
    split <;> simp [*]
  | succ steps ih =>
    simp only [walks, priced, paths, graph, List.getD_eq_getElem?_getD, List.getElem?_map,
      place known, Option.map_some, Option.getD_some, flatMap_filterMap, List.map_flatMap]
    rw [List.flatMap_def, List.flatMap_def]
    refine congrArg _ (List.map_congr_left fun x member => ?_)
    obtain ⟨move, position⟩ := x
    have member := List.fst_mem_of_mem_zipIdx member
    dsimp only at member ⊢
    split
    · simp only [ih (closed _ member), priced, graph, List.map_map, Option.map_some,
        Option.getD_some]
      exact List.map_congr_left fun path _ => congrArg (Walk.mk _) (next move member ..).symm
    · rfl

/-- A common denominator of all costs. -/
def denominator (moves : List (Move Rat)) : Nat :=
  moves.foldr (fun move d => Nat.lcm move.cost.den d) 1

/-- The numerator of a cost with a common denominator. -/
def numerator (d : Nat) (cost : Rat) : Int := cost.num * (d / cost.den : Nat)

/-- A number that is not above any of these costs. -/
def low (d : Nat) (moves : List (Move Rat)) : Int :=
  moves.foldr (fun move n => min (numerator d move.cost) n) 0

/-- A number that is not below any of these costs. -/
def high (d : Nat) (moves : List (Move Rat)) : Int :=
  moves.foldr (fun move n => max (numerator d move.cost) n) 0

/-- A graph with prices, and the cost that a sum of prices stands for. -/
structure Priced where
  graph : List Node
  cost : Nat → Rat

/-- The least sum of prices and the number of the first walk that has it. -/
def cheapest (graph : List Node) (steps node : Nat) : Option (Nat × Nat) :=
  each Node.settle graph fun graph =>
    match tables best graph steps with
    | table :: _ => (table node).least
    | [] => none

/-- The number of walks. -/
def count (graph : List Node) (steps node : Nat) : Nat :=
  match tables number graph steps with
  | table :: _ => table node
  | [] => 0

/-- The moves of a walk, if there is a walk with this number. -/
def find (graph : List Node) (steps node : Nat) (walk : Int) : Option (List Edge) :=
  match tables number graph steps, walk with
  | table :: tables, .ofNat walk =>
    bif Nat.blt walk (table node) then some (trace graph tables node walk) else none
  | _, _ => none

/-- The answer to a query. A small sum of prices stands for a small cost in the graph `cheap` and
for a large one in the graph `dear`. -/
def answer (cheap dear : Priced) (steps node : Nat) : Query → Option Rat
  | .count => some (count cheap.graph steps node : Rat)
  | .least => (cheapest cheap.graph steps node).map fun best => cheap.cost best.1
  | .greatest => (cheapest dear.graph steps node).map fun best => dear.cost best.1
  | .cheapest => (cheapest cheap.graph steps node).map fun best => (best.2 : Rat)
  | .dearest => (cheapest dear.graph steps node).map fun best => (best.2 : Rat)
  | .cost walk => (find cheap.graph steps node walk).map fun edges => cheap.cost (spent edges 0)
  | .step walk move => ((find cheap.graph steps node walk).bind fun edges => entry edges move).map
      fun edge => (edge.position : Rat)

/-- The answers to all queries, without a list of the walks. The prices are natural numbers. One
graph has the distances of the costs from `low`, and the other one those from `high`. The second
one is made from the first, because it takes long to find the moves of every node. -/
def solve (moves : List (Move (Option Rat))) (ends : List Int) (start steps : Int)
    (queries : List Query) : List (Option Rat) :=
  match defined moves, steps with
  | none, _ => []
  | some _, .negSucc _ => queries.map (Query.value [])
  | some moves, .ofNat steps =>
    let d := denominator moves
    let low := low d moves
    let high := high d moves
    let nodes := (moves.map Move.target).foldr List.insert [start]
    let graph := graph moves ends nodes
    each Node.settle (graph fun cost => (numerator d cost - low).toNat) fun cheap =>
      queries.map (answer ⟨cheap, fun sum => mkRat (sum + steps * low) d⟩
        ⟨turn (high - low).toNat cheap, fun sum => mkRat (steps * high - sum) d⟩
        steps (nodes.idxOf start))

/-! The answers are right for every graph that has the walks of the question. -/

section
variable {list : List (List Nat × Nat)} {cost : Nat → Rat}

theorem first_eq (injective : ∀ a b, cost a = cost b → a = b) {x i : Nat}
    (h : (Best.of (list.map Prod.snd)).least = some (x, i)) :
    first (priced cost list) (cost x) = some (i : Rat) := by
  obtain ⟨found, _, less⟩ := least_some h
  rw [List.getElem?_map, Option.map_eq_some_iff] at found
  obtain ⟨path, found, rfl⟩ := found
  obtain ⟨inside, found⟩ := List.getElem?_eq_some_iff.mp found
  have : (priced cost list).findIdx? (·.cost = cost path.2) = some i := by
    refine List.findIdx?_eq_some_iff_getElem.mpr ⟨by simpa [priced] using inside, ?_, ?_⟩
    · simp [priced, found]
    · intro j before
      have := less j before list[j].2 (by
        rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl)
      simp only [priced, List.getElem_map, decide_eq_true_eq]
      exact fun same => by have := injective _ _ same; omega
  rw [first, this]
  rfl

theorem least_eq (up : ∀ a b, a ≤ b → cost a ≤ cost b) :
    ((priced cost list).map Walk.cost).min? =
      ((Best.of (list.map Prod.snd)).least).map fun best => cost best.1 := by
  cases h : (Best.of (list.map Prod.snd)).least with
  | none => rw [List.map_eq_nil_iff.mp (least_none h)]; rfl
  | some best =>
    obtain ⟨found, le, _⟩ := least_some h
    obtain ⟨path, member, same⟩ := List.mem_map.mp (List.mem_of_getElem? found)
    simp only [Option.map_some, List.min?_eq_some_iff, List.mem_map, priced]
    refine ⟨⟨_, ⟨path, member, rfl⟩, congrArg cost same⟩, ?_⟩
    rintro _ ⟨_, ⟨path, member, rfl⟩, rfl⟩
    exact up _ _ (le _ (List.mem_map_of_mem member))

theorem greatest_eq (down : ∀ a b, a ≤ b → cost b ≤ cost a) :
    ((priced cost list).map Walk.cost).max? =
      ((Best.of (list.map Prod.snd)).least).map fun best => cost best.1 := by
  cases h : (Best.of (list.map Prod.snd)).least with
  | none => rw [List.map_eq_nil_iff.mp (least_none h)]; rfl
  | some best =>
    obtain ⟨found, le, _⟩ := least_some h
    obtain ⟨path, member, same⟩ := List.mem_map.mp (List.mem_of_getElem? found)
    simp only [Option.map_some, List.max?_eq_some_iff, List.mem_map, priced]
    refine ⟨⟨_, ⟨path, member, rfl⟩, congrArg cost same⟩, ?_⟩
    rintro _ ⟨_, ⟨path, member, rfl⟩, rfl⟩
    exact down _ _ (le _ (List.mem_map_of_mem member))

end

theorem cheapest_eq (graph : List Node) (steps node : Nat) :
    cheapest graph steps node = (Best.of ((paths graph steps node).map Prod.snd)).least := by
  rw [cheapest, each_eq Node.settle_eq, tables_eq best_law]
  rfl

theorem count_eq (graph : List Node) (steps node : Nat) :
    count graph steps node = (paths graph steps node).length := by
  rw [count, tables_eq number_law]
  exact List.length_map _

theorem find_eq (graph : List Node) (steps node : Nat) (walk : Int) :
    (find graph steps node walk).map (fun edges => (edges.map Edge.position, spent edges 0)) =
      entry (paths graph steps node) walk := by
  unfold find
  rw [tables_eq number_law]
  cases walk with
  | negSucc walk => simp [entry, Int.negSucc_lt_zero]
  | ofNat walk =>
    dsimp only [below]
    rw [entry, ite_eq_right (by simp), costs, List.length_map]
    by_cases less : walk < (paths graph steps node).length
    · rw [show Nat.blt walk _ = true from Nat.ble_eq.mpr less]
      simp only [Bool.cond_true, Option.map_some, spent_eq, Nat.zero_add]
      exact (trace_eq graph steps node walk less).symm
    · rw [show Nat.blt walk _ = false from Bool.eq_false_iff.mpr (mt Nat.le_of_ble_eq_true less)]
      exact (List.getElem?_eq_none (by simpa using less)).symm

theorem entry_map {α β : Type} (f : α → β) (xs : List α) (number : Int) :
    entry (xs.map f) number = (entry xs number).map f := by
  unfold entry
  split
  · rfl
  · exact List.getElem?_map

theorem answer_eq {walks : List Walk} {cheap dear : Priced} {steps node : Nat}
    (hc : walks = priced cheap.cost (paths cheap.graph steps node))
    (hd : walks = priced dear.cost (paths dear.graph steps node))
    (up : ∀ a b, a < b → cheap.cost a < cheap.cost b)
    (down : ∀ a b, a < b → dear.cost b < dear.cost a) (query : Query) :
    query.value walks = answer cheap dear steps node query := by
  have rises (a b : Nat) (h : a ≤ b) : cheap.cost a ≤ cheap.cost b :=
    (Nat.eq_or_lt_of_le h).elim (fun h => h ▸ Rat.le_refl) fun h => Rat.le_of_lt (up a b h)
  have falls (a b : Nat) (h : a ≤ b) : dear.cost b ≤ dear.cost a :=
    (Nat.eq_or_lt_of_le h).elim (fun h => h ▸ Rat.le_refl) fun h => Rat.le_of_lt (down a b h)
  cases query with
  | count => rw [Query.value, answer, count_eq, hc, priced, List.length_map]
  | least => rw [Query.value, answer, cheapest_eq, hc, least_eq rises]
  | greatest => rw [Query.value, answer, cheapest_eq, hd, greatest_eq falls]
  | cheapest =>
    rw [Query.value, answer, cheapest_eq, hc, least_eq rises]
    cases h : (Best.of ((paths cheap.graph steps node).map Prod.snd)).least with
    | none => rfl
    | some best =>
      refine first_eq (fun a b same => ?_) h
      rcases Nat.lt_trichotomy a b with h | h | h
      · have := up a b h; grind
      · exact h
      · have := up b a h; grind
  | dearest =>
    rw [Query.value, answer, cheapest_eq, hd, greatest_eq falls]
    cases h : (Best.of ((paths dear.graph steps node).map Prod.snd)).least with
    | none => rfl
    | some best =>
      refine first_eq (fun a b same => ?_) h
      rcases Nat.lt_trichotomy a b with h | h | h
      · have := down a b h; grind
      · exact h
      · have := down b a h; grind
  | cost walk =>
    rw [Query.value, answer, hc, priced, entry_map, ← find_eq, Option.map_map, Option.map_map]
    rfl
  | step walk move =>
    rw [Query.value, answer, hc, priced, entry_map, ← find_eq]
    cases find cheap.graph steps node walk with
    | none => rfl
    | some edges =>
      rw [Option.map_some, Option.map_some, Option.bind_some, Option.bind_some, entry_map,
        Option.map_map]
      rfl

theorem denominator_pos (moves : List (Move Rat)) : 0 < denominator moves := by
  induction moves with
  | nil => exact Nat.one_pos
  | cons move moves ih => exact Nat.lcm_pos move.cost.den_pos ih

theorem den_dvd {moves : List (Move Rat)} {move : Move Rat} (member : move ∈ moves) :
    move.cost.den ∣ denominator moves := by
  induction member with
  | head => exact Nat.dvd_lcm_left ..
  | tail _ _ ih => exact Nat.dvd_trans ih (Nat.dvd_lcm_right ..)

theorem numerator_eq {d : Nat} (positive : 0 < d) {cost : Rat} (divides : cost.den ∣ d) :
    mkRat (numerator d cost) d = cost := by
  obtain ⟨k, rfl⟩ := divides
  have nonzero : k ≠ 0 := fun h => by simp [h] at positive
  rw [numerator, Nat.mul_div_cancel_left _ cost.den_pos, Rat.mkRat_mul_right nonzero,
    Rat.mkRat_self]

theorem mkRat_add (a b : Int) (d : Nat) : mkRat (a + b) d = mkRat a d + mkRat b d := by
  simp only [Rat.mkRat_eq_div, Rat.intCast_add]
  grind

theorem mkRat_lt {a b : Int} {d : Nat} (positive : 0 < d) (h : a < b) :
    mkRat a d < mkRat b d := by
  have positive : (0 : Rat) < d := Rat.natCast_pos.mpr positive
  rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div, Rat.div_lt_iff positive,
    Rat.div_mul_cancel (Rat.ne_of_gt positive)]
  exact Rat.intCast_lt_intCast.mpr h

theorem low_le (d : Nat) {moves : List (Move Rat)} {move : Move Rat} (member : move ∈ moves) :
    low d moves ≤ numerator d move.cost := by
  induction member with
  | head => exact Int.min_le_left ..
  | tail _ _ ih => exact Int.le_trans (Int.min_le_right ..) ih

theorem le_high (d : Nat) {moves : List (Move Rat)} {move : Move Rat} (member : move ∈ moves) :
    numerator d move.cost ≤ high d moves := by
  induction member with
  | head => exact Int.le_max_left ..
  | tail _ _ ih => exact Int.le_trans ih (Int.le_max_right ..)

theorem mem_nodes (targets : List Int) (start : Int) {node : Int}
    (h : node = start ∨ node ∈ targets) : node ∈ targets.foldr List.insert [start] := by
  induction targets with
  | nil => simpa using h
  | cons target targets ih =>
    rw [List.foldr_cons, List.mem_insert_iff]
    rcases h with h | _ | ⟨_, h⟩
    · exact .inr (ih (.inl h))
    · exact .inl rfl
    · exact .inr (ih (.inr h))

/-- The calculation answers all queries as the definition does. -/
theorem exact (moves : List (Move (Option Rat))) (ends : List Int) (start steps : Int)
    (queries : List Query) :
    reading moves ends start steps queries = solve moves ends start steps queries := by
  unfold reading solve
  cases defined moves with
  | none => rfl
  | some moves =>
    cases steps with
    | negSucc steps => dsimp only; rw [ite_eq_left (Int.negSucc_lt_zero steps)]
    | ofNat steps =>
      dsimp only
      rw [each_eq Node.settle_eq, ite_eq_right (by simp)]
      have positive := denominator_pos moves
      have value {move} (member : move ∈ moves) := numerator_eq positive (den_dvd member)
      have closed (move) (member : move ∈ moves) :=
        mem_nodes (moves.map Move.target) start (.inr (List.mem_map_of_mem member))
      have known := mem_nodes (moves.map Move.target) start (.inl rfl)
      generalize denominator moves = d at *
      have cheap := walks_eq (ends := ends) (cost := fun steps sum =>
        mkRat (sum + steps * low d moves) d) (price := fun cost =>
        (numerator d cost - low d moves).toNat) (by simp) (fun move member steps sum => by
          have price := Int.toNat_of_nonneg (Int.sub_nonneg_of_le (low_le d member))
          rw [← value member, ← mkRat_add, value member, Int.natCast_add _ sum, price,
            Int.natCast_add steps 1, Int.add_mul]
          exact congrArg (mkRat · d) (by omega)) closed steps known
      have dear := walks_eq (ends := ends) (cost := fun steps sum =>
        mkRat (steps * high d moves - sum) d) (price := fun cost =>
        (high d moves - numerator d cost).toNat) (by simp) (fun move member steps sum => by
          have price := Int.toNat_of_nonneg (Int.sub_nonneg_of_le (le_high d member))
          rw [← value member, ← mkRat_add, value member, Int.natCast_add _ sum, price,
            Int.natCast_add steps 1, Int.add_mul]
          exact congrArg (mkRat · d) (by omega)) closed steps known
      rw [← graph_turn (price := fun cost => (numerator d cost - low d moves).toNat)
        (span := (high d moves - low d moves).toNat) fun move member => by
          have := low_le d member
          have := le_high d member
          omega] at dear
      refine List.map_congr_left fun query _ => answer_eq cheap dear ?_ ?_ query
      · exact fun a b less => mkRat_lt positive (by omega)
      · exact fun a b less => mkRat_lt positive (by omega)

end Problema.Walks

namespace Problema.Standard.WeightedWalks

structure Input where
  moves : List (Walks.Move (Option Rat))
  ends : List Int
  start : Int
  steps : Int
  queries : List Walks.Query
  bound : Option Rat

def reference (i : Input) : Spec Rat Rat :=
  Rationals.values (Walks.reading i.moves i.ends i.start i.steps i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Walks.solve i.moves i.ends i.start i.steps i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i =>
    Rationals.agree _ _ i.bound (Walks.exact i.moves i.ends i.start i.steps i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.WeightedWalks
