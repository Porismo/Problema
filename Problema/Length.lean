import Problema.Runs
import Problema.Walks
/-!
How long can a run of a process with a reserve be, if every run from the same start ends? The
most expensive walk in a graph gives a bound. A step costs the number of nodes times what it
adds to the reserve, and one more. A circuit loses reserve, or it could be repeated forever.
So a circuit that visits no node twice costs at most zero, and without it a walk costs no
less. What is left at the end visits every node at most once.
-/

namespace Problema.Runs

variable {steps : List Step} {nodes : List Nat} {x y z : State} {i j k : Nat}

theorem Walk.append (h : Walk steps x i y) (more : Walk steps y j z) :
    Walk steps x (i + j) z := by
  induction more with
  | stay => exact h
  | step _ next ih => exact ih.step next

theorem Walk.inside (closed : ∀ s ∈ steps, s.target ∈ nodes) (start : x.1 ∈ nodes)
    (h : Walk steps x k y) : y.1 ∈ nodes := by
  cases h with
  | stay => exact start
  | step _ next => obtain ⟨s, mem, _, _, rfl⟩ := next; exact closed s mem

/-- The walk visits a node again after at most as many steps as there are nodes. -/
def Again (steps : List Step) (nodes : List Nat) (x : State) (k : Nat) (z : State) : Prop :=
  ∃ i j r p q, Walk steps x i p ∧ Walk steps p (j + 1) q ∧ Walk steps q r z ∧ q.1 = p.1 ∧
    j + 1 ≤ nodes.length ∧ i + (j + 1) + r = k

/-- Either a walk visits a node again, or the nodes that it visits are all different. -/
theorem Walk.again_or (closed : ∀ s ∈ steps, s.target ∈ nodes) (start : x.1 ∈ nodes)
    (h : Walk steps x k y) : Again steps nodes x k y ∨
      ∃ seen : List Nat, seen.Nodup ∧ seen.length = k + 1 ∧ ∀ q ∈ seen, q ∈ nodes ∧
        ∃ i r p, p.1 = q ∧ Walk steps x i p ∧ Walk steps p r y ∧ i + r = k := by
  induction h with
  | stay =>
    refine .inr ⟨[x.1], List.pairwise_singleton .., rfl, fun q mem => ?_⟩
    cases List.mem_singleton.mp mem
    exact ⟨start, 0, 0, x, rfl, .stay, .stay, rfl⟩
  | @step k y z before next ih =>
    rcases ih with ⟨i, j, r, p, q, a, b, c, same, short, total⟩ | ⟨seen, once, length, all⟩
    · exact .inl ⟨i, j, r + 1, p, q, a, b, c.step next, same, short, by omega⟩
    · by_cases old : z.1 ∈ seen
      · obtain ⟨_, i, r, p, same, a, b, total⟩ := all _ old
        have := once.length_le_of_subset fun q mem => (all q mem).1
        exact .inl ⟨i, r, 0, p, z, a, b.step next, .stay, same.symm, by omega, by omega⟩
      · refine .inr ⟨z.1 :: seen, List.nodup_cons.mpr ⟨old, once⟩, by simp [length], ?_⟩
        refine List.forall_mem_cons.mpr ⟨⟨(before.step next).inside closed start, k + 1, 0, z,
          rfl, before.step next, .stay, rfl⟩, fun q mem => ?_⟩
        obtain ⟨known, i, r, p, same, a, b, total⟩ := all q mem
        exact ⟨known, i, r + 1, p, same, a, b.step next, by omega⟩

theorem Walk.again (closed : ∀ s ∈ steps, s.target ∈ nodes) (start : x.1 ∈ nodes)
    (h : Walk steps x k y) (long : nodes.length ≤ k) : Again steps nodes x k y := by
  rcases h.again_or closed start with again | ⟨seen, once, length, all⟩
  · exact again
  · have := once.length_le_of_subset fun q mem => (all q mem).1
    omega

/-- Leave out a circuit that loses reserve. There is a walk with fewer steps that ends with
    more: at least one more for every `nodes.length` steps that are left out. -/
theorem Walk.shorter (none : ¬ Endless steps x) (closed : ∀ s ∈ steps, s.target ∈ nodes)
    (start : x.1 ∈ nodes) (h : Walk steps x k y) (long : nodes.length ≤ k) :
    ∃ r less, r < k ∧ Walk steps x r (Runs.more less y) ∧ k ≤ r + nodes.length * less := by
  obtain ⟨i, j, r, p, q, a, b, c, same, short, total⟩ := h.again closed start long
  have loses : q.2 < p.2 := Nat.lt_of_not_le fun enough =>
    none (Loop.endless (m := i + j + 1) ⟨i, j, p, q, a, b, same, enough, Nat.le_refl _⟩)
  have back : Runs.more (p.2 - q.2) q = p := by
    simp only [Runs.more, same]
    exact Prod.ext rfl (by dsimp only; omega)
  have c := c.more (p.2 - q.2)
  rw [back] at c
  refine ⟨i + r, p.2 - q.2, by omega, a.append c, ?_⟩
  have := Nat.mul_le_mul_left nodes.length (show 1 ≤ p.2 - q.2 by omega)
  omega

/-- The graph for the length of the runs. Each step costs `w` times what it adds to the
    reserve, and one more. A free move at every node lets a walk be shorter. -/
def moves (w : Nat) (steps : List Step) (nodes : List Nat) : List (Walks.Move Rat) :=
  steps.map (fun s => ⟨s.source, s.target, ((w * ((s.give : Int) - s.take) + 1 : Int) : Rat)⟩) ++
    nodes.map fun q => ⟨q, q, 0⟩

theorem walks_cons {moves : List (Walks.Move Rat)} {ends : List Int} {move : Walks.Move Rat}
    (mem : move ∈ moves) {walk : Walks.Walk}
    (rest : walk ∈ Walks.walks moves ends k move.target) :
    ∃ walk' ∈ Walks.walks moves ends (k + 1) move.source, walk'.cost = move.cost + walk.cost := by
  obtain ⟨position, found⟩ := List.getElem?_of_mem mem
  refine ⟨⟨position :: walk.moves, move.cost + walk.cost⟩, List.mem_flatMap.mpr ⟨(move, position),
    List.mem_zipIdx_iff_getElem?.mpr found, ?_⟩, rfl⟩
  dsimp only
  rw [ite_eq_left rfl]
  exact List.mem_map.mpr ⟨walk, rest, rfl⟩

/-- A walk of the process, and then free moves, are a walk in the graph. -/
theorem Walk.priced (w idle : Nat) (stop : y.1 ∈ nodes) (h : Walk steps x k y) :
    ∃ walk ∈ Walks.walks (moves w steps nodes) (nodes.map fun q : Nat => (q : Int)) (k + idle) x.1,
      walk.cost = ((w * ((y.2 : Int) - x.2) + k : Int) : Rat) := by
  induction k generalizing x with
  | zero =>
    cases h
    induction idle with
    | zero =>
      refine ⟨⟨[], 0⟩, ?_, by simp⟩
      simp only [Walks.walks]
      rw [ite_eq_left (List.mem_map_of_mem (f := fun q : Nat => (q : Int)) stop)]
      exact .head _
    | succ idle ih =>
      obtain ⟨walk, mem, cost⟩ := ih
      have free : (⟨y.1, y.1, 0⟩ : Walks.Move Rat) ∈ moves w steps nodes :=
        List.mem_append_right _ (List.mem_map.mpr ⟨_, stop, rfl⟩)
      obtain ⟨next, mem, more⟩ := walks_cons free mem
      exact ⟨next, mem, by rw [more, cost]; exact Rat.zero_add _⟩
  | succ k ih =>
    obtain ⟨p, ⟨s, mem, source, enough, rfl⟩, rest⟩ := h.first
    obtain ⟨walk, inner, cost⟩ := ih rest
    obtain ⟨next, outer, more⟩ := walks_cons (List.mem_append_left _ (List.mem_map_of_mem mem)) inner
    rw [Nat.add_right_comm, ← source]
    refine ⟨next, outer, ?_⟩
    rw [more, cost, ← Rat.intCast_add]
    refine congrArg _ ?_
    obtain ⟨rest, split⟩ := Nat.exists_eq_add_of_le enough
    rw [split, Nat.add_sub_cancel_left]
    grind

/-- If every run from the node with the reserve `n` ends, then none of them has more than
    `nodes.length * n + d` steps, where `d` is the cost of the most expensive walk. -/
theorem length_walks {node n : Nat} {d : Rat} (ends : ¬ Endless steps (node, n))
    (start : node ∈ nodes) (closed : ∀ s ∈ steps, s.target ∈ nodes)
    (greatest : Walks.Query.greatest.value (Walks.walks (moves nodes.length steps nodes)
      (nodes.map fun q : Nat => (q : Int)) (nodes.length - 1) node) = some d)
    {path : Nat → State} {k : Nat} (first : path 0 = (node, n))
    (run : ∀ i < k, Next steps (path i) (path (i + 1))) :
    (k : Rat) ≤ nodes.length * n + d := by
  have few : 0 < nodes.length := List.length_pos_of_mem start
  have walk : Walk steps (node, n) k (path k) := by
    induction k with
    | zero => rw [first]; exact .stay
    | succ k ih => exact (ih fun i h => run i (by omega)).step (run k (by omega))
  clear run
  generalize path k = y at walk
  -- Also count what is left of the reserve.
  suffices all : ((nodes.length * ((y.2 : Int) - n) + k : Int) : Rat) ≤ d by
    have : (0 : Rat) ≤ nodes.length * y.2 := Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
    push_cast at all
    grind
  induction k using Nat.strongRecOn generalizing y with
  | ind k ih =>
    by_cases long : nodes.length ≤ k
    · obtain ⟨r, less, lt, walk, enough⟩ := walk.shorter ends closed start long
      refine Rat.le_trans (Rat.intCast_le_intCast.mpr ?_) (ih r lt _ walk)
      simp only [Runs.more]
      grind
    · obtain ⟨found, mem, cost⟩ := walk.priced nodes.length (nodes.length - 1 - k)
        (walk.inside closed start)
      rw [show k + (nodes.length - 1 - k) = nodes.length - 1 by omega] at mem
      rw [← cost]
      exact (List.max?_eq_some_iff.mp greatest).2 _ (List.mem_map_of_mem mem)

end Problema.Runs
