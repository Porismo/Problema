import Problema.Ranking

/- Public problem contracts for deposit graphs. -/
namespace Problema.Orbit
open Ranking

def decision (p : Prop) : Meaning Bool Bool :=
  ⟨none, fun b => (b = true ↔ p), .unique⟩

theorem decide_coherent (p : Prop) : (decision p).problem.coherent := by
  change ∃ b : Bool, (b = true ↔ p) ∧ ∀ z : Bool, (z = true ↔ p) → z=b
  by_cases h : p
  · exact ⟨true,iff_of_true rfl h,fun _ e => e.mpr h⟩
  exact ⟨false,iff_of_false (by decide) h,by intro z e;cases z <;> simp_all⟩

theorem translate {p q : Prop} (e : p ↔ q) :
    Faithful (decision p) (decision q) (decision q).problem := by
  rw [propext e]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Direct interpretation of a withdrawal followed by a deposit. -/
def move (es : List Edge) (x y : State) :=
  ∃ e ∈ es, e.src=x.1 ∧ e.dst=y.1 ∧ e.take ≤ x.2 ∧ y.2=x.2-e.take+e.give

def divergent (r : State → State → Prop) (s : Nat) := ∃ n, Infinite r (s,n)

theorem graph (es : List Edge) (s : Nat) :
    Faithful (decision (divergent (move es) s)) (decision (divergent (Step es) s))
      (decision (divergent (Step es) s)).problem := by
  have eq : move es = Step es := by
    funext x y
    apply propext
    constructor
    · rintro ⟨e,m,l,r,u,v⟩
      exact ⟨e,m,x.2-e.take,Prod.ext l.symm (by simp;omega),Prod.ext r.symm (by simp;omega)⟩
    rintro ⟨e,m,n,rfl,rfl⟩
    exact ⟨e,m,rfl,rfl,by simp,by simp [Nat.add_comm]⟩
  apply translate
  rw [eq]

end Problema.Orbit
