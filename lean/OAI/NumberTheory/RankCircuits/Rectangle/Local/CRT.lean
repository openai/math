module
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Principal

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

structure Fork (x y : P.T) : Prop where
  left : P.Clean x
  right : P.Clean y
  cop : IsCoprime (P.ι x) (P.ι y)

variable {P} {x y z : P.T} {a b : P.F}

namespace Fork

@[symm] lemma symm (h : P.Fork x y) : P.Fork y x :=
  ⟨h.right,h.left,h.cop.symm⟩

lemma clean (h : P.Fork x y) : P.Clean (x*y) := h.left.mul h.right

lemma mul (h : P.Fork x y) (k : P.Fork x z) : P.Fork x (y*z) :=
  ⟨h.left,h.right.mul k.right, by rw [map_mul]; exact h.cop.mul_right k.cop⟩

lemma powers (h : P.Fork x y) (m n : ℕ) : P.Fork (x^m) (y^n) :=
  ⟨h.left.pow _,h.right.pow _, by rw [map_pow,map_pow]; exact h.cop.pow⟩

lemma combine (h : P.Fork x y) (ex : P.atX x a = P.atX x b) (ey : P.atX y a = P.atX y b) :
    P.atX (x*y) a = P.atX (x*y) b := by
  rw [P.atX_eq,map_mul]
  exact h.cop.mul_dvd (P.atX_eq.mp ex) (P.atX_eq.mp ey)

lemma combine_zero (h : P.Fork x y) (ex : P.atX x a = 0) (ey : P.atX y a = 0) :
    P.atX (x*y) a = 0 := by
  rw [P.atX_zero,map_mul]
  exact h.cop.mul_dvd (P.atX_zero.mp ex) (P.atX_zero.mp ey)

end Fork

variable (P) in
/-- A projector for the first side -/
def focusOn (x y : P.T) : P.F :=
  Classical.epsilon fun a => P.atX x a = 1 ∧ P.atX y a = 0

lemma Fork.focus (h : P.Fork x y) :
    P.atX x (P.focusOn x y) = 1 ∧ P.atX y (P.focusOn x y) = 0 := by
  unfold focusOn
  apply Classical.epsilon_spec (p := fun a => P.atX x a = 1 ∧ P.atX y a = 0)
  obtain ⟨a,b,e⟩ := h.cop
  exact ⟨b*P.ι y, by simpa [P.atX_self] using congrArg (P.atX x) e,
    by rw [map_mul,P.atX_self,mul_zero]⟩

lemma Fork.glue (h : P.Fork x y) (a b : P.F) :
    ∃ c, P.atX x c = P.atX x a ∧ P.atX y c = P.atX y b :=
  ⟨P.focusOn x y*(a-b)+b, by simp [h.focus], by simp [h.focus]⟩


lemma fork_prod {I : Type} {s : Finset I} {f : I → P.T} (hx : P.Clean x)
    (h : ∀ i ∈ s, P.Fork x (f i)) : P.Fork x (∏ i ∈ s, f i) :=
  ⟨hx,P.clean_prod (fun i hi => (h i hi).right), by
    rw [map_prod]; exact IsCoprime.prod_right (fun i hi => (h i hi).cop)⟩

variable (P)

lemma fork_beta {i k} (ne : i ≠ k) : P.Fork (P.β i) (P.β k) := by
  refine ⟨P.clean_beta _,P.clean_beta _,?_⟩
  have h : P.U^(P.c i k) ∈ box (P.β i) (P.β k) := by
    rw [P.box_beta ne]; exact box_right _ _
  obtain ⟨a,b,e⟩ := mem_box.mp h
  obtain ⟨z,hz⟩ := (P.U_unit.pow (P.c i k)).exists_right_inv
  rw [← map_pow,e,map_add,map_mul,map_mul] at hz
  exact ⟨z*P.ι a,z*P.ι b, hz ▸ (by ring)⟩

lemma fork_X {j k} (ne : j ≠ k) : P.Fork (P.X j) (P.X k) := by
  rw [P.X_prod]
  refine (fork_prod (P.clean_X _) (fun σ _ => ?_)).symm
  rw [P.X_prod]
  exact (fork_prod (P.clean_beta _) (fun τ _ =>
    P.fork_beta (fun h => ne (congrArg Prod.fst h)))).symm

end OAI.NumberTheory.RankCircuits.WPrism
