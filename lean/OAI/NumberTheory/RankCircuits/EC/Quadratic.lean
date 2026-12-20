module
public import OAI.NumberTheory.RankCircuits.EC.Atlas

/-!
# Real quadratic functions on abelian groups
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

variable {G : Type*} [AddCommGroup G]

def Quadratic (f : G → ℝ) : Prop :=
  ∀ x y, f (x+y) + f (x-y) = 2*(f x + f y)

namespace Quadratic

variable {f : G → ℝ}

lemma zero (h : Quadratic f) : f 0 = 0 := by
  have := h 0 0
  simp only [add_zero,sub_zero] at this
  linarith

lemma dbl (h : Quadratic f) (x) : f (x+x) = 4*f x := by
  have := h x x; rw [sub_self,h.zero] at this; linarith

lemma neg (h : Quadratic f) (x) : f (-x) = f x := by
  have := h 0 x; rw [zero_add,zero_sub,h.zero] at this; linarith

lemma nsmul (h : Quadratic f) (n : ℕ) (x) : f (n • x) = n^2 * f x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [h.zero]
  | one => simp
  | more n ih ih' =>
    have := h ((n+1) • x) x
    rw [ih', show (n+1) • x - x = n • x by simp [add_smul], ih,←succ_nsmul] at this
    push_cast at *
    linarith

lemma zsmul (h : Quadratic f) (n : ℤ) (x) : f (n • x) = n^2 * f x := by
  cases n with
  | ofNat => simpa using h.nsmul _ x
  | negSucc => simp [negSucc_zsmul,h.neg,h.nsmul]; left; ring

lemma tors (h : Quadratic f) {x} (hx : IsOfFinAddOrder x) : f x = 0 := by
  have eq := h.nsmul (addOrderOf x) x
  rw [addOrderOf_nsmul_eq_zero,h.zero] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero _ (by exact_mod_cast hx.addOrderOf_pos.ne'))

lemma triple (h : Quadratic f) (x y z) :
    f (x+y+z) = f (x+y) + f (y+z) + f (x+z) - f x - f y - f z := by
  have a := h (x+y) z
  have b := h (y+z) x
  have c := h y (x-z)
  rw [show y+z+x = x+y+z by abel] at b
  rw [show y+(x-z) = x+y-z by abel, show y-(x-z) = y+z-x by abel] at c
  linarith [h x z]

def diff (h : Quadratic f) (x : G) : G →+ ℝ where
  toFun y := f (x+y) - f x - f y
  map_zero' := by simp [h.zero]
  map_add' y z := by rw [← add_assoc,h.triple]; ring

lemma diff_apply (h : Quadratic f) (x y) : h.diff x y = f (x+y) - f x - f y := rfl

lemma symm (h : Quadratic f) (x y) : h.diff x y = h.diff y x := by
  rw [diff_apply,diff_apply,add_comm]; ring

lemma add_tors (h : Quadratic f) (x) {y} (hy : IsOfFinAddOrder y) : f (x+y) = f x := by
  have eq : h.diff x y = 0 := by
    have e : addOrderOf y • h.diff x y = 0 := by rw [←map_nsmul,addOrderOf_nsmul_eq_zero,map_zero]
    exact (smul_eq_zero.mp e).resolve_left hy.addOrderOf_pos.ne'
  rw [diff_apply,h.tors hy,sub_zero] at eq
  exact sub_eq_zero.mp eq

open Filter Topology

lemma exists_of_upper (fz : f 0 = 0)
    (upper : ∀ x y, f (x+y) + f (x-y) ≤ 2*(f x + f y))
    (safe : G → Prop) (stable : ∀ x, safe x → safe (x+x))
    (sharp : ∀ x, safe x → f (x+x) = 4*f x)
    (B : ℝ) (lower : ∀ x, 4*f x - B ≤ f (x+x)) :
    ∃ q, Quadratic q ∧ (∀ x, f x - B ≤ q x ∧ q x ≤ f x) ∧
        ∀ x, safe x → q x = f x := by
  have b : 0 ≤ B := by have := lower 0; rw [add_zero,fz] at this; linarith
  let s (x) (n : ℕ) := f ((2^n : ℕ) • x) / 4^n
  have z (x) : s x 0 = f x := by simp [s]
  have step (x) (n) : s x (n+1) = s (x+x) n / 4 := by
    simp [s,pow_succ,mul_smul,two_smul]; ring

  have mono (x) : Antitone (s x) := by
    apply antitone_nat_of_succ_le
    intro n
    induction n generalizing x with
    | zero =>
      rw [step,z,z]
      have := upper x x; rw [sub_self,fz] at this; linarith
    | succ n ih =>
      rw [step x _,step x n]
      gcongr; exact ih _
  have low (x n) : f x - B ≤ s x n := by
    induction n generalizing x with
    | zero => rw [z]; linarith
    | succ n ih => rw [step]; linarith [lower x, ih (x+x)]
  let q x := ⨅ n, s x n
  have lim (x) : Tendsto (s x) atTop (𝓝 (q x)) :=
    tendsto_atTop_ciInf (mono x) ⟨_, by rintro _ ⟨n,rfl⟩; exact low x n⟩

  refine ⟨q,?_,?_,?_⟩
  · have dbl (x) : q x = q (x+x) / 4 := by
      exact tendsto_nhds_unique_of_eventuallyEq ((lim x).comp (tendsto_add_atTop_nat 1))
        ((lim (x+x)).div_const 4) (.of_forall (step x))
    have upper' (x y) : q (x+y) + q (x-y) ≤ 2*(q x + q y) := by
      apply le_of_tendsto_of_tendsto' ((lim _).add (lim _)) (((lim x).add (lim y)).const_mul 2)
      intro n
      simp only [s,smul_add,smul_sub,←add_div,←mul_div_assoc]
      exact div_le_div_of_nonneg_right (upper ..) (by positivity)
    intro x y
    have := upper' (x+y) (x-y)
    rw [show x+y+(x-y)=x+x by abel, show x+y-(x-y)=y+y by abel] at this
    linarith [upper' x y,dbl x,dbl y]
  · intro x
    exact ⟨ge_of_tendsto' (lim x) (low x), le_of_tendsto' (lim x)
      (fun n ↦ (mono x (Nat.zero_le n)).trans (z x).le)⟩
  · intro x hx
    refine tendsto_nhds_unique_of_eventuallyEq (lim x) tendsto_const_nhds (.of_forall ?_)
    intro n
    change s x n = f x
    induction n generalizing x with
    | zero => exact z x
    | succ n ih => rw [step,ih _ (stable _ hx),sharp x hx]; ring

end Quadratic
end OAI.NumberTheory.RankCircuits.EC
