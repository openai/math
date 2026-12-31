module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.LatticeData.Low
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Term
public import Mathlib.Algebra.Order.Hom.Monoid
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Valuative
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Unique
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Normal

/-!
# The lattice functional α

Lift an additive score on systems to a rational-linear functional on
tropical terms. Apply to the infimum of gains.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Trop

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

namespace Lift

variable (g : System k R → ℝ) (mono : Monotone g)
variable (mul : ∀ X Y, g (X * Y) = g X + g Y)

def Rel (D : Trop k R) (r : ℝ) :=
  ∃ n : ℕ, 0 < n ∧ ∃ X Y : System k R,
    n • D = X.term - Y.term ∧ n • r = g X - g Y

lemma total (D : Trop k R) : ∃ r, Rel g D r := by
  obtain ⟨n, hn, X, Y, he⟩ := exists_scaled D
  refine ⟨(g X - g Y)/n, n, hn, X, Y, he, ?_⟩
  rw [nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]

include mul

lemma one : g 1 = 0 := by simpa using (mul 1 1).symm

lemma pow (X : System k R) (n : ℕ) : g (X ^ n) = n • g X := by
  induction n with
  | zero => rw [pow_zero, one g mul, zero_smul]
  | succ n ih => rw [pow_succ, mul, ih, succ_nsmul]


lemma sub {D E : Trop k R} {r s : ℝ} (h : Rel g D r) (i : Rel g E s) :
    Rel g (D-E) (r-s) := by
  obtain ⟨m, hm, X, Y, hD, hr⟩ := h
  obtain ⟨n, hn, A, B, hE, hs⟩ := i
  refine ⟨n*m, Nat.mul_pos hn hm, X^n * B^m, Y^n * A^m, ?_, ?_⟩
  · rw [smul_sub, mul_smul, hD, mul_comm n m, mul_smul, hE, smul_sub, smul_sub]
    simp only [System.term_mul, System.term_pow]
    abel
  · rw [smul_sub, mul_smul, hr, mul_comm n m, mul_smul, hs, smul_sub, smul_sub]
    simp only [mul, pow g mul]
    abel

include mono

lemma nonneg {D : Trop k R} {r : ℝ} (h : Rel g D r) (hD : 0 ≤ D) : 0 ≤ r := by
  obtain ⟨n, hn, X, Y, he, hr⟩ := h
  obtain ⟨Z, hZ⟩ := (Y.term_le_iff X).mp (sub_nonneg.mp (he ▸ nsmul_nonneg hD n))
  have := mono hZ
  rw [mul, mul, add_le_add_iff_right] at this
  rwa [← nsmul_nonneg_iff hn.ne', hr, sub_nonneg]

lemma le {D E : Trop k R} {r s : ℝ} (h : Rel g D r) (i : Rel g E s) (he : D ≤ E) :
    r ≤ s :=
  sub_nonneg.mp (nonneg g mono mul (sub g mul i h) (sub_nonneg.mpr he))


public theorem exists_lift : ∃ α : Trop k R →+o ℝ, ∀ X, α X.term = g X := by
  choose f hf using total g
  have eq (D r) (h : Rel g D r) : f D = r :=
    le_antisymm (le g mono mul (hf D) h le_rfl) (le g mono mul h (hf D) le_rfl)
  have hs (D E) : f (D - E) = f D - f E := eq _ _ (sub g mul (hf D) (hf E))
  let α : Trop k R →+o ℝ := {
    toFun := f
    map_zero' := by simpa using hs 0 0
    map_add' := fun D E => by rw [← sub_eq_iff_eq_add, ← hs, add_sub_cancel_right]
    monotone' := fun D E => le g mono mul (hf D) (hf E) }
  refine ⟨α, fun X => eq _ _ ?_⟩
  exact ⟨1, Nat.one_pos, X, 1, by simp, by simp [one g mul]⟩

end Lift

namespace LatticeData

public section

open Filter Topology

variable {L : Type*} [Lattice L] [Nonempty L]
variable (w : LatticeData k R L)

/-- The lattice functional. -/
def alpha : Trop k R →+o ℝ :=
  (Lift.exists_lift w.low w.low_mono w.low_mul).choose

lemma alpha_term (X : System k R) : w.alpha X.term = w.low X :=
  (Lift.exists_lift w.low w.low_mono w.low_mul).choose_spec X

lemma alpha_prin (u : Rˣ) (A : L) :
    w.alpha (prin k u) = w.deg (w.perm u A) - w.deg A := by
  rw [← System.term_single, alpha_term, w.low_single u A, gain, act_single]


lemma alpha_le {X : System k R} {A B : L} (h : X.sub ≤ w.binds A B) :
    w.alpha X.term ≤ w.deg B - w.deg A := by
  rw [alpha_term]
  exact (w.low_le X A).trans (sub_le_sub_right (w.mono ((w.act_le ..).mpr h)) _)

theorem tendsto_alpha (u : Rˣ) (A : L) :
    Tendsto (fun m : ℕ =>
      (w.deg (A ⊔ w.perm (u ^ (2^m : ℕ)) A) - w.deg A) / 2^m)
      atTop (𝓝 (w.alpha (pair k (u : R)))) := by
  rw [← System.term_pencil, alpha_term]
  simpa only [gain, act_pencil] using w.tendsto_pencil u A

/-- A width step exact for the lattice functional. -/
@[expose] def Exact (X : System k R) (A B : L) : Prop :=
  w.act X A ≤ B ∧ w.alpha X.term = w.deg B - w.deg A

lemma exact_single (u : Rˣ) (A : L) :
    w.Exact (System.single k u) A (w.perm u A) := by
  rw [Exact, act_single, System.term_single, w.alpha_prin u A]
  exact ⟨le_rfl, rfl⟩

lemma exact_one (A : L) : w.Exact 1 A A := by simpa using w.exact_single 1 A

variable {w} {X Y : System k R} {A B C : L}

lemma Exact.binds (h : w.Exact X A B) : X.sub ≤ w.binds A B :=
  (w.act_le ..).mp h.1


lemma Exact.mul (h : w.Exact X A B) (i : w.Exact Y B C) :
    w.Exact (X * Y) A C := by
  constructor
  · rw [mul_comm, act_mul]
    exact (w.act_mono Y h.1).trans i.1
  · rw [System.term_mul, map_add, h.2, i.2]
    abel

lemma Exact.abs_le (h : w.Exact X A B) (i : w.Exact Y A C) :
    w.alpha |X.term - Y.term| ≤ w.deg (B ⊔ C) - w.deg (B ⊓ C) := by
  have he : w.act (X ⊔ Y) A ≤ B ⊔ C := by rw [sup_act]; exact sup_le_sup h.1 i.1
  have hl := w.alpha_le ((w.act_le ..).mp he)
  have ha : |X.term - Y.term| = ((X ⊔ Y).term - Y.term) + ((X ⊔ Y).term - X.term) := by
    rw [System.term_sup]
    ext t
    rw [eval_abs, map_add, map_sub, map_sub, map_sub, eval_sup]
    rcases le_total (eval t X.term) (eval t Y.term) with hle | hle
    · rw [sup_of_le_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]
      abel
    · rw [sup_of_le_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
      abel
  rw [ha, map_add, map_sub, map_sub, h.2, i.2]
  linarith [w.modular B C]


variable (w)

omit [Nonempty L] in
lemma act_eq (v : LatticeData k R L) (hp : w.perm = v.perm) : w.act = v.act := by
  funext X A
  exact eq_of_forall_ge_iff fun _ => by rw [act_le_units, act_le_units, hp]

lemma alpha_add (v z : LatticeData k R L)
    (hv : w.perm = v.perm) (hz : w.perm = z.perm)
    (hd : ∀ A, w.deg A = v.deg A + z.deg A) (D : Trop k R) :
    w.alpha D = v.alpha D + z.alpha D := by
  obtain ⟨A⟩ := ‹Nonempty L›
  refine w.manyUnits.unique w.alpha (v.alpha + z.alpha) (fun u => ?_) D
  refine tendsto_nhds_unique (w.tendsto_alpha u A) ?_
  change Tendsto _ _ (𝓝 (v.alpha _ + z.alpha _))
  convert (v.tendsto_alpha u A).add (z.tendsto_alpha u A) using 1
  ext m
  rw [hd, hd, ← hv, ← hz]
  ring

variable {w}

lemma Exact.component (h : w.Exact X A B) (v z : LatticeData k R L)
    (hv : w.perm = v.perm) (hz : w.perm = z.perm)
    (hd : ∀ A, w.deg A = v.deg A + z.deg A) :
    v.Exact X A B := by
  have hva : v.act X A ≤ B := (w.act_eq v hv) ▸ h.1
  have hza : z.act X A ≤ B := (w.act_eq z hz) ▸ h.1
  refine ⟨hva, le_antisymm (v.alpha_le ((v.act_le ..).mp hva)) ?_⟩
  have e := h.2
  rw [w.alpha_add v z hv hz hd, hd, hd] at e
  linarith [z.alpha_le ((z.act_le ..).mp hza)]

end
end LatticeData
end OAI.NumberTheory.Langlands.FundamentalCurve.Trop
