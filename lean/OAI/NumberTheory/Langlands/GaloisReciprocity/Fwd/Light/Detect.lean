module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Light.Lift
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Smooth
public import OAI.NumberTheory.Langlands.PNT.IdealTheorem
import OAI.NumberTheory.Langlands.PNT.Vague
import OAI.NumberTheory.Langlands.PNT.Operations
import OAI.NumberTheory.Langlands.URep.Class.Terms
import OAI.NumberTheory.Langlands.UnitaryDualUnit
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.FRep.Basic

/-! Detecting trivial multiplicity and hence inner products. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Light

open FRep _root_.Filter GlobalLanglandsGroup
open scoped Topology ComplexConjugate

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {e : ClosureHom ℚ ℚ}
  {ℓ : ℕ} [Fact ℓ.Prime]
  {ι : QpBar ℓ ≃+* ℂ} {a : ℤ} {X Y : FRep (QpBar ℓ) (AbsGal ℚ)}

open PNT

private lemma smooth_real [IdealTheorem] {a : FinPlace ℚ → ℂ} {B : ℝ}
    (h : HasPNT (ideals ℚ) a 0) (b : ∀ v, ‖a v‖ ≤ B)
    {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (primeSum (fun x ↦ (f x : ℂ)) a) atTop (𝓝 0) := by
  have dom : HasPNT (ideals ℚ) (fun _ ↦ B) B := by
    simpa using (IdealTheorem.all ℚ).smul B
  unfold primeSum
  simpa [Complex.real_smul] using h.vague dom b hf hc

private lemma smooth [IdealTheorem] {a : FinPlace ℚ → ℂ} {B : ℝ}
    (h : HasPNT (ideals ℚ) a 0) (b : ∀ v, ‖a v‖ ≤ B)
    {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (primeSum f a) atTop (𝓝 0) := by
  let f₁ := Complex.re ∘ f
  let f₂ := Complex.im ∘ f
  have c₁ : HasCompactSupport f₁ := hc.comp_left (by simp)
  have c₂ : HasCompactSupport f₂ := hc.comp_left (by simp)
  have a₁ := smooth_real h b (Complex.continuous_re.comp hf) c₁
  have a₂ := smooth_real h b (Complex.continuous_im.comp hf) c₂
  have r := a₁.add (a₂.mul_const Complex.I)
  rw [zero_mul, add_zero] at r
  refine r.congr (fun t ↦ ?_)
  let g₁ (x) := (f₁ x : ℂ)
  let g₂ (x) := (f₂ x : ℂ)
  change primeSum g₁ a t + primeSum g₂ a t * Complex.I = _
  have h₁ : HasCompactSupport g₁ := c₁.comp_left (g := Complex.ofReal) (by simp)
  have h₂ : HasCompactSupport g₂ := c₂.comp_left (g := Complex.ofReal) (by simp)
  unfold primeSum
  rw [← tsum_mul_right, ← (prime_summable h₁ a t).tsum_add
    ((prime_summable h₂ a t).mul_right Complex.I)]
  refine tsum_congr fun v ↦ ?_
  let x := Real.log v.q - t
  rw [show f x = g₁ x + g₂ x * Complex.I from (Complex.re_add_im _).symm]
  ring

variable [IdealTheorem] [LocSmoothSM1 K]
variable {J : Type*} [Fintype J]

private lemma test_zero (P : J → URep.Class (ZF K e)) (c : J → ℂ)
    (h : HasPNT (ideals ℚ) (fun v ↦ ∑ j, c j * (P j).char (aFrob K e v)) 0) :
    ∑ j, c j * (URep.Class.homDim 1 (P j) : ℂ) = 0 := by
  refine LocSmoothSM1.test P c fun f hf hc ↦ ?_
  refine smooth (B := ∑ j, ‖c j‖ * (P j).dim) h (fun v ↦ ?_) hf.continuous hc
  apply (norm_sum_le _ _).trans
  simp_rw [norm_mul]
  gcongr
  exact URep.Class.norm_char_le _ _

theorem detect (P : J → URep.Class (ZF K e)) (c : J → ℂ) (d : ℝ)
    (h : HasPNT (ideals ℚ) (fun v ↦ ∑ j, c j * (P j).char (aFrob K e v)) d) :
    ∑ j, c j * (URep.Class.homDim 1 (P j) : ℂ) = d := by
  let Q : Option J → URep.Class (ZF K e) := fun j ↦ j.elim 1 P
  let b : Option J → ℂ := fun j ↦ j.elim (-d) c
  have h₀ : HasPNT (ideals ℚ) (fun _ ↦ -(d : ℂ)) (-d) := by
    simpa using ((IdealTheorem.all ℚ).smul (-d)).map Complex.ofRealCLM
  have x := test_zero Q b (by simpa [Fintype.sum_option, Q, b] using h₀.add h)
  classical
  have one : URep.Class.homDim (G := ZF K e) 1 1 = 1 := by
    rw [URep.Class.homDim_eq_of_simple _ _ URep.Class.simple_one URep.Class.simple_one, ite_eq_left rfl]
  simp [Fintype.sum_option, Q, b, one] at x
  exact (neg_add_eq_zero.mp x).symm

variable [PeriodRings] [GeoAPI] [ClearPNT]
variable {f g : Formal (ZF K e)}

theorem tally (cx : Clear ι a X) (cy : Clear ι a Y)
    (P : J → URep.Class (ZF K e)) (c : J → ℂ)
    (h : ∀ᶠ v in cofinite,
      note ι (-a + a) (X.dual.tensor Y) v 1 = ∑ j, c j * (P j).char (aFrob K e v)) :
    ∑ j, c j * (URep.Class.homDim 1 (P j) : ℂ) = X.homDim Y := by
  have m := (cx.dual.tensor cy).pnt (neg_add_cancel _)
  rw [← homDim_eq_invariant] at m
  simpa using detect P c (X.homDim Y) (by
    rw [Complex.ofReal_natCast]
    exact m.congr_cofinite (EventuallyEq.symm h))

private theorem pair (cx : Clear ι a X) (cy : Clear ι a Y)
    (p : Fits ι a X (value f)) (q : Fits ι a Y (value g))
    {s : Finset (UDual (ZF K e))} (sf : f.support ⊆ s) (sg : g.support ⊆ s) :
    ∑ d ∈ s, f d * g d = (X.homDim Y : ℝ) := by
  classical
  let P : s × s → URep.Class (ZF K e) := fun ij ↦ ij.1.val.val.dual * ij.2.val.val
  let c : s × s → ℂ := fun ij ↦ f ij.1 * (g ij.2 : ℂ)
  have expansion (z) :
      conj (value f z) * value g z = ∑ ij, c ij * (P ij).char z := by
    rw [value_eq f _ sf, value_eq g _ sg, ← s.sum_attach, map_sum, Fintype.sum_prod_type]
    rw [← s.sum_attach (fun d ↦ (g d : ℂ) * d.char z)]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [P, c, URep.Class.char_mul, Pi.mul_apply, URep.Class.char_dual, URep.Class.char_inv,
      map_mul, Complex.conj_ofReal]
    change _ = _ * (conj (i.val.char z) * j.val.char z)
    ring
  have h := tally cx cy P c (by
    filter_upwards [p.trace, q.trace, cx.conjugate] with v hp hq hx
    rw [← expansion, hp, hq, note_tensor, hx])
  rw [Fintype.sum_prod_type] at h
  have delta (i j : s) : URep.Class.homDim 1 (P (i, j)) = if i = j then 1 else 0 := by
    have iff : i.val.val = j.val.val ↔ i = j :=
      ⟨fun h ↦ Subtype.ext (UDual.ext h), by rintro rfl; rfl⟩
    dsimp [P]
    rw [URep.Class.homDim_mul_right, URep.Class.dual_dual, one_mul,
      URep.Class.homDim_eq_of_simple _ _ i.val.simple j.val.simple]
    simp only [iff]
  simp [delta, c] at h
  rw [← s.sum_attach]
  exact_mod_cast h

lemma Fits.single (cx : Clear ι a X) (p : Fits ι a X (value f)) (sx : X.Simple)
    {d} (e : f d = 1) : value f = d.char := by
  classical
  suffices f = Finsupp.single d 1 by ext z; simp [this]
  have hd : d ∈ f.support := Finsupp.mem_support_iff.mpr (by simp [e])
  have eq := pair cx cx p p (Finset.Subset.refl _) (by rfl)
  rw [sx.homDim_self, Nat.cast_one, ← Finset.add_sum_erase _ _ hd, e, mul_one, add_eq_left] at eq
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ mul_self_nonneg _)).mp eq
  ext i
  rw [Finsupp.single_apply]
  split
  · next h => exact h ▸ e
  · next h =>
      by_contra ne
      exact ne (mul_self_eq_zero.mp (z i (Finset.mem_erase.mpr
        ⟨Ne.symm h, Finsupp.mem_support_iff.mpr ne⟩)))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Light
