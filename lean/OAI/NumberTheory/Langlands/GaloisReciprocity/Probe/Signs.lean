module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.SignTest

import OAI.NumberTheory.Langlands.SignTrace

/-!
# Propagating the real signatures

First weight zero, by induction of real-place toggles. For even
weights cancel a line of opposite weight, for odd weights apply
even to the tensor square (the squares of both integer signatures
will have to vanish).
-/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open ArithmeticGeometry.Langlands Langlands

open Langlands.GlobalLanglandsGroup _root_.NumberField Langlands.NumberField
open scoped Classical

variable [PeriodRings]
    (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    {F : Type} [Field F] [NumberField F]
    {ℓ : ℕ} [Fact ℓ.Prime]
  (ι : QpBar ℓ ≃+* ℂ)

private def base : Prop :=
  ∀ {X : FRep (QpBar ℓ) (AbsGal ℚ)}, Cool ι X →
    Signs ι X (aut K (.id ℚ) ι X) 0

variable {K ι}
  {e : ClosureHom ℚ F}
  {X : FRep (QpBar ℓ) (AbsGal F)} {P : Param (ZF K e)}

private noncomputable def stamp (ι : QpBar ℓ ≃+* ℂ)
    (X : FRep (QpBar ℓ) (AbsGal F)) (w : InfinitePlace F) : ℂ :=
  if w.IsReal then ι (X.char w.galConj) else 0

variable [GeoAPI] [SatakeAPI K] [ArchAPI K] [IndGeomAPI] [IndFrobAPI]


omit [GeoAPI] in
private lemma total (b : base K ι) (hx : Cool ι X) (hp : Satake ι X P) :
    ∑ w, stamp ι X w = ∑ w, P.jTrace w := by
  let a := MotionArc.incl K e (ι := .id ℚ) (ι' := e) rfl
  have hy : Cool ι (X.galInd a.f) :=
    ⟨hx.geom.galInd _, hx.wt.galInd hx.geom.finitelyRamified _⟩
  let v : InfinitePlace ℚ := default
  have h := b hy v (IsTotallyReal.isReal v)
  rw [(hp.ind hx.geom.finitelyRamified a).aut_eq, zpow_zero, one_mul, Param.jTrace_ind] at h
  change ι ((X.galInd a.f).char v.galConj) = _ at h
  rw [FRep.char_galInd_galConj_rat, map_sum] at h
  simp only [apply_ite ι, map_zero] at h
  refine h.trans ?_
  exact Finset.sum_bij (fun w _ => w.val) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ => Subtype.ext)
    (fun w _ => ⟨⟨w, Subsingleton.elim ..⟩, @Finset.mem_univ _ (_) _, rfl⟩)
    (fun _ _ => rfl)


variable [Lines K] [GrunwaldAPI]

private lemma zero_weight (b : base K ι) (hx : Cool ι X) (hp : Satake ι X P) :
    Signs ι X P 0 := by
  intro v hv
  rw [zpow_zero, one_mul]
  obtain ⟨Y,d,_,hs⟩ := signs_line K e ι (· = v)
  let Q := aut K e ι Y
  have hy : Cool ι Y := ⟨d.geometric, d.hasWeight⟩
  have z : (∑ w, (if w = v then 2 * (stamp ι X w - P.jTrace w) else 0)) = 0 := by
    trans ∑ w, (stamp ι X w - stamp ι (X.tensor Y) w -
      (P.jTrace w - (P * Q).jTrace w))
    · apply Finset.sum_congr rfl
      intro w _
      by_cases hw : w.IsReal
      · have hq := d.signs w hw
        change ι (Y.char w.galConj) = Complex.I ^ (0:ℤ) * Q.jTrace w at hq
        rw [zpow_zero, one_mul] at hq
        simp only [stamp, ite_eq_left hw, FRep.char_tensor, j_mul, ← hq]
        rw [Pi.mul_apply, map_mul, hs w hw]
        split <;> ring
      · have hne : w ≠ v := fun e => hw (e.symm ▸ hv)
        simp [hne, stamp, hw, Param.jTrace, jTraceOf]
    · rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        total b hx hp, total b (hx.tensor hy) (hp.tensor d.satake)]
      exact sub_self _
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    mul_eq_zero, sub_eq_zero, stamp, ite_eq_left hv] at z
  exact z.resolve_left (by norm_num)


variable {w : ℤ}

private lemma even_weight (b : base K ι) (hx : X.Geometric) (hw : X.HasWeight ι w)
    (hp : Satake ι X P) (ev : Even w) : Signs ι X P w := by
  intro v hv
  obtain ⟨n,hn⟩ := ev
  have lab : LabelBalanced (fun _ : F →+* QpBar ℓ => n) (- -w) :=
    fun _ _ _ _ => by rw [neg_neg, hn]
  obtain ⟨Y,Q,d,_⟩ := Lines.of_balanced (K := K) e ι (-w) lab
  have h : Cool ι (X.tensor Y) :=
    ⟨hx.tensor d.geometric, by simpa using hw.tensor d.hasWeight⟩
  have hz := zero_weight b h (hp.tensor d.satake) v hv
  rw [FRep.char_tensor, Pi.mul_apply, map_mul, zpow_zero, one_mul, j_mul] at hz
  have ne : ι (Y.char v.galConj) ≠ 0 := by
    have s := Y.plus_add_minus v
    rw [d.dim] at s
    rw [Y.char_galConj, map_sub, map_natCast, map_natCast, sub_ne_zero]
    exact_mod_cast show Y.plusDim v ≠ Y.minusDim v by omega
  apply mul_right_cancel₀ ne
  unfold InfinitePlace.galConj
  rw [hz, d.signs v hv, mul_mul_mul_comm (Complex.I ^ w),
    ← zpow_add₀ Complex.I_ne_zero, add_neg_cancel, zpow_zero, one_mul]


private lemma signatures (b : base K ι) (hx : X.Geometric) (hw : X.HasWeight ι w)
    (hp : Satake ι X P) : Signs ι X P w := by
  rcases Int.even_or_odd w with ev|odd
  · exact even_weight b hx hw hp ev
  intro v hv
  have hz := even_weight b (hx.tensor hx) (hw.tensor hw) (hp.tensor hp) ⟨w, rfl⟩ v hv
  have hi : Complex.I ^ (w+w) = -1 := by
    rw [← two_mul, zpow_mul, zpow_ofNat, Complex.I_sq]
    exact odd.neg_one_zpow
  let s : ℤ := (X.plusDim v : ℤ) - X.minusDim v
  have hs : ι (X.char (v.loc.galMap (AbsGal.archConj v.Comp))) = s := by
    rw [← InfinitePlace.galConj]
    simp [X.char_galConj, s]
  obtain ⟨t,ht⟩ := j_integer P v
  rw [FRep.char_tensor, Pi.mul_apply, map_mul, hs, hi, j_mul, ht] at hz
  have e : s*s = -1 * (t*t) := by exact_mod_cast hz
  have : s = 0 ∧ t = 0 := by constructor <;> nlinarith
  rw [hs, ht, this.1, this.2, Int.cast_zero, mul_zero]

variable (K)

theorem archMatch [WeightConjugation] [FaceBound K] [LiftAPI K] [AllAngles K]
    [Weak K] [WeakBase K] {E : Type} [Field E] [NumberField E] (h : ImagQuad E) :
    ArchMatch K where
  spec {_ _ _} e {_ _ _ _ _} hx hw := ⟨AllAngles.angles e hx hw, signatures
    (fun hx => signs_rat h (Ground.rat K _ _) hx)
    hx hw (Weak.lift K e _ hx).satake⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
