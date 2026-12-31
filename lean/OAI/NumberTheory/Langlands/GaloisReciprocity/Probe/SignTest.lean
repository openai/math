module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.AngleCuts
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.SignLines
public import OAI.NumberTheory.Langlands.FRep.TotalSigns
public import OAI.NumberTheory.Langlands.GeomAPI
import OAI.NumberTheory.Langlands.FRep.GeoInductionBasic
public import OAI.NumberTheory.Langlands.FRep.WeightsInd

import OAI.NumberTheory.Langlands.SignTrace
import OAI.NumberTheory.Langlands.FRep.Basic

/-!
# Sign comparison over ℚ
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open Langlands

open Langlands.GlobalLanglandsGroup _root_.NumberField Grid
open scoped Classical

variable [PeriodRings]
    (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    (e : ClosureHom ℚ ℚ)
    (v : InfinitePlace ℚ)
    {ℓ : ℕ} [Fact ℓ.Prime]
    (ι : QpBar ℓ ≃+* ℂ)
    (τ : ℚ →+* QpBar ℓ)

def SignedProfile (m : Multiset ℤ) (s t : ℤ) : Prop :=
  ∃ X : FRep (QpBar ℓ) (AbsGal ℚ),
    Cool ι X ∧ X.ht τ = m ∧ ι (X.char v.galConj) = s ∧ (aut K e ι X).jTrace v = t


variable {K e v ι τ}

private lemma rationalFace {k : ℕ} {m : Multiset ℤ} {s : ℤ}
    {X Y : FRep (QpBar ℓ) (AbsGal ℚ)}
    (hx : Cool ι X) (hy : Cool ι Y)
    (mx : X.ht τ = m) (my : Y.ht τ = m) (hf : Fits k m)
    (sx : ι (X.char v.galConj) = s) (sy : ι (Y.char v.galConj) = s) :
    FaceOff e ι (2*k) X Y where
  left := hx
  right := hy
  ht := by funext σ; rw [Subsingleton.elim σ τ, mx, my]
  interval σ := ⟨k, fun a ha => by
    rw [Subsingleton.elim σ τ, mx] at ha
    have := hf a ha
    unfold Has at this
    omega⟩
  chord {c} hc := by
    obtain ⟨u,hu⟩ := Sun.class_rat (sun_galConj (IsTotallyReal.isReal v)) hc.sun
    rw [← hu, FRep.char_conj, FRep.char_conj]
    exact ι.injective (sx.trans sy.symm)

section

variable [LiftAPI K] [GeoAPI] [SatakeAPI K] [ArchAPI K] [FaceBound K] [AllAngles K]

set_option backward.isDefEq.respectTransparency.types false in
private lemma compare (g : Ground K e ι) {k r : ℕ} {s t u : ℤ}
    (hx : SignedProfile K e v ι τ (r • urn k) s t)
    (hy : SignedProfile K e v ι τ (r • urn k) s u) :
    0 ≤ t * u := by
  obtain ⟨X,hx,mx,sx,tx⟩ := hx
  obtain ⟨Y,hy,my,sy,ty⟩ := hy
  have hf := (fits_urn k).nsmul r
  have b := FaceBound.bound g (rationalFace hx hy mx my hf sx sy)
  have ax := AllAngles.angles (K := K) e hx.geom hx.wt
  have ay := AllAngles.angles (K := K) e hy.geom hy.wt
  have ax' : (aut K e ι X).archWeights (ι.toRingHom.comp τ) = (r • urn k).map node := by
    simpa [mx, node] using ax τ
  have ay' : (aut K e ι Y).archWeights (ι.toRingHom.comp τ) = (r • urn k).map node := by
    simpa [my, node] using ay τ
  rw [score_rat _ (ax.hasRadial.mul ay.hasRadial.dual) (ι.toRingHom.comp τ) v,
    j_mul, tx, j_dual _ _ (g.unitary hy), ty, ← Int.cast_mul, Complex.intCast_re,
    angle_tensor, ax', ay', angleCost_nodes, hf.interaction_urn,
    ← mx, hx.geom.ht_card, ← sq] at b
  exact_mod_cast nonneg_of_mul_nonneg_right (sub_le_self_iff _ |>.mp b) gap_one_pos
end

variable [WeightConjugation]

private lemma Cool.rat_mirror {X : FRep (QpBar ℓ) (AbsGal ℚ)}
    (hx : Cool ι X) (τ : ℚ →+* QpBar ℓ) : X.ht τ = mirror (X.ht τ) := by
  let b := ι.toRingHom.comp τ
  have z : b = (starRingEnd ℂ).comp b := Subsingleton.elim ..
  simpa [mirror] using hx.geom.weight_conjugate hx.wt ι.toRingHom
    (τ := τ) (τ' := τ) (DFunLike.congr_fun z)

omit [PeriodRings] [WeightConjugation] in
private lemma symmetric_two {m : Multiset ℤ} (hc : m.card = 2) (hm : m = mirror m)
    {a} (ha : a ∈ m) : m = {a}+{-a} := by
  obtain ⟨m,rfl⟩ := Multiset.exists_cons_of_mem ha
  obtain ⟨b,rfl⟩ := Multiset.card_eq_one.mp (by simpa using hc : m.card = 1)
  have h := congrArg Multiset.sum hm
  simp [mirror] at h
  have : b = -a := by omega
  simp [this]


variable [GeoAPI] [SatakeAPI K] [ArchAPI K]
  [Lines K] [IndGeomAPI] [IndFrobAPI]
  {E : Type} [Field E] [NumberField E]

set_option backward.isDefEq.respectTransparency.types false in
private lemma pair (h : ImagQuad E) (a : ℤ) :
    SignedProfile K e v ι τ ({a}+{-a}) 0 0 := by
  let f := ClosureHom.of (algebraMap ℚ E)
  let b := MotionArc.incl K f (rfl : f.comp e = _)
  let σ : E →ₐ[ℚ] QpBar ℓ := IsAlgClosed.lift
  obtain ⟨X,d⟩ := exists_dial K h (f.comp e) ι σ.toRingHom a
  have hy : Cool ι (X.galInd b.f) :=
    ⟨d.geometric.galInd _, d.hasWeight.galInd d.geometric.finitelyRamified _⟩
  have nv (w : InfinitePlace E) : ¬ w.IsReal :=
    InfinitePlace.not_isReal_iff_isComplex.mpr (imag_complex h w)
  refine ⟨_, hy, symmetric_two ?_ (hy.rat_mirror τ) ?_, ?_, ?_⟩
  · rw [hy.geom.ht_card, FRep.dim_galInd X b.f b.f.finite, d.dim, mul_one,
      Subsingleton.elim b.f.base (algebraMap ℚ E), RingHom.degree_algebraMap, h.1]
  · rw [d.geometric.ht_galInd]
    exact Multiset.mem_sum.mpr ⟨⟨σ.toRingHom, Subsingleton.elim ..⟩, by rw [d.ht]; simp⟩
  · simp [FRep.char_galInd_galConj_rat, nv]
  · rw [(d.satake.ind d.geometric.finitelyRamified b).aut_eq, Param.jTrace_ind]
    simp [Param.jTrace, jTraceOf, nv]


variable [LiftAPI K] [FaceBound K] [AllAngles K] [GrunwaldAPI]

lemma signs_test (h : ImagQuad E) (g : Ground K e ι) :
    SignTests (SignedProfile K e v ι τ) where
  zero := by
    refine ⟨_, Cool.zero, FRep.ht_zero _, by simp, ?_⟩
    let X : FRep (QpBar ℓ) (AbsGal ℚ) := 0
    have : aut K e ι X = 0 := by
      rw [← Param.dim_eq_zero_iff, g.dim Cool.zero]
      exact FRep.dim_zero
    change (aut K e ι X).jTrace v = _
    rw [this, Param.jTrace, jTraceOf]
    split <;> simp [Param.locInf]
  add := by
    rintro _ _ _ _ _ _ ⟨X,hx,rfl,sx,tx⟩ ⟨Y,hy,rfl,sy,ty⟩
    refine ⟨_, hx.prod hy, hx.geom.ht_prod hy.geom τ, ?_, ?_⟩
    · rw [FRep.char_prod]
      simp [sx, sy]
    · rw [g.prod hx hy, j_add, tx, ty, Int.cast_add]
  pair := pair h
  plus := by
    obtain ⟨X,d,t,s⟩ := signs_line K e ι (fun _ => False)
    have hv := IsTotallyReal.isReal v
    specialize s v hv
    exact ⟨X, ⟨d.geometric, d.hasWeight⟩, t τ, by simpa using s, by
      simpa using (d.signs v hv).symm.trans s⟩
  minus := by
    obtain ⟨X,d,t,s⟩ := signs_line K e ι (fun _ => True)
    have hv := IsTotallyReal.isReal v
    specialize s v hv
    exact ⟨X, ⟨d.geometric, d.hasWeight⟩, t τ, by simpa using s, by
      simpa using (d.signs v hv).symm.trans s⟩
  compare _ := compare g

lemma signs_rat (h : ImagQuad E) (g : Ground K e ι)
    {X : FRep (QpBar ℓ) (AbsGal ℚ)} (hx : Cool ι X) :
    Signs ι X (aut K e ι X) 0 := by
  intro v _
  let τ := algebraMap ℚ (QpBar ℓ)
  obtain ⟨t,ht⟩ := j_integer (aut K e ι X) v
  let s : ℤ := (X.plusDim v : ℤ) - X.minusDim v
  have hs : ι (X.char v.galConj) = s := by simp [FRep.char_galConj, s]
  have hm : SignedProfile K e v ι τ (X.ht τ) s t := ⟨X, hx, rfl, hs, ht⟩
  have eq := (signs_test h g).rigid hm ((hx.rat_mirror τ) ▸ hm)
  change ι (X.char v.galConj) = _
  rw [hs, ht, eq, zpow_zero, one_mul]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
