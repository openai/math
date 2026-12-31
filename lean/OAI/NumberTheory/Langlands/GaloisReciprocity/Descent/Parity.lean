module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Descent.Rational
import OAI.NumberTheory.Langlands.ParamRestriction
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.FRep.GeomBasic

/-!
# Standalone parity implication for fixed comparison

See `OAI.NumberTheory.Langlands.GaloisReciprocity.Parity` for the reduction at parameter level (used
in our
main reciprocity proof, with hypotheses including all comparisons). For
a literal `prop:parity` here, we work throughout at one comparison.
We combine the parity and field changes: induce the parameter from the
given field and change its weight to zero; undo the weight change and
restrict back; make a single constituent selection over the given field.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Descent

open _root_.NumberField _root_.Filter GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F]
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {X : FRep (QpBar p) (AbsGal F)}
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {e : ClosureHom ℚ F} {P : Param (ZF K e)}

open Selection

variable [PeriodRings] [HasCoeff K] [ParamCorr K] [LocCompatible K]

variable [Corr K] [IsobarSatake] [GeoAPI] [GeoWeightPurity] in
lemma ForwardHere.lift (h : ForwardHere F ι) (hg : X.Geometric) :
    Liftable K e ι X := by
  refine ⟨hg, fun {Y} hs hy => ?_⟩
  have hY := hg.of_subquotient hy
  obtain ⟨w, hw⟩ := hY.simple_weight hs ι
  obtain ⟨n, _, π, hm⟩ := h hs hY hw
  obtain ⟨P, hs', hp⟩ := of_cusp ι Y w K e π
  exact ⟨P, hs', hm.mono fun v hv => (hp v hv).2⟩

variable [RealCuspCorr K] [LiftAPI K] [ArchAPI K]

/-- Over ℚ every unitary L-algebraic global parameter has a realization. -/
lemma RationalZero.autImage {r : ClosureHom ℚ ℚ} {T : Param (ZF K r)}
    (h : RationalZero ι) (ha : T.LAlg) (hu : T.Unitary) :
    AutImage ι T := by
  induction T using Param.simple_induction with
  | zero => exact AutImage.zero
  | add _ _ h₁ h₂ =>
    obtain ⟨hL, hR⟩ := Param.lAlg_add.mp ha
    rw [Param.unitary_add] at hu
    exact (h₁ hL hu.1).add (h₂ hR hu.2)
  | simple T hs =>
    have : NeZero T.dim := ⟨hs.dim_pos.ne'⟩
    obtain ⟨σ, he⟩ := RealCuspCorr.surjective r T hs rfl
    rw [← he] at ha hu ⊢
    have hz := (RealCuspCorr.unitary r σ 0).mp (by simpa using hu)
    obtain ⟨X, hg, hx⟩ := h ((realCusp_lAlg K r σ).mpr ha) (by simpa using hz)
    exact ⟨X, hg, (reciprocal_iff K r σ).mp hx⟩

variable [Corr K] [IsobarSatake] [GeoAPI] [GeoWeightPurity] [SatakeAPI K]
  [AdjAPI K] [Lines K]
  {E : Type} [Field E] [NumberField E]

/-- Every simple L-algebraic global parameter has a realization. -/
lemma RationalZero.change (h : RationalZero ι) (hf : ForwardHere F ι)
    (hE : ImagQuad E) (ha : P.LAlg) (hs : P.Simple) :
    AutImage ι P := by
  let r := ClosureHom.id ℚ
  let e' := ClosureHom.of (algebraMap ℚ E)
  obtain ⟨a, _⟩ := MotionArc.exists_arc K r e e
  obtain ⟨b, _⟩ := MotionArc.exists_arc K r e' e'
  obtain ⟨w, hw⟩ := ha.exists_hasWeight hs
  obtain ⟨Y, Q, hQ⟩ := Lines.imag (K := K) e' ι hE (-w)
  let T := P.ind a.map
  let H := Q.ind b.map
  have ht : AutImage ι (T * H) :=
    h.autImage ((ha.ind a).mul (hQ.lAlg.ind b))
      (by simpa using (hw.ind a).mul (hQ.hasRadial.hasWeight.ind b))
  have hi : AutImage ι ((T * H * H.dual).comp a.map) :=
    (ht.mul (hQ.autImage.ind b).dual).res a
  have hne : H ≠ 0 := AdjRules.ne b (by
    rw [← Param.dim_pos_iff, hQ.satake.dim, hQ.dim]
    exact Nat.one_pos)
  obtain ⟨Z, hg, hz⟩ := hi
  refine (hf.lift hg).select ?_
  rw [hz.aut_eq]
  exact (AdjRules.le_res_ind a P).trans
    (Param.comp_monotone _ (AdjRules.le_tensor_dual hne))

variable (K)
include K

/-- From rational weight zero realizations and cofinite matching, to existence
and uniqueness of realizations for L-algebraic cusps. -/
theorem parity_of_inputs (hE : ImagQuad E) : InverseReduction := by
  intro p _ ι h F _ _ hf n _ σ ha
  let e := ClosureHom.of (algebraMap ℚ F)
  have hs := RealCuspCorr.simple (K := K) e σ
  obtain ⟨X, hg, hm⟩ := h.change hf hE ((realCusp_lAlg K e σ).mp ha) hs
  have simple {Y} (hg : Y.Geometric) (hm : Satake ι Y (σ.coeff K e)) : Y.Simple := by
    rw [← (hf.lift (K := K) (e := e) hg).simple_iff, hm.aut_eq]
    exact hs
  refine ⟨X, ⟨simple hg hm, hg, hm.dim.symm.trans (RealCuspCorr.dim _ _)⟩,
    (reciprocal_iff K e σ).mpr hm, ?_, fun Y hg' hy => ?_⟩
  · have hs := simple hg hm
    obtain ⟨w, hw⟩ := hg.simple_weight hs ι
    refine ⟨w, neg_eq_iff_eq_neg.mpr (hg.arithWeight_eq hw hs.dim_pos), ?_⟩
    rw [neg_div, ← add_eq_zero_iff_eq_neg, ← RealCuspCorr.unitary (K := K) e]
    push_cast
    exact (hm.hasWeight_iff w).mpr hw
  have hm' := (reciprocal_iff K e σ).mp hy
  exact hm.left_unique hm' hg.isContinuous hg'.isContinuous
    (simple hg hm).semisimple (simple hg' hm').semisimple

end OAI.NumberTheory.Langlands.GaloisReciprocity.Descent
