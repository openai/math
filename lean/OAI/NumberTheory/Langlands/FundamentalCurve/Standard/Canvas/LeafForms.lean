module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Audition
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Leaves
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Fiber
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# On a field cover
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open CategoryTheory Sites Forms Via

variable {k : Type} [Field k] [Points k]
variable {ι ν μ : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]

namespace Canvas

open Songbook Shape Filter Topology
variable {C : Canvas k} {i j l : Timed}
  {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]


variable {A A' : OpenSubgroup C.K} {p : C.G.Z → H →L[ℂ] H}

/-- Extra law: the maps on height form a right action. -/
structure Phrasing (p : C.G.Z → H →L[ℂ] H) : Prop where
  one x : p 1 x = x
  mul z w x : p (z*w) x = p w (p z x)


abbrev CoverRep (C : Canvas k) (A : OpenSubgroup C.K) (i : Timed) (ι : Type) [Fintype ι] [DecidableEq ι] :=
  FrameRep (C.over A i.obj) ι

/-- Invariant tensors for coefficients over a field. -/
abbrev FieldTones (p : C.G.Z → H →L[ℂ] H) (ρ : C.CoverRep A i ι) :=
  knot (fun g : A => p (1,g.val)) (fun g => (ρ (C.on A i.obj g)).val)

abbrev Here (C : Canvas k) (A : OpenSubgroup C.K) (i : Timed) := C.Has A i.obj
abbrev Verse {A : OpenSubgroup C.K} (a : C.Here A i) := SheetRep a.sheets

variable [Fintype (Leaves A)] [DecidableEq (Leaves A)]
variable {a : C.Here A i}

abbrev verseRep (V : Verse a ι) : C.CoverRep A i ι := V.fiber a.isStab
abbrev verseFlat (V : Verse a ι) : C.Co i (Leaves A × ι) := V.flat

/-- Harmonic sections with coefficients over a field. -/
abbrev FieldSections (U : C.Scorebook) (L : C.Card) (V : Verse a ι) :=
  Sections U L (verseFlat V)
def baseLeaf (A : OpenSubgroup C.K) : Leaves A := ↑(1 : C.K)

section
variable {S T : Type}

def leafCol (s : S) : Col (S × ι) H →ₗ[ℂ] Col ι H where
  toFun x := WithLp.toLp _ (fun j => x (s,j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq ι] [Fintype ν] [DecidableEq ν] in
theorem leaf_route [Fintype S] [DecidableEq S] (r : T → S) (m : T → Matrix ν ι ℂ)
    (x : Col (S × ι) H) (t) :
    leafCol t (mix (route r m) x) = mix (m t) (leafCol (r t) x) :=
  PiLp.ext fun j => route_eval r m x.ofLp t j

end

namespace Phrasing
variable (b : Phrasing p) (V : Verse a ι)

def hop (b : Phrasing p) (V : Verse a ι) : SheetAction (leafAction A) (Col ι H) where
  ma g s x := lines (p (1,g)⁻¹) (mix (V.mat (C.pi i.obj g) s).val x)
  one s x := by
    rw [map_one,V.mat_one,Units.val_one,mix_one, Prod.mk_one_one, inv_one]
    exact PiLp.ext fun _ => b.one _
  mul g h s x := by
    rw [map_mul,V.mat_mul,Units.val_mul,a.sheets_pi,mix_mul,← lines_mix]
    rw [show ((1,g*h) : C.G.Z) = (1,g) * (1,h) from Prod.ext (one_mul 1).symm rfl, mul_inv_rev]
    exact PiLp.ext fun _ => b.mul ..
omit [Fintype (Leaves A)] [DecidableEq (Leaves A)] [Points k] in
theorem ma_eq (g s x y) :
    (b.hop V).ma g s x = y ↔ lines (p (1,g)) y = mix (V.mat (C.pi i.obj g) s).val x := by
  unfold hop
  constructor
  · rintro rfl
    exact PiLp.ext fun _ =>
      (b.mul ..).symm.trans (by rw [inv_mul_cancel,b.one])
  · intro e
    dsimp only
    rw [← e]
    exact PiLp.ext fun _ =>
      (b.mul ..).symm.trans (by rw [mul_inv_cancel,b.one])

omit [Points k] in
theorem parallel (x) :
    (b.hop V).Parallel (fun s => leafCol s x) ↔ x ∈ Tones p (verseFlat V) := by
  have e g s :
      leafCol (leafAction A g s) (mix (V.flat (C.pi i.obj g)).val x) =
        mix (V.mat (C.pi i.obj g) s).val (leafCol s x) := by
    rw [← a.sheets_pi]; exact PiLp.ext fun r => V.flat_eval _ x.ofLp s r
  constructor
  · intro hx g
    ext ⟨s,r⟩
    obtain ⟨s,rfl⟩ := (leafAction A g).surjective s
    exact congrArg (·.ofLp r) (((b.ma_eq ..).mp (hx g s).symm).trans (e g s).symm)
  · intro hx g s
    refine Eq.symm ((b.ma_eq ..).mpr ((congrArg (leafCol _) (hx g)).trans (e g s)))
omit [Points k] [Fintype (Leaves A)] [DecidableEq (Leaves A)] in
theorem fixed (x) :
    (b.hop V).Fixed (baseLeaf A) (subgroupIncl A.toSubgroup) x ↔
      x ∈ FieldTones p (verseRep V) :=
  forall_congr' (fun _ => b.ma_eq ..)

/-- Evaluation linear map. -/
def drop : Tones p (verseFlat V) →ₗ[ℂ] FieldTones p (verseRep V) :=
  ((leafCol (baseLeaf A)).comp (Tones p (verseFlat V)).subtype).codRestrict _ (fun x =>
    (b.fixed ..).mp ((b.hop V).fixed_of_parallel
      ⟨.subtypeVal, fun h => (fixes_leaf ..).mpr h.property, fun e =>
        ⟨⟨_,(fixes_leaf ..).mp e⟩,rfl⟩⟩ ((b.parallel ..).mpr x.property)))
omit [Points k] in
theorem drop_bijective : Function.Bijective (b.drop V) := by
  let e := (b.hop V).fiberEquiv ⟨inferInstance, MulAction.exists_smul_eq C.K⟩
    (show IsSheetStab (leafAction A) (baseLeaf A) (subgroupIncl A.toSubgroup) from
      ⟨.subtypeVal, fun h => (fixes_leaf ..).mpr h.property, fun e =>
        ⟨⟨_,(fixes_leaf ..).mp e⟩,rfl⟩⟩)
  constructor
  · intro x y eq
    have h : (⟨_,(b.parallel V _).mpr x.property⟩ : {u // (b.hop V).Parallel u}) =
        ⟨_,(b.parallel V _).mpr y.property⟩ :=
      e.injective (Subtype.ext (by have h := congrArg Subtype.val eq; exact h))
    refine Subtype.ext (PiLp.ext ?_)
    rintro ⟨s,r⟩
    exact congrArg (fun x => x.val s r) h
  · intro y
    obtain ⟨⟨z,hz⟩,hy⟩ := e.surjective ⟨_,(b.fixed ..).mpr y.property⟩
    exact ⟨⟨WithLp.toLp _ (fun i => z i.1 i.2),(b.parallel ..).mp hz⟩,
      Subtype.ext (by have h := congrArg Subtype.val hy; exact h)⟩

def descent [CompleteSpace H] :
    Tones p (verseFlat V) ≃L[ℂ] FieldTones p (verseRep V) :=
  have : CompleteSpace (Tones p (verseFlat V)) := by unfold Tones; infer_instance
  (LinearEquiv.ofBijective (b.drop V) (b.drop_bijective V)).toContinuousLinearEquivOfContinuous
    (by
      change Continuous (b.drop V)
      rw [continuous_induced_rng]
      change Continuous (fun x : Tones p (verseFlat V) => WithLp.toLp 2 (fun i => x.val (baseLeaf A,i)))
      fun_prop)

end Phrasing
namespace Audition

variable [CompleteSpace H] {U : C.Scorebook} {L : C.Card}
    (D : Audition U L p) (b : Phrasing p) {V : Verse a ι}

/-- **Standard comparison on field covers**. -/
def fieldForms (V : Verse a ι) :
    FieldSections U L V ≃ₗ[ℂ] FieldTones p (verseRep V) :=
  (D.forms _).trans (b.descent V).toLinearEquiv
theorem fieldConverges (x) (y : FieldSections U L V) :
    Lines.Converges x y ↔ Tendsto (fun n => (D.fieldForms b V (x n)).val) atTop
      (𝓝 (D.fieldForms b V y).val) := by
  rw [D.converges]
  exact tendsto_subtype_rng.symm.trans (((b.descent V).toHomeomorph.isEmbedding.tendsto_nhds_iff).trans
    tendsto_subtype_rng)

theorem fieldVia {W : Verse a ν} {m} (h : V.Intertwines W m) (x) :
    (D.fieldForms b W (via h.flat x)).val = mix (m (baseLeaf A)) (D.fieldForms b V x).val := by
  change leafCol (baseLeaf A) (D.forms (verseFlat W) (via h.flat x)).val = _
  rw [D.via_rule]
  exact leaf_route ..

end Audition
end Canvas
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
