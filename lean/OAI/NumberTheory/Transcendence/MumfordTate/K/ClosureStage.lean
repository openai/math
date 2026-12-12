module

public import OAI.NumberTheory.Transcendence.MumfordTate.K.ClosureDefs
import OAI.NumberTheory.Transcendence.MumfordTate.K.ClosureHodge
import OAI.NumberTheory.Transcendence.Groups.Root.Hodge
import OAI.NumberTheory.Transcendence.Groups.Root.Frame
import OAI.NumberTheory.Transcendence.Groups.RSys.TranslationFibers
import OAI.NumberTheory.Transcendence.Groups.RSys.Goursat
import OAI.NumberTheory.Transcendence.Groups.Torus.Conjugate
public import OAI.NumberTheory.Transcendence.Groups.RSys.ChevalleyDefs
import OAI.NumberTheory.Transcendence.MumfordTate.Example.Principal

/-!
# Algebraic closure by finite stages of covers

For each object X, its covers (meaning in the category) have period
fields finite abelian over K_X with group a quotient of π₁/D. Moreover
they exhaust E_X, via the identity component construction. Applying
exhaustion again with a cover of maximal degree yields K_Y = E_X for
that cover Y. We also prove the ring assertions and record the origin
interpretation of that cover.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.K.Closure

open Matrix Function Groups Groups.RSys

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (p : Pred qbar HT) (X : HSys n) (Y : HSys m)

/-- Package of hypotheses for convenience. -/
structure Setup : Prop extends p.HInterpretation where
  grading : p.GradeResults id
  crossing : p.HasIntersection

/-- Cover in a category of systems. -/
structure Cover : Prop where
  mem : p Y
  gen : X.GeneratedBy Y
  finite : Finite gen.proj.ker

variable {p X Y}

lemma A_eq (X : HSys n) : A X = X.Principal.periodRing :=
  X.periodRing_principal.symm

lemma K_eq (X : HSys n) : comparisonField X = X.Principal.periodField :=
  X.periodField_principal.symm

lemma mem_E {z : ℂ} :
    z ∈ E p X ↔ z ∈ p.periodField ∧ IsAlgebraic (comparisonField X) z := by
  rw [← mem_algebraicClosure_iff]
  rfl

lemma B_eq (p : Pred qbar HT) (X : HSys n) :
    B p X = p.periodRing ⊓ (E p X).toSubalgebra := by
  ext z
  exact ⟨fun ⟨hx,h⟩ => ⟨hx, p.periodRing_le_periodField hx, h⟩, fun ⟨hx,_,h⟩ => ⟨hx,h⟩⟩

lemma E_mono (p : Pred qbar HT) (h : comparisonField X ≤ comparisonField Y) : E p X ≤ E p Y := by
  intro z hz
  rw [mem_E] at hz ⊢
  exact ⟨hz.1, hz.2.tower_top (IntermediateField.extendScalars h)⟩

lemma B_mono (p : Pred qbar HT) (h : comparisonField X ≤ comparisonField Y) : B p X ≤ B p Y := by
  rw [B_eq,B_eq]
  exact inf_le_inf_left _ (show (E p X).toSubalgebra ≤ (E p Y).toSubalgebra from E_mono p h)

lemma A_le_K (X : HSys n) : A X ≤ (comparisonField X).toSubalgebra :=
  X.palg_le_pfld

lemma K_le_E (hx : p X) : comparisonField X ≤ E p X :=
  le_inf (Pred.matrixField_le_periodField hx)
    (fun z hz => (algebraicClosure (comparisonField X) ℂ).algebraMap_mem ⟨z,hz⟩)

lemma A_le_B (hx : p X) : A X ≤ B p X := by
  rw [B_eq]
  exact le_inf (Pred.matrixAlg_le_periodRing hx) ((A_le_K X).trans (K_le_E hx))

lemma RealizesCover.cover (h : RealizesCover p X Y) : Cover p X Y :=
  ⟨h.object,h.generated,h.isogeny.finite⟩

namespace Setup

variable (hp : Setup p)
include hp

lemma contract (hx : p X) : p.periodRing ⊓ (comparisonField X).toSubalgebra = A X := by
  rw [K_eq,A_eq]
  exact hp.crossing.contract X.tensorClosed_principal (hp.toTensorClosed.principal_le hx)

lemma generates (hx : p X) : Root.Generates X.group (mu X) := by
  rw [(hp.comparison hx).group_eq]
  exact (hp.comparison hx).mhs.generates

lemma connected (hx : p X) : ZConnected (SetLike.coe X.group) :=
  (hp.generates hx).connected

lemma frame [Root.RootBasics] (hx : p X) : Nonempty (Root.Frame X.group) :=
  Root.RootBasics.frame X.zClosed_group (hp.connected hx)

lemma hodge [Root.PiTheory] (hc : CocharacterClass) (hx : p X) : HodgeClass X where
  generates := hp.generates hx
  frame := hp.frame hx
  splits := by
    obtain ⟨_,h,hs,-⟩ := hc X id (hp.comparison hx).mhs
    exact ⟨_,funext h,hs⟩
  independent := by
    rw [(hp.comparison hx).group_eq]
    exact (hp.comparison hx).mhs.independent_class hc

end Setup

namespace Cover

variable (h : Cover p X Y) (hp : Setup p)
include h hp

lemma mem_base : p X :=
  hp.toTensorClosed.generatedBy h.mem h.gen

lemma isogeny : Root.Isogeny h.gen.proj :=
  ⟨Y.zClosed_group, hp.connected h.mem, h.gen.regular_proj, h.gen.surjective_proj, h.finite⟩

lemma central : h.gen.proj.ker ≤ Subgroup.center Y.group :=
  finite_normal_center (hp.connected h.mem).univ_subgroup _ h.finite

lemma lifts : Root.Lifts h.gen.proj (mu X) :=
  have hg := (hp.generates h.mem).cochar
  ⟨hg.restrict, hg.regular_restrict,
    fun t => congrArg Subtype.val (h.gen.proj_T (t,1))⟩

lemma quotient [Root.RootBasics] (F : Root.Frame X.group) :
    ∃ f : Multiplicative (F.Bound (mu X)) →* h.gen.proj.ker, Surjective f :=
  (Root.RootBasics.basic F).kernel (hp.generates (h.mem_base hp))
    h.gen.proj (h.isogeny hp) Y.definedOver_group h.gen.rationalOn_proj (h.lifts hp)

lemma bounded [Root.RootBasics] : BoundedExtension X (comparisonField Y) := by
  let L := IntermediateField.extendScalars (show comparisonField X ≤ comparisonField Y from h.gen.matrixField_le)
  obtain ⟨hf,hg,he,⟨e⟩⟩ :
      FiniteDimensional (comparisonField X) L ∧ IsGalois (comparisonField X) L ∧
      Module.finrank (comparisonField X) L = Nat.card h.gen.proj.ker ∧
      Nonempty (h.gen.proj.ker ≃* Gal(L/comparisonField X)) := by
    obtain ⟨hf,hg,he,e,-⟩ := h.gen.finiteGalois (hp.comparison h.mem).generic h.finite
    exact ⟨hf,hg,he,⟨e⟩⟩
  have : IsMulCommutative Gal(L/comparisonField X) :=
    ⟨⟨e.surjective.forall.mpr fun x => e.surjective.forall.mpr fun y => by
      rw [← map_mul, ← map_mul]
      exact congrArg e (Subtype.ext (Subgroup.mem_center_iff.mp (h.central hp y.prop) x.val))⟩⟩
  refine ⟨h.gen.matrixField_le,hf,.mk,fun F => ?_,fun F => ?_⟩ <;>
    obtain ⟨f,hf⟩ := h.quotient hp F
  · exact ⟨e.toMonoidHom.comp f, e.surjective.comp hf⟩
  · rw [IntermediateField.relfinrank_eq_finrank_of_le h.gen.matrixField_le, he]
    exact ⟨(Root.RootBasics.basic F).finite (hp.generates (h.mem_base hp)),
      Subgroup.card_dvd_of_surjective (G := Multiplicative (F.Bound (mu X)))
        (G' := h.gen.proj.ker) f hf⟩

lemma le_E [Root.RootBasics] : comparisonField Y ≤ E p X := by
  let L := IntermediateField.extendScalars (show comparisonField X ≤ comparisonField Y from h.gen.matrixField_le)
  have : FiniteDimensional (comparisonField X) L := (h.bounded hp).finite
  exact fun z hz => mem_E.mpr
    ⟨Pred.matrixField_le_periodField h.mem hz, IntermediateField.isAlgebraic_iff.mp
      (Algebra.IsAlgebraic.isAlgebraic (R := comparisonField X) (⟨z,hz⟩ : L))⟩

lemma realizes (hfield : E p X = comparisonField Y) : RealizesCover p X Y where
  object := h.mem
  generated := h.gen
  defined := Y.definedOver_group
  isogeny := h.isogeny hp
  rational := h.gen.rationalOn_proj
  central := h.central hp
  finite_etale := ⟨_, h.gen.projR_val, h.gen.finite_etale_projR ℚ h.finite⟩
  origins := by
    obtain ⟨q,hq,ho⟩ := Y.exists_isRationalPoint_torsor
    let o : Y.torsor := ⟨q,hq⟩
    refine ⟨o,Y.mark o, ⟨ho,Y.mark_val _,
      (hp.comparison h.mem).generic.injective_rpoint_mark ho, Y.range_rpoint_mark ho⟩, ?_⟩
    have hr := h.gen.rationalOn_projTorsor.isRationalPoint (x := o) ho
    rw [h.gen.proj_mark]
    exact ⟨hr,X.mark_val _, (hp.comparison (h.mem_base hp)).generic.injective_rpoint_mark hr,
      X.range_rpoint_mark hr⟩
  ring := by rw [B_eq,hfield,hp.contract h.mem]
  field := hfield

end Cover

private lemma integral_aux {R S : Type} [Field R] [Field S] [Algebra R S]
    (A B : Subalgebra R S) (L : IntermediateField R S)
    (hab : A ≤ B) (hbl : B ≤ L.toSubalgebra)
    (hf : letI := (Subalgebra.inclusion hab).toAlgebra; Module.Finite A B)
    (hl : letI : Algebra B L := (Subalgebra.inclusion hbl).toAlgebra; IsFractionRing B L)
    (hi : IsIntegrallyClosed B)
    (z : S) : z ∈ B ↔ z ∈ L ∧ IsIntegral A z := by
  let := (Subalgebra.inclusion hab).toAlgebra
  let : Algebra B L := (Subalgebra.inclusion hbl).toAlgebra
  have : Module.Finite A B := hf
  have : IsFractionRing B L := hl
  have : IsScalarTower A B S := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B L S := .of_algebraMap_eq fun _ => rfl
  have he (b : B) : b.val = (algebraMap B L b).val :=
    IsScalarTower.algebraMap_apply B L S b
  constructor
  · intro hz
    have hz' := he ⟨z,hz⟩
    change z = _ at hz'
    exact ⟨hz' ▸ (algebraMap B L ⟨z,hz⟩).prop,
      (Algebra.IsIntegral.isIntegral (R := A) (⟨z,hz⟩ : B)).map (IsScalarTower.toAlgHom A B S)⟩
  · rintro ⟨hz,hi⟩
    have hzint : IsIntegral B (⟨z, hz⟩ : L) :=
      isIntegral_algebraMap_iff.mp hi.tower_top
    obtain ⟨b,hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hzint
    have h : b.val = z := (he b).trans (congrArg Subtype.val hb)
    exact h ▸ b.prop

lemma Cover.integral (h : Cover p X Y) (hp : Setup p)
    (z : ℂ) : z ∈ A Y ↔ z ∈ comparisonField Y ∧ IsIntegral (A X) z :=
  integral_aux X.palg Y.palg Y.pfld h.gen.matrixAlg_le Y.palg_le_pfld
    (h.gen.finite_etale (hp.comparison h.mem).generic h.finite).1
    Y.isFractionRing (hp.comparison h.mem).generic.isIntegrallyClosed z

namespace Setup

variable (hp : Setup p)

/-! ## Stages -/

variable {d : Type} [DecidableEq d] [Fintype d] {Z : HSys d}
variable [Chevalley]
include hp

/-- One stage: recover all elements in a given K_Z that are algebraic
over K_X. -/
lemma stage (g : X.GeneratedBy Z) (hz : p Z) :
    ∃ (a : FI) (Y : HSys a), Cover p X Y ∧ comparisonField Z ⊓ E p X ≤ comparisonField Y := by
  -- Realize the quotient by N°.
  have : Affine Z.group := Z.zClosed_group.affine
  have : (zIdentityComponent g.proj.ker).Normal :=
    Subgroup.normalizer_eq_top_iff.mp (top_unique
      ((Subgroup.normalizer_eq_top_iff.mpr inferInstance).ge.trans
        (normalizer_le_normalizer_zIdentityComponent g.proj.ker)))
  obtain ⟨a,Y,gy,he⟩ := Z.exists_quotient (zIdentityComponent g.proj.ker)
    g.regular_proj.zClosed_ker.zIdentityComponent (by
      rw [(show Regular Z.group.subtype from
        regular_subtype_val).map_zIdentityComponent g.regular_proj.zClosed_ker]
      exact g.definedOver_ker_proj.zIdentityComponent)
  have gx := (g.generatedBy_iff_ker gy).mpr (he.le.trans (zIdentityComponent_le _))
  refine ⟨a,Y,⟨hp.toTensorClosed.generatedBy hz gy,gx,?_⟩,?_⟩
  · -- kernel order = index of N° in N
    have h := zIdentityComponent_relIndex_ne_zero g.proj.ker
    rw [← he, Subgroup.relIndex_ker, gx.ker_proj_trans gy,
      Subgroup.map_comap_eq_self_of_surjective gy.surjective_proj] at h
    exact (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero h)).2
  · rintro z ⟨hz',ha⟩
    exact gy.mem_pfld_of_isAlgebraic (hp.comparison hz).generic
      (he.symm ▸ zConnected_zIdentityComponent _)
      hz' (mem_E.mp (E_mono p gx.matrixField_le ha)).2

end Setup

lemma BoundedExtension.pos {L : IntermediateField qbar ℂ}
    (h : BoundedExtension X L) :
    0 < (comparisonField X).relfinrank L := by
  have := h.finite
  rw [IntermediateField.relfinrank_eq_finrank_of_le h.le_base]
  exact Module.finrank_pos

lemma relfinrank_le_of_le {R S : Type} [Field R] [Field S] [Algebra R S]
    {L M N : IntermediateField R S} (h : L ≤ M) (h' : M ≤ N)
    (hp : 0 < L.relfinrank N) :
    L.relfinrank M ∣ L.relfinrank N ∧
    (L.relfinrank N ≤ L.relfinrank M → N ≤ M) := by
  have e := IntermediateField.relfinrank_mul_relfinrank h h'
  have hd := dvd_of_mul_right_eq _ e
  refine ⟨hd, fun hle => IntermediateField.relfinrank_eq_one_iff.mp ?_⟩
  rw [le_antisymm (Nat.le_of_dvd hp hd) hle] at e
  exact mul_left_cancel₀ hp.ne' (e.trans (mul_one _).symm)

namespace Setup

variable [Chevalley] [Root.RootBasics] (hp : Setup p)
include hp

theorem exists_cover (hx : p X) :
    ∃ (m : FI) (Y : HSys m), RealizesCover p X Y := by
  -- Pick among covers one of largest field degree.
  let D : Set ℕ := {d | ∃ (m : FI) (Y : HSys m), Cover p X Y ∧ d = (comparisonField X).relfinrank (comparisonField Y)}
  have hne : D.Nonempty := by
    obtain ⟨_,_,h,-⟩ := hp.stage (.refl X) hx
    exact ⟨_, _, _, h, rfl⟩
  obtain ⟨F⟩ := hp.frame hx
  have hbd : BddAbove D := by
    use Nat.card (F.Bound (mu X))
    rintro _ ⟨_,_,h,rfl⟩
    obtain ⟨hf,hd⟩ := (h.bounded hp).degree F
    exact Nat.le_of_dvd Nat.card_pos hd
  obtain ⟨m,Y,hY,e⟩ := Nat.sSup_mem hne hbd
  refine ⟨m,Y,hY.realizes hp (le_antisymm ?_ (hY.le_E hp))⟩
  -- Every algebraic-from-period element lies there.
  intro z hz
  obtain ⟨a,W,hw,hwz⟩ := hp.toTensorClosed.capture_periodField
    (fun _ : Unit => z) (fun _ => (mem_E.mp hz).1)
  have g := Y.generatedBy_sum_left W
  obtain ⟨b,Z,hZ,hstage⟩ := hp.stage (hY.gen.trans g) (hp.toTensorClosed.sum hY.mem hw)
  have hle : comparisonField Y ≤ comparisonField Z := (le_inf g.matrixField_le (hY.le_E hp)).trans hstage
  have hge := (relfinrank_le_of_le hY.gen.matrixField_le hle (hZ.bounded hp).pos).2
    ((le_csSup hbd ⟨b,Z,hZ,rfl⟩).trans e.le)
  exact hge (hstage ⟨(Y.generatedBy_sum_right W).matrixField_le (hwz ()), hz⟩)

end Setup

end OAI.NumberTheory.Transcendence.MumfordTate.K.Closure
