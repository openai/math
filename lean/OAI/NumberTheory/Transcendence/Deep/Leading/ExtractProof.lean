module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Density
public import OAI.NumberTheory.Transcendence.Deep.Leading.Extract
import OAI.NumberTheory.Transcendence.MixedTate.Cell.QisoLE

/-!
# Deriving extraction

Low-degree Hodge-filtered cohomology on an SNC pair is already
computed on global log forms, via filtered unit comparison and
the low-degree comparison for Godement. Injectivity into unfiltered
cohomology thus forces all global log forms closed.

This also lets us descend global log forms across compactification
refinements; hence all global log forms are common forms.

Then the low-degree comparison global-forms to derived passes
to cells, proving extraction.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Function OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Geo

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  DiffSpace.derivedF DiffSpace.sectionsF DiffSpace.incF DiffSpace.leF
  DiffSpace.intoF DiffSpace.incΓF DiffSpace.leΓF
  LogFam.space LogFam.Map.space LogFam.spaceScalar
attribute [local implicit_reducible] SFT.baseChangeFunctor SnPair.baseChangeFunctor SnPair.openF SnPair.barF
attribute [local instance] Cx.ScalarF.comp'

attribute [local irreducible]
  Deligne.extend commonToF commonLift
  SFT.dlog SFT.formsD Cell.fromForms dRforms

variable {K L : Type} [Field K] [Field L]

namespace OAI.NumberTheory.Transcendence.Geo

/-- Main filtered inputs at one field. -/
structure BottomFacts (K : Type) [Field K] : Prop where
  unit (p : ℤ) : (dRFunit K p).Qiso
  injective (A : Cell (SchFT K)) (i p) : Injective (A.incD i p)
  injectiveLog (S : SNC K) (i p) : Injective (((Loginc K p).app (op S)).H i)

namespace BottomFacts

variable {i : ℤ}

private lemma cl_inj {C : Cx} (h : C.IsGE i) {x y : C.E i}
    (hx : C.Cycle x) (hy : C.Cycle y) (e : C.cl x = C.cl y) : x = y := by
  obtain ⟨z, hz⟩ := ((Cx.cl_eq_cl hx hy).mp e).exists_d_eq (sub_add_cancel i 1)
  rw [(h _ (by omega)).allEq z 0, map_zero] at hz
  exact sub_eq_zero.mp hz.symm

variable (h : BottomFacts K)
include h

lemma inc_inj (S : SNC K) :
    Injective (((LogΓFinc K i).app (op S)).H i) := by
  intro x y e
  apply (LogΓFinto_low i (op S) i le_rfl).injective
  apply h.injectiveLog S i i
  have sq := congrArg (fun a => a.app (op S)) (LogΓF_incl (K := K) i)
  simp only [Cx.NatX.comp_app] at sq
  rw [Cx.square_H_apply sq, Cx.square_H_apply sq, e]

lemma exact_zero (S : SNC K) {x : ((LogΓ K).obj (op S)).E i}
    (hx : ((LogΓ K).obj (op S)).Cycle x) (e : ((LogΓ K).obj (op S)).cl x = 0) : x = 0 := by
  obtain ⟨z, rfl⟩ := LogΓFinc_surj i (op S) le_rfl x
  suffices z = 0 by rw [this, map_zero]
  have hz : ((LogΓF K i).obj (op S)).Cycle z := by
    apply LogΓFinc_inj i (op S)
    rw [map_zero, ← Cx.Hom.comm]; exact hx
  apply cl_inj (LogΓF_isGE i (op S)) hz Cx.cycle_zero
  apply h.inc_inj S
  rwa [Cx.cl_zero, map_zero, Cx.Hom.H_cl _ hz]

lemma cycle (S : SNC K) (x : ((LogΓ K).obj (op S)).E i) :
    ((LogΓ K).obj (op S)).Cycle x :=
  h.exact_zero S (Cx.cycle_d rfl _) (Cx.cl_d ..)

lemma cycleF (S : SNC K) {p} (x : ((LogΓF K p).obj (op S)).E i) :
    ((LogΓF K p).obj (op S)).Cycle x := by
  apply LogΓFinc_inj p (op S)
  rw [map_zero, ← Cx.Hom.comm]
  exact h.cycle S _

lemma desc_low {S T : SNC K} (f : S ⟶ T) [IsIso f.U] (i : ℤ) :
    ((LogΓF K i).map f.op).QisoLE i := by
  have q : ((LogF K i).map f.op).Qiso := by
    apply (h.unit i (op S)).cancel_left
    rw [← (dRFunit K i).naturality f.op]
    exact (Cx.iso_qiso (asIso ((dRF K i).map f.U.op))).comp (h.unit i (op T))
  apply (LogΓFinto_low i (op S)).cancel_left
  rw [← (LogΓFinto K i).naturality f.op]
  exact (q.qisoLE i).comp (LogΓFinto_low i (op T))

lemma desc_F {S T : SNC K} (f : S ⟶ T) [IsIso f.U] (i : ℤ) :
    Function.Surjective (((LogΓF K i).map f.op).f i) := by
  intro x
  obtain ⟨a, ha⟩ := (h.desc_low f i i le_rfl).surjective (((LogΓF K i).obj (op S)).cl x)
  obtain ⟨y, hy, rfl⟩ := Cx.cl_surj a
  rw [Cx.Hom.H_cl _ hy] at ha
  exact ⟨y, cl_inj (LogΓF_isGE i _) (hy.map _) (h.cycleF S x) ha⟩

lemma desc {S T : SNC K} (f : S ⟶ T) [IsIso f.U] (i : ℤ) :
    Function.Surjective (((LogΓ K).map f.op).f i) := by
  intro x
  obtain ⟨z, rfl⟩ := LogΓFinc_surj i (op S) le_rfl x
  obtain ⟨y, rfl⟩ := h.desc_F f i z
  exact ⟨_, (LogΓFinc K i).naturality_apply f.op y⟩

variable [CharZero K] [Resolution] [SnPair.ProjectiveInputs]

lemma extendsLog_restrict (T : SNC K) (x : ((LogΓ K).obj (op T)).E i) :
    T.U.ExtendsLog (T.restrictΓ.f i x) := by
  intro S f
  obtain ⟨W, a, b, _, e, -⟩ := SnPair.refine_pair f
  obtain ⟨y, hy⟩ := h.desc a i (((LogΓ K).map b.op).f i x)
  refine ⟨y, (Cx.iso_bijective (asIso ((NΓ K).map a.U.op)) i).injective ?_⟩
  change ((NΓ K).map a.U.op).f i _ = ((NΓ K).map a.U.op).f i _
  rw [← SnPair.restrictΓ_map, hy, SnPair.restrictΓ_map, e]
  simp

lemma extendsLog_bar (S : SNC K) (y : S.bar.AlgForms.E i) :
    S.U.ExtendsLog (((NΓ K).map S.j.op).f i y) := by
  rw [show ((NΓ K).map S.j.op).f i y =
      S.restrictΓ.f i (((logsBar DiffSpace.sections K).app (op S)).f i y) from
    congrArg (fun g => g.f i y) (logsOpen_bar DiffSpace.sections S).symm]
  exact h.extendsLog_restrict S _

lemma projective (X : SchFT K) [IsProjective X.π] (x : X.AlgForms.E i) :
    X.ExtendsLog x := by
  intro S f
  apply SFT.ExtendsLog.extend
  -- Resolve the graph, as in SnPair.refine_pair but allowing arbitrary projective target.
  let P := S.bar.prod X
  have : IsProjective P.π := SnPair.ProjectiveInputs.prod ..
  have := IsProjective.isQuasiProjective P.π
  let g := SFT.pair S.j f
  have : IsImmersion (g.hom ≫ (SFT.fst _ _).hom) := by
    rw [SFT.pair_fst_hom]; infer_instance
  have : IsImmersion g.hom := IsImmersion.of_comp _ (SFT.fst _ _).hom
  obtain ⟨M, p, r⟩ := Resolution.resolve g.hom P.π (by rw [g.over]; infer_instance)
  have := r.projective_comp inferInstance
  let W := M.snPair (U := S.U) g.over
  let a : W.bar ⟶ P := ⟨p, r.over⟩
  have e : W.j ≫ a = g := SFT.Hom.ext r.comm
  have e' : W.j ≫ a ≫ SFT.snd _ _ = f := by
    rw [← Category.assoc, e]; exact SFT.pair_snd ..
  change W.U.ExtendsLog (((NΓ K).map (show W.U ⟶ X from f).op).f i x)
  rw [← e', op_comp, Functor.map_comp]
  exact h.extendsLog_bar W _

variable [LogGammaInj]

lemma low (X : SchFT K) [Smooth X.π] [IsQuasiProjective X.π] (i : ℤ) :
    ((commonToF K i).app (op X)).QisoLE i := by
  obtain ⟨S, rfl, -⟩ := SnPair.compactify X
  rw [commonToF_res]
  have qlift := Cx.Hom.qiso_of_bijective _
    (fun j => commonLift_bij i S j (h.extendsLog_restrict S))
  exact ((h.unit i (op S)).qisoLE i).comp ((LogΓFinto_low i (op S)).comp (qlift.qisoLE i))

variable {A : Cell (SchFT K)} (ha : A.EffectiveSQP)
include ha

lemma bijective :
    Bijective ((A.cohNat (commonToF K i)).H i) :=
  A.qisoLE_cohNat ha.nn (fun a => by
    have := ha.smooth a
    have := ha.qp a
    exact h.low _ i) i le_rfl

lemma unique (x : A.FD i i) : ∃! y, A.LogRep x.val y := by
  obtain ⟨z, ez⟩ := x.prop
  obtain ⟨u, rfl⟩ := (h.bijective ha).surjective z
  obtain ⟨v, hv, rfl⟩ := Cx.cl_surj u
  refine ⟨(A.cohNat (commonIncl K i)).f i v, ⟨A.asLog_incl i v, hv.map _, ?_⟩, ?_⟩
  · rwa [← Cx.Hom.H_cl _ hv, A.fromForms_commonIncl]
  · rintro y ⟨log, hy, ey⟩
    obtain ⟨w, hw, rfl⟩ := log.cycle_lift hy
    rw [← Cx.Hom.H_cl _ hw, A.fromForms_commonIncl] at ey
    apply congrArg
    have e := (h.bijective ha).injective (h.injective A i i (ey.trans ez.symm))
    exact cl_inj (A.coh_isGE fun a j hj =>
      common_isGE i _ j (hj.trans_le (sub_le_self _ (ha.nn a)))) hw hv e

end BottomFacts

theorem extraction_of_facts [Resolution] [SnPair.ProjectiveInputs] [LogGammaInj]
    (facts : ∀ {K : Type} [Field K], (K →+* ℂ) → BottomFacts K) : Extraction where
  unique s _ h := letI := s.charZero; (facts s).unique h
  snc s S := letI := s.charZero; (facts s).extendsLog_restrict S
  proj s X _ := letI := s.charZero; (facts s).projective X
  compact s X _ _ := by
    let := s.charZero
    obtain ⟨S, rfl, -⟩ := SnPair.compactify X
    exact ⟨S, rfl⟩

end OAI.NumberTheory.Transcendence.Geo
