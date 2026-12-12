module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PathAction
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PathContinuity

/-!
# Refining to restrict loops
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Desk

open AlgebraicGeometry Set Filter
open scoped _root_.Topology

variable [Calendar] {K : IntermediateField ℚ ℂ} [IsAlgClosed K] (D : Desk K)

variable {A : Type} [CommRing A] [Algebra D.A A]
  [Algebra.Etale D.A A] [Module.Finite D.A A]

omit [Calendar] in
private lemma in_K (s : Sol D.a.toRingHom A) (a : A) : s a ∈ K := by
  let i : EtEmbedding (OverPoint.ofRing D.val) (OverPoint.ofRing D.a.toRingHom) :=
    EtEmbedding.ofRing (algebraMap K ℂ) (by
      rw [OverPoint.rv_ofRing, OverPoint.rv_ofRing]
      exact RingHom.ext D.eq)
  obtain ⟨t, h⟩ := (i.path.trSol (A := A)).surjective
    (s.ofEq (OverPoint.rv_ofRing _).symm)
  have e : s a = ↑(t a : K) :=
    (DFunLike.congr_fun h a).symm.trans (i.path_trSol t a)
  exact e.symm ▸ (t a : K).property

private lemma factor (s : Sol D.a.toRingHom A) :
    ∀ᶠ D' : Desk K in atTop, ∃ f : A →+* D'.A, ∀ a, D'.a (f a) = s a := by
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (M := A) (R := D.A)
  filter_upwards [eventually_ge_atTop D, eventually_all.mpr
    (fun j => eventually_value ⟨s (v j), in_K D s _⟩)] with D' h hm
  have ha (a : A) : s a ∈ D'.a.toRingHom.range := by
    have ha : a ∈ Submodule.span D.A (Set.range v) := hv ▸ trivial
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨j,rfl⟩ := ha
      obtain ⟨w,hw⟩ := hm j
      exact ⟨w,(D'.eq w).symm.trans (congrArg Subtype.val hw)⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r _ _ ha =>
      rw [Algebra.smul_def, map_mul, s.commutes]
      exact mul_mem ⟨(arrow h).ψ r, DFunLike.congr_fun (pointed h).anchored r⟩ ha
  let e := RingEquiv.ofBijective D'.a.toRingHom.rangeRestrict
    ⟨fun _ _ h => D'.generic (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
  exact ⟨e.symm.toRingHom.comp (s.toRingHom.codRestrict _ ha), fun a =>
    congrArg Subtype.val (e.apply_symm_apply ⟨_, ha a⟩)⟩

private lemma fixes (s : Sol D.a.toRingHom A) :
    ∀ᶠ D' : Desk K in atTop, ∀ (h : D ≤ D') (p : D'.Route D'.a D'.a),
      ((arrow h).send (pointed h).anchored (pointed h).anchored p).sol s = s := by
  filter_upwards [factor D s] with D' hf h p
  obtain ⟨f,hf⟩ := hf
  let b : Sol D'.a.toRingHom D'.A := ⟨D'.a.toRingHom, fun _ => rfl⟩
  have fb : f.comp (algebraMap D.A A) = (algebraMap D'.A D'.A).comp (arrow h).ψ := by
    ext r
    apply D'.generic
    exact (hf _).trans ((s.commutes r).trans (DFunLike.congr_fun (pointed h).anchored r).symm)
  have e := (arrow h).sol_send (pointed h).anchored (pointed h).anchored f fb p s b
    (RingHom.ext fun a => (hf a).symm)
  ext a
  calc
    _ = p.sol b (f a) := DFunLike.congr_fun e a
    _ = D'.a (f a) := (p.sol b).commutes (f a)
    _ = s a := hf a

private theorem avoid (F : Set (D.Route D.a D.a)) (hF : IsCompact F)
    (h : (.refl _ : D.Route D.a D.a) ∉ F) :
    ∀ᶠ D' : Desk K in atTop, ∀ (h : D ≤ D') (p : D'.Route D'.a D'.a),
      (arrow h).send (pointed h).anchored (pointed h).anchored p ∉ F := by
  refine hF.induction_on (by simp) ?_ ?_ ?_
  · exact fun _ _ h ha => ha.mono fun _ hh i p hx => hh i p (h hx)
  · intro _ _ ha hb
    filter_upwards [ha,hb] with _ ha hb i p
    exact (not_or.mpr ⟨ha i p,hb i p⟩)
  intro q hq
  have ne : q ≠ .refl _ := fun e => h (e ▸ hq)
  have ne' := mt (EtalePathAction.line_ext q (.refl _)) ne
  rw [not_forall] at ne'
  obtain ⟨B,hB⟩ := ne'
  rw [EtalePathAction.sol_refl, DFunLike.ext_iff, not_forall] at hB
  obtain ⟨s,ns⟩ := hB
  refine ⟨{p | p.sol (A := B) = q.sol}, mem_nhdsWithin_of_mem_nhds ?_, ?_⟩
  · exact (IsLocallyConstant.iff_eventually_eq _).mp Hall.Route.locallyConstant_sol q
  · filter_upwards [fixes D s] with _ hf i p hp
    exact ns ((DFunLike.congr_fun hp s).symm.trans (hf i p))

/-- Eventually transitions send *all* loops (at the anchor) into any
prescribed identity neighborhood. Flexible equalities for anchors as
in `send` (so in particular can use `loc zero`). -/
public theorem eventually_loops {x : D.Pt} (ex : x = D.a)
    {U : Set (D.Route x x)} (hU : U ∈ 𝓝 (.refl _)) :
    ∀ᶠ D' : Desk K in atTop, ∀ (i : D ≤ D') (y : D'.Pt) (_ : y = D'.a)
      (e : (arrow i).pt y = x) (p : D'.Route y y),
      (arrow i).send e e p ∈ U := by
  subst x
  obtain ⟨V,hVU,hV,h1⟩ := mem_nhds_iff.mp hU
  filter_upwards [avoid D Vᶜ hV.isClosed_compl.isCompact (not_not.mpr h1)]
    with D' ha i y ey e p
  subst y
  exact hVU (not_not.mp (ha i p))

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Desk
