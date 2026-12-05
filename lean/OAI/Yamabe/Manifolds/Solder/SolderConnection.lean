module

public import OAI.Yamabe.Manifolds.Solder.FrameConnection
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Riemannian.LeviCivita
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.Bundle.ConnectionTransport

namespace OAI

/-!
# Soldered Levi-Civita connection

The tangent LC connection can be transported to the vector bundle via
solder. It then lifts to the structure group: because transport is
metric-compatible, pointwise the connection in the centered bundle frame
is skew, and the full action gives the lift. This connection is canonical,
characterized by making solder parallel.
-/

public section

noncomputable section
namespace Yamabe.Manifolds

open Filter Set Topology
open scoped Yamabe.NormedInstances

set_option autoImplicit false
-- We keep uniform base hypotheses in API lemmas.
set_option maxSynthPendingDepth 8

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type*} [TopologicalSpace Y] [Space Y]
  {F : Type*} [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : X} {s : Set X}
  {t : Set Y} {f : X → Y}
  {G : Type*} [Group G] [TopologicalSpace G] [Space G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [LieGroup G] [FiniteDimensional ℝ V]

private lemma Bundle.parallel_comp [RegularModel X 1]
    {D H K : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    {P : VectorBundle X D} {Q : VectorBundle X H} {R : VectorBundle X K}
    {A : VectorConnection X D} {B : VectorConnection X H} {C : VectorConnection X K}
    {a : X → D →L[ℝ] H} {b : X → H →L[ℝ] K}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.frame x x = 1) (hQ : Q.frame x x = 1) (hR : R.frame x x = 1)
    (hb : (Q.hom R).SmoothSectionWithin 1 b s x) (ha : (P.hom Q).SmoothSectionWithin 1 a s x)
    (db : (Q.hom R).covariantDerivativeWithin (B.hom C) b s x = 0)
    (da : (P.hom Q).covariantDerivativeWithin (A.hom B) a s x = 0) :
    (P.hom R).covariantDerivativeWithin (A.hom C) (fun y => b y ∘L a y) s x = 0 := by
  ext z
  rw [Bundle.covariantDerivativeWithin_comp hx hs hP hQ hR hb ha A B C, db, da]
  simp

section Orthogonal

private lemma Bundle.skew_of_metric [RegularModel X ⊤] (P : Bundle X G)
    (ρ : G →G (V ≃L[ℝ] V))
    (hρ : ∀ a u v, Gram.std V (ρ a u) (ρ a v) = Gram.std V u v)
    (A : VectorConnection X V)
    (ha : (P.push ρ).gram.covariantDerivativeWithin A.gram (fun _ => Gram.std V) s x = 0) (z : E) (u v : V) :
    Gram.std V (A x z u) v + Gram.std V u (A x z v) = 0 := by
  have h0 := P.covariantDerivativeWithin_gram_equiv 0 ρ s _ hρ
  rw [Connection.push_zero, VectorConnection.gram_zero] at h0
  have h := (P.push ρ).covariantDerivativeWithin_gram A (fun _ => Gram.std V) s x z u v
  rw [ha, h0] at h
  exact (sub_eq_zero.mp h.symm).symm

/-- Infinitesimal action in an orthogonal representation. -/
lemma SmoothGroupHom.dLie_skew (ρ : G →G (V ≃L[ℝ] V))
    (hρ : ∀ a u v, Gram.std V (ρ a u) (ρ a v) = Gram.std V u v)
    (b : Lie G) (u v : V) :
    Gram.std V ((ρ.dLie b : V →L[ℝ] V) u) v +
      Gram.std V u ((ρ.dLie b : V →L[ℝ] V) v) = 0 := by
  -- Specialize the associated-bundle statement to the identity-valued
  -- one-form on the Lie algebra as base.
  let A : Connection (Lie G) G := fun _ => ContinuousLinearMap.id ℝ _
  let P : Bundle (Lie G) G := 1
  have ha := congrFun (P.covariantDerivativeWithin_gram_equiv A ρ univ _ hρ) 0
  have h := Bundle.skew_of_metric P ρ hρ (Connection.push ρ A) ha b u v
  exact h

lemma Bundle.covariantDerivativeWithin_std [RegularModel X ⊤] (P : Bundle X G) (A : Connection X G)
    (ρ : G →G (V ≃L[ℝ] V))
    (hρ : ∀ a u v, Gram.std V (ρ a u) (ρ a v) = Gram.std V u v)
    (_hx : x ∈ s) (_hs : UniqueDiffOnLeaves s) :
    (P.push ρ).gram.covariantDerivativeWithin (VectorConnection.gram (Connection.push ρ A)) (fun _ => Gram.std V) s x = 0 :=
  congrFun (P.covariantDerivativeWithin_gram_equiv A ρ s _ hρ) x

end Orthogonal

variable [OrthogonalAction G V]

lemma OrthogonalAction.actionDerivative_skew (b : Lie G) (u v : V) :
    Gram.std V (actionDerivative G V b u) v + Gram.std V u (actionDerivative G V b v) = 0 :=
  SmoothGroupHom.dLie_skew (rot G V) iso b u v

lemma OrthogonalAction.FullLieAction.leftInverse (h : OrthogonalAction.FullLieAction G V) :
    Function.LeftInverse (inverseActionDerivative G V) (actionDerivative G V) := by
  rw [inverseActionDerivative]
  obtain ⟨l,hl⟩ := (actionDerivative G V).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h.inj)
  have he : ∃ f : (V →L[ℝ] V) →L[ℝ] Lie G, Function.LeftInverse f (actionDerivative G V) :=
    ⟨l.toContinuousLinearMap, fun b => LinearMap.congr_fun hl b⟩
  exact Classical.epsilon_spec he

namespace Solder

variable [RegularModel X ⊤] [FiniteDimensional ℝ E] {P Q : Bundle X G} {θ σ : Solder X V}

local notation "ρ" => OrthogonalAction.rot G V

omit [FiniteDimensional ℝ V] [RegularModel X ⊤] [FiniteDimensional ℝ E] in
lemma vectorLeviCivitaWithin_eq_iff {P : VectorBundle X V} (hi : (θ x).IsInvertible)
    (B : VectorConnection X V) :
    θ.vectorLeviCivitaWithin P s x = B x ↔
    ((tangentBundle X).hom P).covariantDerivativeWithin ((θ.metric.leviCivitaWithin s).hom B) θ s x = 0 := by
  have h (z u : E) :
      ((tangentBundle X).hom P).covariantDerivativeWithin ((θ.metric.leviCivitaWithin s).hom B) θ s x z u =
        B x z (θ x u) - θ.vectorLeviCivitaWithin P s x z (θ x u) := by
    rw [vectorLeviCivitaWithin]
    simp only [Bundle.covariantDerivativeWithin, neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, hi.inverse_apply_self,
      add_apply, VectorConnection.hom_apply, sub_apply, Pi.zero_apply, zero_apply]
    abel
  constructor
  · intro e
    ext z u
    rw [h, e, sub_self]; rfl
  · intro e
    ext z v
    obtain ⟨u, rfl⟩ := hi.surjective v
    have he := h z u
    rw [e] at he
    exact (sub_eq_zero.mp he.symm).symm

omit [FiniteDimensional ℝ V] [RegularModel X ⊤] [FiniteDimensional ℝ E] in
lemma vectorLeviCivitaWithin_parallel {P : VectorBundle X V} (hi : (θ x).IsInvertible) :
    ((tangentBundle X).hom P).covariantDerivativeWithin
      ((θ.metric.leviCivitaWithin s).hom (θ.vectorLeviCivitaWithin P s)) θ s x = 0 :=
  (vectorLeviCivitaWithin_eq_iff hi _).mp rfl

lemma RegularWithin.leviCivitaWithin_push (hθ : P.SmoothSolderWithin 1 θ s x)
    (hfull : OrthogonalAction.FullLieAction G V)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 1 s x) :
    Connection.push ρ (θ.leviCivitaWithin P s) x = θ.vectorLeviCivitaWithin (P.push ρ) s x := by
  let Q := P.push ρ
  let B := θ.vectorLeviCivitaWithin Q s
  have hm : Q.gram.covariantDerivativeWithin B.gram (fun _ => Gram.std V) s x = 0 := by
    ext z v w
    obtain ⟨v, rfl⟩ := hθ.isInvertible.surjective v
    obtain ⟨w, rfl⟩ := hθ.isInvertible.surjective w
    have h := Bundle.covariantDerivativeWithin_gram_pull hx hs (tangentBundle_frame_self x) (hP.push _).self
      ((OrthogonalAction.smoothFiberMetric P V).smoothFiberMetricWithin.smoothSectionWithin) hθ.smoothSectionWithin (θ.metric.leviCivitaWithin s) B z v w
    change (tangentBundle X).gram.covariantDerivativeWithin (θ.metric.leviCivitaWithin s).gram θ.metric s x z v w = _ at h
    have he : ((tangentBundle X).hom Q).covariantDerivativeWithin ((θ.metric.leviCivitaWithin s).hom B) θ s x = 0 :=
      vectorLeviCivitaWithin_parallel hθ.isInvertible
    rw [he, hθ.metric.leviCivitaWithin_metric hx hs] at h
    simpa only [zero_apply, map_zero, add_zero] using h.symm
  ext z : 1
  obtain ⟨a,ha⟩ := hfull.surj (B x z) (Bundle.skew_of_metric P ρ OrthogonalAction.iso B hm z)
  rw [Connection.push, leviCivitaWithin]
  change OrthogonalAction.actionDerivative G V (OrthogonalAction.inverseActionDerivative G V (B x z)) = B x z
  rw [← ha, hfull.leftInverse a]

lemma RegularWithin.leviCivitaWithin_parallel (hθ : P.SmoothSolderWithin 1 θ s x)
    (hfull : OrthogonalAction.FullLieAction G V)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 1 s x) :
    ((tangentBundle X).hom (P.push ρ)).covariantDerivativeWithin
      ((θ.metric.leviCivitaWithin s).hom (Connection.push ρ (θ.leviCivitaWithin P s))) θ s x = 0 :=
  (vectorLeviCivitaWithin_eq_iff hθ.isInvertible _).mp (hθ.leviCivitaWithin_push hfull hx hs hP).symm

lemma RegularWithin.leviCivitaWithin_eq_of_parallel (hθ : P.SmoothSolderWithin 1 θ s x)
    (hfull : OrthogonalAction.FullLieAction G V)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 1 s x) {A : Connection X G}
    (h : ((tangentBundle X).hom (P.push ρ)).covariantDerivativeWithin
      ((θ.metric.leviCivitaWithin s).hom (Connection.push ρ A)) θ s x = 0) :
    θ.leviCivitaWithin P s x = A x := by
  have e := (hθ.leviCivitaWithin_push hfull hx hs hP).trans ((vectorLeviCivitaWithin_eq_iff hθ.isInvertible _).mpr h)
  ext z : 1
  exact hfull.inj (DFunLike.congr_fun e z)

lemma RegularWithin.leviCivitaWithin_eq (hθ : P.SmoothSolderWithin 1 θ s x)
    (hfull : OrthogonalAction.FullLieAction G V)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 1 s x) {A : Connection X G}
    (h : let D := ((tangentBundle X).hom (P.push ρ)).covariantDerivativeWithin
           ((θ.metric.leviCivitaWithin s).hom (Connection.push ρ A)) θ s x
         ∀ u v, D u v = D v u) :
    θ.leviCivitaWithin P s x = A x :=
  hθ.leviCivitaWithin_eq_of_parallel hfull hx hs hP
    (Bundle.parallel_of_symm hx hs (tangentBundle_frame_self x) (hP.push ρ).self
      (OrthogonalAction.smoothFiberMetric P V).smoothFiberMetricWithin hθ.smoothSectionWithin hθ.isInvertible (hθ.metric.leviCivitaWithin_metric hx hs)
      (P.covariantDerivativeWithin_std A ρ OrthogonalAction.iso hx hs) h)

omit [FiniteDimensional ℝ V] [RegularModel X ⊤] [FiniteDimensional ℝ E] in
lemma RegularWithin.exists_lift {P : VectorBundle X V} {n : ℕ∞} (hθ : θ.RegularWithin P n s x) :
    ∃ e : (E →L[ℝ] V) → E ≃L[ℝ] V,
      ∀ a : E →L[ℝ] V, a.IsInvertible → (e a).toContinuousLinearMap = a := by
  classical
  refine ⟨fun a => if h : a.IsInvertible then h.choose else hθ.isInvertible.choose, ?_⟩
  intro a hi
  simpa only [dite_eq_left hi] using hi.choose_spec

lemma RegularWithin.leviCivitaWithin_push_transport (hθ : P.SmoothSolderWithin 1 θ s x)
    (hfull : OrthogonalAction.FullLieAction G V)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 1 s x)
    {e : (E →L[ℝ] V) → E ≃L[ℝ] V}
    (he : ∀ a : E →L[ℝ] V, a.IsInvertible → (e a).toContinuousLinearMap = a) :
    Connection.push ρ (θ.leviCivitaWithin P s) x =
      (tangentBundle X).transportWithin (P.push ρ) (e ∘ θ) (θ.metric.leviCivitaWithin s) s x := by
  symm
  rw [Bundle.transportWithin_eq_iff]
  refine Eq.trans (Bundle.covariantDerivativeWithin_congr hx rfl ?_) (hθ.leviCivitaWithin_parallel hfull hx hs hP)
  have h := hθ.2
  rw [insert_eq_of_mem hx] at h
  exact h.mono fun _ hi => he _ hi

lemma RegularWithin.smoothConnectionWithin_leviCivitaWithin (n : ℕ∞)
    (hθ : P.SmoothSolderWithin (n+1) θ s x)
    (hfull : OrthogonalAction.FullLieAction G V)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin (n+1) s x) :
    P.SmoothConnectionWithin n (θ.leviCivitaWithin P s) s x := by
  obtain ⟨e,he⟩ := hθ.exists_lift
  have hv := hθ.smoothSectionWithin.congr_of_eventuallyEq_insert (g := fun y => (e (θ y)).toContinuousLinearMap)
    (hθ.2.mono fun _ hi => he _ hi)
  have ha := (hθ.metric.smoothConnectionWithin_leviCivitaWithin n hx hs).transportWithin (u := e ∘ θ) hx hs
    (regular_tangentBundle X).regularWithin (hP.push ρ) hv
  have hn : 1 ≤ n+1 := le_add_self
  have hp := hP.of_le hn
  refine (Bundle.smoothConnectionWithin_push_iff ρ ⟨_, hfull.leftInverse⟩ hx hs hp).mp ?_
  refine ha.congr_of_eventuallyEq hx ?_
  filter_upwards [eventually_mem_nhdsWithin, hθ.eventually (hP.push ρ), hp.eventually]
    with y hy hyθ hpy
  exact (hyθ.of_le hn).leviCivitaWithin_push_transport hfull hy hs hpy he

omit [FiniteDimensional ℝ E] in
lemma leviCivitaWithin_congr {r : Set X} (hx : x ∈ s) (hst : s =ᶠ[𝓝 x] r)
    (he : θ =ᶠ[𝓝[s] x] σ) :
    θ.leviCivitaWithin P s x = σ.leviCivitaWithin P r x := by
  have he' : θ.metric =ᶠ[𝓝[s] x] σ.metric :=
    he.mono fun _ => congrArg (fun a => (Gram.std V).pull a)
  have hc : (θ.metric.leviCivitaWithin s).hom (0 : VectorConnection X V) x =
      (σ.metric.leviCivitaWithin r).hom 0 x := by
    rw [VectorConnection.hom, VectorConnection.hom, Riemannian.leviCivitaWithin_congr hx hst he']
  rw [leviCivitaWithin, leviCivitaWithin, vectorLeviCivitaWithin, vectorLeviCivitaWithin, he.eq_of_nhdsWithin hx,
      Bundle.covariantDerivativeWithin_congr hx hc he, Bundle.covariantDerivativeWithin_congr_set hst]

lemma leviCivitaWithin_mono {r : Set X} (hx : x ∈ r) (hr : UniqueDiffOnLeaves r)
    (hs : UniqueDiffOnLeaves s)
    (hrs : s ∈ 𝓝[r] x) (hθ : P.SmoothSolderWithin 1 θ s x) :
    θ.leviCivitaWithin P r x = θ.leviCivitaWithin P s x := by
  have hc : (θ.metric.leviCivitaWithin r).hom (0 : VectorConnection X V) x =
      (θ.metric.leviCivitaWithin s).hom 0 x := by
    rw [VectorConnection.hom, VectorConnection.hom, Riemannian.leviCivitaWithin_mono hx hr hs hrs hθ.metric]
  rw [leviCivitaWithin, leviCivitaWithin, vectorLeviCivitaWithin, vectorLeviCivitaWithin, Bundle.covariantDerivativeWithin_congr hx hc (.refl _ _),
      Bundle.covariantDerivativeWithin_mono_of_mem_nhdsWithin hθ.smoothSectionWithin hx hr hs hrs]

lemma leviCivitaWithin_rotate {k : X → G} (hfull : OrthogonalAction.FullLieAction G V)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 1 s x) (hQ : Q.RegularWithin 1 s x)
    (hθ : P.SmoothSolderWithin 1 θ s x) (hk : P.SmoothBundleMapWithin Q 1 k s x) :
    (θ.rotate k).leviCivitaWithin Q s x = P.gaugeWithin Q k (θ.leviCivitaWithin P s) s x := by
  let a := θ.leviCivitaWithin P s
  apply (hθ.rotate hk).leviCivitaWithin_eq_of_parallel hfull hx hs hQ (A := P.gaugeWithin Q k a s)
  rw [metric_rotate]
  have hk' := hk.push ρ
  have hp := (hP.push ρ).self
  have hq := (hQ.push ρ).self
  have dk := Bundle.covariantDerivativeWithin_gaugeWithin_eq_zero (A := Connection.push ρ a) hx hs hp hq hk'
  have d := Bundle.parallel_comp hx hs (tangentBundle_frame_self x) hp hq hk'.smoothSectionWithin hθ.smoothSectionWithin dk
    (hθ.leviCivitaWithin_parallel hfull hx hs hP)
  refine Eq.trans ?_ d
  unfold rotate
  refine Bundle.covariantDerivativeWithin_congr hx ?_ (.refl _ _)
  ext z : 1
  rw [VectorConnection.hom, VectorConnection.hom, ← Bundle.gaugeWithin_push ρ hx hs hk a]
  rfl

lemma leviCivitaWithin_pullWithin [RegularModel Y ⊤] [FiniteDimensional ℝ F]
    {P : Bundle Y G} {θ : Solder Y V} (hfull : OrthogonalAction.FullLieAction G V)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (ht : UniqueDiffOnLeaves t)
    (hf : SmoothWithin 2 f s x) (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t)
    (hi : (diffWithin f s x).IsInvertible)
    (hP : P.RegularWithin 1 t (f x)) (hθ : P.SmoothSolderWithin 1 θ t (f x)) :
    (θ.pullWithin f s).leviCivitaWithin (P.pull f) s x = Connection.pullWithin f s (θ.leviCivitaWithin P t) x := by
  have hf₁ := hf.of_le (show 1 ≤ (2 : ℕ∞) by decide)
  apply (hθ.solder_pullWithin hx hs hf hm hi).leviCivitaWithin_eq_of_parallel hfull hx hs (hP.pull' hf₁ hm)
    (A := Connection.pullWithin f s (θ.leviCivitaWithin P t))
  rw [metric_pullWithin, ← Connection.pullWithin_push]
  have dd := Riemannian.parallel_pullWithin hx hs ht hf hm hi hθ.metric
  have dt := hθ.leviCivitaWithin_parallel hfull (hm.self_of_nhdsWithin hx) ht hP
  have db := Bundle.covariantDerivativeWithin_pullWithin'
    (A := (θ.metric.leviCivitaWithin t).hom (Connection.push ρ (θ.leviCivitaWithin P t))) hx hs ht hf₁ hm hθ.smoothSectionWithin
  rw [VectorConnection.pullWithin_hom] at db
  conv_rhs at db => rw [Connection.pullWithin, dt, ContinuousLinearMap.zero_comp]
  have hb := hθ.smoothSectionWithin.pull' hf₁ hm
  rw [← Bundle.hom_pull] at db hb
  have hf' := hf.smoothSectionWithin_diffWithin (m := 1) le_rfl hx hs
  have d := Bundle.parallel_comp
    (Q := (tangentBundle Y).pull f) (R := (P.push ρ).pull f)
    hx hs (tangentBundle_frame_self x) (tangentBundle_frame_self (f x)) (hP.push ρ).self hb hf' db dd
  exact d

lemma RegularWithin.leviCivitaWithin_eq_normed {x : E} {s : Set E} {θ : Solder E V}
    (hθ : (1 : Bundle E G).SmoothSolderWithin 1 θ s x) (hfull : OrthogonalAction.FullLieAction G V)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) {A : E →L[ℝ] Lie G}
    (h : ∀ u v,
      fderivWithin ℝ θ s x u v + OrthogonalAction.actionDerivative G V (A u) (θ x v) =
      fderivWithin ℝ θ s x v u + OrthogonalAction.actionDerivative G V (A v) (θ x u)) :
    θ.leviCivitaWithin (1 : Bundle E G) s x = A := by
  refine hθ.leviCivitaWithin_eq hfull hx hs Bundle.regularWithin_one (A := fun _ => A) ?_
  dsimp only
  intro u v
  rw [tangentBundle_self, Bundle.push_one, Bundle.hom_one_one, Bundle.one_covariantDerivativeWithin, diffWithin_selfModel]
  simp only [add_apply, ContinuousLinearMap.flip_apply, VectorConnection.hom_apply, Connection.push, sub_apply,
    ContinuousLinearMap.comp_apply]
  rw [← add_sub_assoc, ← add_sub_assoc, h u v, hθ.metric.leviCivitaWithin_symm hx hs]

lemma RegularAt.leviCivita_parallel (hθ : P.SmoothSolderAt 1 θ x)
    (hfull : OrthogonalAction.FullLieAction G V) (hP : P.RegularAt 1 x) :
    ((tangentBundle X).hom (P.push ρ)).covariantDerivative
      (θ.metric.leviCivita.hom (Connection.push ρ (θ.leviCivita P))) θ x = 0 :=
  hθ.leviCivitaWithin_parallel hfull (mem_univ _) uniqueDiffOnLeaves_univ hP

lemma RegularAt.smoothConnectionAt_leviCivita (n : ℕ∞) (hθ : P.SmoothSolderAt (n+1) θ x)
    (hfull : OrthogonalAction.FullLieAction G V) (hP : P.RegularAt (n+1) x) :
    P.SmoothConnectionAt n (θ.leviCivita P) x :=
  hθ.smoothConnectionWithin_leviCivitaWithin n hfull (mem_univ _) uniqueDiffOnLeaves_univ hP

lemma RegularOn.smoothConnectionOn_leviCivitaWithin (n : ℕ∞) (hθ : P.SmoothSolderOn (n+1) θ s)
    (hfull : OrthogonalAction.FullLieAction G V) (hs : UniqueDiffOnLeaves s) (hP : P.RegularOn (n+1) s) :
    P.SmoothConnectionOn n (θ.leviCivitaWithin P s) s :=
  fun x hx => (hθ x hx).smoothConnectionWithin_leviCivitaWithin n hfull hx hs (hP x hx)

lemma Regular.smoothConnection_leviCivita (n : ℕ∞) (hθ : P.SmoothSolder (n+1) θ)
    (hfull : OrthogonalAction.FullLieAction G V) (hP : P.Regular (n+1)) :
    P.SmoothConnection n (θ.leviCivita P) :=
  fun x => (hθ x).smoothConnectionAt_leviCivita n hfull (hP x)

omit [FiniteDimensional ℝ E] in
lemma leviCivitaWithin_of_mem (hs : s ∈ 𝓝 x) :
    θ.leviCivitaWithin P s x = θ.leviCivita P x :=
  leviCivitaWithin_congr (mem_of_mem_nhds hs) (eventuallyEqSet_univ.mpr hs) (.refl _ _)

omit [FiniteDimensional ℝ E] in
lemma leviCivita_congr (he : θ =ᶠ[𝓝 x] σ) :
    θ.leviCivita P x = σ.leviCivita P x :=
  leviCivitaWithin_congr (mem_univ _) (.refl _ _) (he.filter_mono nhdsWithin_le_nhds)

lemma leviCivita_rotate {k : X → G} (hfull : OrthogonalAction.FullLieAction G V)
    (hP : P.RegularAt 1 x) (hQ : Q.RegularAt 1 x)
    (hθ : P.SmoothSolderAt 1 θ x) (hk : P.SmoothBundleMapAt Q 1 k x) :
    (θ.rotate k).leviCivita Q x = P.gauge Q k (θ.leviCivita P) x :=
  leviCivitaWithin_rotate hfull (mem_univ _) uniqueDiffOnLeaves_univ hP hQ hθ hk

lemma leviCivita_pull [RegularModel Y ⊤] [FiniteDimensional ℝ F]
    {P : Bundle Y G} {θ : Solder Y V} (hfull : OrthogonalAction.FullLieAction G V)
    (hf : SmoothAt 2 f x)
    (hi : (diff f x).IsInvertible)
    (hP : P.RegularAt 1 (f x)) (hθ : P.SmoothSolderAt 1 θ (f x)) :
    (θ.pull f).leviCivita (P.pull f) x = Connection.pull f (θ.leviCivita P) x :=
  leviCivitaWithin_pullWithin hfull (mem_univ _) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ hf (.of_forall fun _ => mem_univ _) hi hP hθ

end Solder

end Yamabe.Manifolds

end

end

end OAI
