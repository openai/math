module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.IDefs
public import OAI.NumberTheory.Transcendence.Curves.Integrals.PathDeriv
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VFlag
public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSChart
public import OAI.NumberTheory.Transcendence.Curves.Punctured
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.Analytic.Uniqueness

/-! # Thinness and analytic continuation for Hodge vectors

The Hodge condition propagates on the path space if true on a whole germ,
by real analyticity of the Hodge-metric projections in any branch. Thus
the level locus has empty interior, by Baire.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec.Patch.Obs

open Filter Topology Set Matrix Curves H.VHS
open Path.Homotopic.Quotient

variable {r : ℕ} {U : Set (Fin r → ℂ)} {a : U} {n : Type} [DecidableEq n] [Fintype n]
  (X : Obs a n) {x : U} {v : n → ℂ}

lemma branch (γ : πpath a x) :
    ∃ f : (Fin r → ℂ) → Filtration n, Horizontal f x.val ∧
      Continues (fun y => X.F y) γ (fun z => f z.val) := by
  obtain ⟨f,V,hV,hf,h⟩ := X.horiz x γ
  exact ⟨f,hf,V,hV,fun _ p hp => h _ p (range_subset_iff.mpr hp)⟩

private lemma equations (hU : IsOpen U) (γ : πpath a x) :
    ∃ (f : (Fin r → ℂ) → Filtration n) (g : (n → ℂ) → (Fin r → ℂ) → n → ℂ),
      Continues (fun y => X.F y) γ (fun z => f z.val) ∧
      (∀ v z, v ∈ f z 0 ↔ g v z = 0) ∧
      ∀ᶠ z in 𝓝 x.val, ∀ v, AnalyticAt ℝ (g v) z := by
  classical
  have := hU.locallyPathConnectedSpace
  obtain ⟨f,hf,h⟩ := X.branch γ
  have pos : ∀ᶠ z in 𝓝 x.val, X.B.Positive (f z) := by
    rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq, eventually_map]
    filter_upwards [h.exists_eventually] with z hz
    obtain ⟨δ,hδ⟩ := hz
    rw [hδ.self]
    exact (X.pure ..).positive
  let G z := if hz : X.B.Positive (f z) then hz.flag else (pos.self_of_nhds).flag
  have e : f =ᶠ[𝓝 x.val] fun z => (G z).fil := by
    filter_upwards [pos] with z hz
    dsimp only [G]; rw [dite_eq_left hz]; rfl
  refine ⟨fun z => (G z).fil, fun v z => (G z).P 0 v - v, h.congr (e.comp_tendsto continuous_subtype_val.continuousAt),
    fun v z => ?_, ?_⟩
  · rw [sub_eq_zero]
    exact ⟨(G z).P_eq, fun h => h ▸ (G z).P_mem _ _⟩
  filter_upwards [((hf.congr e).analyticAt_P 0).eventually_analyticAt] with z hz v
  exact (((ContinuousLinearMap.apply ℂ (n → ℂ) v).restrictScalars ℝ).analyticAt _ |>.comp hz).sub
    analyticAt_const

/-- The assertion of being Hodge throughout a branch germ is constant
on the path space. -/
lemma persistent (hU : IsOpen U) {γ : πpath a x}
    (h : Continues (fun y δ => v ∈ X.F y δ 0) γ (fun _ => True)) :
    X.Persistent v := by
  have := hU.locallyPathConnectedSpace
  let C : PathFn a Prop := fun _ δ => Continues (fun y ε => v ∈ X.F y ε 0) δ (fun _ => True)
  have step : ∀ ⦃x⦄ (γ : πpath a x), Continues C γ (fun _ => C γ) := by
    intro x γ
    obtain ⟨f,g,hf,he,hg⟩ := X.equations hU γ
    obtain ⟨V,hV,prop⟩ := hf.propagate
    obtain ⟨rpos,r0,hball⟩ := Metric.mem_nhds_iff.mp hg
    let D := Metric.ball x.val rpos
    have hg' : AnalyticOnNhd ℝ (g v) D := fun _ hz => hball hz v
    have key (z : U) (δ : πpath a z)
        (hf : Continues (fun y => X.F y) δ (fun z => f z.val)) (hz : z.val ∈ D) :
        C δ ↔ D.EqOn (g v) 0 := by
      have hv := hf.comp (v ∈ · 0)
      constructor
      · intro c
        refine hg'.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball ..).isPreconnected hz ?_
        rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq]
        rw [EventuallyEq, eventually_map]
        filter_upwards [hv.unique c] with t ht
        exact (he ..).mp (of_eq_true ht)
      intro e
      apply hv.congr
      filter_upwards [continuous_subtype_val.continuousAt (Metric.isOpen_ball.mem_nhds hz)] with t ht
      exact eq_true ((he ..).mpr (e ht))
    refine ⟨_, inter_mem hV
      (continuous_subtype_val.continuousAt (Metric.ball_mem_nhds x.val r0)), ?_⟩
    intro z p hp
    have hz : z.val ∈ D := by simpa only [Path.target, mem_preimage, D] using (hp 1).2
    rw [key _ _ (prop p fun t => (hp t).1) hz, key _ _ hf (Metric.mem_ball_self r0)]
  intro z δ
  have : C δ := by rw [PathFn.constant step, ← PathFn.constant step (γ := γ)]; exact h
  exact of_eq_true (Continues.self this).symm

structure Candidate (b : ℝ) (v : n → ℂ) : Prop where
  integral (i : n) : ∃ k : ℤ, ↑k = v i
  le : (star v ⬝ᵥ X.B.Q *ᵥ v).re ≤ b
  bad : ¬X.Persistent v

/-- Level locus of classes with polarized square bounded above by b. -/
def level (b : ℝ) : Set (Fin r → ℂ) :=
  {x | ∃ (hx : x ∈ U) (γ : πpath a ⟨x,hx⟩) (v : n → ℂ), X.Candidate b v ∧ v ∈ X.F _ γ 0}

variable {b : ℝ}

lemma mon_isom (δ : πpath a a) : X.B.Isom (X.mon δ).val := by
  have e : (X.mon δ).valᴴ = (X.mon δ).valᵀ := by
    ext i j
    obtain ⟨k,hk⟩ := X.integral δ j i
    rw [conjTranspose_apply, transpose_apply, ← hk, star_intCast]
  rw [Pairing.Isom,e,X.isometry]

lemma candidate_mon (δ : πpath a a) (hv : X.Candidate b v) :
    X.Candidate b ((X.mon δ).val *ᵥ v) where
  integral i := by
    choose z hz using X.integral δ i
    choose w hw using hv.integral
    exact ⟨z ⬝ᵥ w, by simp [mulVec, dotProduct, hz, hw]⟩
  le := by rw [(X.mon_isom δ).dot]; exact hv.le
  bad h := hv.bad <| by
    intro y γ
    have := (X.equiv δ ..).mpr (h y (δ.symm.trans γ))
    simpa only [← trans_assoc, trans_symm, refl_trans] using this

lemma mem_level_iff (γ : πpath a x) :
    x.val ∈ X.level b ↔ ∃ v, X.Candidate b v ∧ v ∈ X.F x γ 0 := by
  refine ⟨?_, fun h => ⟨x.property,γ,h⟩⟩
  rintro ⟨_,γ',v,hv,h⟩
  exact ⟨_, X.candidate_mon (γ'.trans γ.symm) hv,
    (X.equiv ..).mp (by rw [trans_assoc, symm_trans, trans_refl]; exact h)⟩

theorem level_thin (hU : IsOpen U) : interior (X.level b) = ∅ := by
  have := hU.locallyPathConnectedSpace
  have : (Set.ofPred (X.Candidate b)).Countable := by
    refine (countable_range (fun k : n → ℤ => fun i => (k i : ℂ))).mono fun v hv => ?_
    choose k hk using (Candidate.integral hv)
    exact ⟨k, funext hk⟩
  have := this.to_subtype
  refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
  obtain ⟨hyU,γ,_⟩ := interior_subset hy
  obtain ⟨f,g,hf,he,hg⟩ := X.equations hU γ
  obtain ⟨D,hD,hDo,hDy⟩ := mem_nhds_iff.mp (inter_mem hf.exists_eventually
    (continuous_subtype_val.continuousAt
      (inter_mem hg (mem_interior_iff_mem_nhds.mp hy))))
  have hsec (z : D) := (hD z.property).1
  let V (v : Set.ofPred (X.Candidate b)) : Set D := {z | g v z.val.val = 0}
  have closed v : IsClosed (V v) := by
    refine isClosed_eq (continuous_iff_continuousAt.mpr fun z => ?_) continuous_const
    exact ((hD z.property).2.1 v).continuousAt.comp (f := Subtype.val ∘ Subtype.val)
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt
  have cover : ⋃ v, V v = univ := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨δ,hδ⟩ := hsec z
    obtain ⟨v,hv,h⟩ := (X.mem_level_iff (γ.trans δ)).mp (hD z.property).2.2
    rw [← hδ.self] at h
    exact mem_iUnion.mpr ⟨⟨v,hv⟩, (he ..).mp h⟩
  have : Nonempty D := ⟨⟨_,hDy⟩⟩
  have := hU.locallyCompactSpace
  have := hDo.locallyCompactSpace
  obtain ⟨v,z,hz⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  obtain ⟨δ,hδ⟩ := hsec z
  refine v.property.bad <| X.persistent hU <| (hδ.comp (v.val ∈ · 0)).congr ?_
  rw [← hDo.isOpenEmbedding_subtypeVal.map_nhds_eq, EventuallyEq, eventually_map]
  filter_upwards [mem_interior_iff_mem_nhds.mp hz] with t ht
  exact eq_true ((he ..).mpr ht)

/-! ## Development on convex domains and deck translations -/

section develop
variable {A : Type*} [TopologicalSpace A] {d e : C(A, A)} {f : C(A, U)}
  {q : (t : A) → πpath a (f t)} {δ ε : πpath a a}

private structure Deck (q : (t : A) → πpath a (f t)) (d : C(A, A)) (δ : πpath a a) : Prop where
  eq (t : A) : f (d t) = f t
  trans (t : A) : δ.trans (q (d t)) = (q t).cast rfl (eq t)

private lemma map_deck {t u : A} (h : ∀ t, f (d t) = f t) (p : πpath t u) :
    (p.map d).map f = (p.map f).cast (h _) (h _) := by
  induction p using Path.Homotopic.Quotient.ind with
  | _ p =>
    change Path.Homotopic.Quotient.mk ((p.map d.continuous).map f.continuous) =
      Path.Homotopic.Quotient.mk ((p.map f.continuous).cast (h _) (h _))
    congr 1
    ext s : 2
    exact h _

private def IsLift (q : (t : A) → πpath a (f t)) :=
  ∀ ⦃t u : A⦄ (p : πpath t u), (q t).trans (p.map f) = q u

private lemma IsLift.branch [LocallyPathConnectedSpace A] (h : IsLift q) (t : A) :
    BranchAt f q t := by
  intro V hV
  filter_upwards [pathComponentIn_mem_nhds (f.continuous.continuousAt hV)] with s hs
  obtain ⟨p,hp⟩ := hs
  exact ⟨p.map f.continuous,hp,(h (.mk p)).symm⟩

private lemma IsLift.loop [PathConnectedSpace A] (hq : IsLift q)
    (hd : ∀ t, f (d t) = f t) : ∃ δ, Deck q d δ := by
  obtain ⟨t⟩ := (inferInstance : Nonempty A)
  refine ⟨((q t).cast rfl (hd t)).trans (q (d t)).symm,hd,fun u => ?_⟩
  let p : πpath t u := .mk (PathConnectedSpace.somePath t u)
  rw [← hq (p.map d), trans_assoc, πpath.symm_trans_trans, map_deck hd,
    ← πpath.cast_trans, hq]

private lemma Deck.unique [Nonempty A] (h : Deck q d δ) (h' : Deck q d ε) :
    δ = ε := by
  obtain ⟨t⟩ := (inferInstance : Nonempty A)
  exact πpath.trans_right_cancel (q (d t)) ((h.trans t).trans (h'.trans t).symm)

private lemma Deck.comp (h : Deck q d δ) (h' : Deck q e ε) :
    Deck q (d.comp e) (ε.trans δ) := by
  refine ⟨fun t => (h.eq _).trans (h'.eq t), fun t => ?_⟩
  have H := πpath.cast_trans ε (q (e t)) rfl rfl (h.eq (e t))
  rw [h'.trans, Path.Homotopic.Quotient.cast_cast] at H
  dsimp only [ContinuousMap.comp_apply]
  rw [trans_assoc, h.trans]
  simpa using H.symm

private lemma Deck.push_eq (h : Deck q d δ) (t : A) :
    X.F _ (q (d t)) = push (X.mon δ).val (X.F _ (q t)) := by
  have cast {y : U} (p : πpath a y) {z} (e : z = y) : X.F _ (p.cast rfl e) = X.F _ p := by
    subst z; simp
  ext i v
  obtain ⟨w,rfl⟩ := mat_surj (X.mon δ).isUnit v
  rw [mulVec_mem_push_iff (X.mon δ).isUnit, ← X.equiv, h.trans, cast]

end develop

lemma mon_refl : X.mon (.refl a) = 1 :=
  mul_left_cancel (a := X.mon (.refl a)) <| by rw [← X.compose, refl_trans, mul_one]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {D : Set E} {g : E → Fin r → ℂ} {ι : Type*}

structure Development (D : Set E) (g : E → Fin r → ℂ) (e : ι → E)
    (F : E → Filtration n) (T : ι → Mat n) : Prop where
  pure (z : E) : z ∈ D → X.B.Pure (F z)
  lvl (z : E) : z ∈ D → ∀ b,
    g z ∈ X.level b ↔ ∃ v, X.Candidate b v ∧ v ∈ F z 0
  horiz (z : E) : z ∈ D → Horizontal F z
  step (z : E) : z ∈ D → ∀ i, F (z + e i) = push (T i) (F z)
  trivial (i) : e i = 0 → T i = 1
  comm (i j) : Commute (T i) (T j)
  isom (i) : X.B.Isom (T i)
  integral (i j k) : ∃ a : ℤ, ↑a = T i j k


/-- Develop the period map on a convex parameter domain. -/
lemma develop (hDo : IsOpen D) (hD : Convex ℝ D) (hg : MapsTo g D U)
    (ha : AnalyticOnNhd ℂ g D) (e : ι → E)
    (he : ∀ z ∈ D, ∀ i, z + e i ∈ D ∧ g (z + e i) = g z)
    (hne : ∃ z ∈ D, g z ∈ X.level b) :
    ∃ F T, X.Development D g e F T := by
  classical
  obtain ⟨z,hz,_,γ,_⟩ := hne
  have := isPathConnected_iff_pathConnectedSpace.mp (hD.isPathConnected ⟨z,hz⟩)
  have := hDo.locallyPathConnectedSpace
  let f : C(D, U) := ⟨fun t => ⟨g t, hg t.property⟩,ha.continuousOn.domRestrict.subtype_mk _⟩
  let p (t : D) : πpath (⟨z,hz⟩ : D) t := .mk (PathConnectedSpace.somePath _ _)
  let q t : πpath a (f t) := γ.trans ((p t).map f)
  have hq : IsLift q := by
    intro t u r
    dsimp only [q]
    rw [trans_assoc, ← πpath.map_trans, πpath.allEq_of_convex hD ((p t).trans r) (p u)]
  let d (i : ι) : C(D, D) :=
    ⟨fun t => ⟨t + e i,(he _ t.property i).1⟩,
      (continuous_subtype_val.add continuous_const).subtype_mk _⟩
  have hd i t : f (d i t) = f t := Subtype.ext (he _ t.property i).2
  choose δ hδ using fun i => hq.loop (hd i)
  let F z := if h : z ∈ D then X.F _ (q ⟨z,h⟩) else ⊥
  refine ⟨F,fun i => (X.mon (δ i)).val,?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,fun _ => X.mon_isom _,fun _ => X.integral _⟩
  · intro z hz; simpa only [F,dite_eq_left hz] using X.pure _ (q ⟨z,hz⟩)
  · intro z hz b
    simp only [F,dite_eq_left hz]
    exact X.mem_level_iff (q ⟨z,hz⟩)
  · intro z hz
    obtain ⟨H,hH,h⟩ := X.branch (q ⟨z,hz⟩)
    have : Horizontal H (g z) := hH
    apply (this.comp (ha _ hz)).congr
    rw [← show Filter.map Subtype.val (𝓝 (⟨z,hz⟩ : D)) = 𝓝 z from
      hDo.isOpenEmbedding_subtypeVal.map_nhds_eq _, EventuallyEq, eventually_map]
    filter_upwards [h.branch (hq.branch _)] with t ht
    simp only [F,dite_eq_left t.property]
    exact ht.symm
  · intro z hz i
    simp only [F,dite_eq_left hz,dite_eq_left (he _ hz i).1]
    exact (hδ i).push_eq X ⟨z,hz⟩
  · intro i hi
    have eq : d i = ContinuousMap.id D := ContinuousMap.ext fun t =>
      Subtype.ext (by change t.val + e i = t.val; rw [hi,add_zero])
    have : δ i = refl a := by
      apply (hδ i).unique
      rw [eq]
      exact ⟨fun _ => rfl, by simp⟩
    rw [this,X.mon_refl]
    rfl
  · intro i j
    have eq : (d i).comp (d j) = (d j).comp (d i) :=
      ContinuousMap.ext fun t => Subtype.ext (add_right_comm t.val (e j) (e i))
    have : (δ j).trans (δ i) = (δ i).trans (δ j) :=
      ((hδ i).comp (hδ j)).unique (eq.symm ▸ (hδ j).comp (hδ i))
    unfold Commute SemiconjBy
    rw [← Units.val_mul, ← Units.val_mul, ← X.compose, ← X.compose, this]

end OAI.NumberTheory.Transcendence.MumfordTate.Spec.Patch.Obs
