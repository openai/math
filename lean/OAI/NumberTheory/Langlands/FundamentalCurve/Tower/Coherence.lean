module

public import OAI.NumberTheory.Langlands.LevelHeight
public import OAI.NumberTheory.Langlands.HeightActionAPI
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActQuotient
import OAI.NumberTheory.Langlands.ED.Scalar.Efficiency

/-!
# Height representation at full level

Assuming height setup and compatibility of levels, we prove coherence of
the height space. The full representation identifies with a closed
invariant subspace of the representation from the full horizontal
category. This also yields a density statement in terms of marked families.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ED ArithmeticIntersections WireSys

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

/-- Stage hypotheses for the height theorem (all levels). -/
structure HeightSetup (T : Tower B) : Prop where
  setup : ∀ (L : T.Level) c, L.D.HeightSetup B.heightScalar c
  quotient : ∀ ⦃L M : T.Level⦄ (h : L ≤ M),
    M.D.QuotientAction L.D (TimeGroup.map (Level.projOfLE h)).toMonoidHom

variable [Division]

namespace Level

/-- The height space directly from horizontal arithmetic
(as opposed to completing from Lie levels). -/
abbrev stageHeight (L : T.Level) (c : Bool) :=
  L.D.sub.height B.heightScalar c

abbrev stageRep (L : T.Level) (c : Bool) :=
  L.D.heightRep B.heightScalar c

end Level

open Level

variable {L M : T.Level} {c c' : Bool}

theorem lie_le_height (q : LieQuotient T.K) :
    (lie q).height ≤ T.height :=
  (le_iSup (fun q : LieQuotient T.K => (lie q).height) q).trans
    (Submodule.le_topologicalClosure _)

namespace HeightSetup

variable [HeightAPI] (h : T.HeightSetup)

include h

theorem inclusion (hle : L ≤ M) (hc : c ≤ c') :
    L.D.sub.HeightInclusion M.D.sub B.heightScalar c c' :=
  (h.setup M c').inclusion (h.quotient hle).sub_le hc

theorem stage_le (hle : L ≤ M) (hc : c ≤ c') :
    L.stageHeight c ≤ M.stageHeight c' :=
  (h.inclusion hle hc).le

theorem stage_intertwine (hle : L ≤ M) (hc : c ≤ c') (z : M.Z)
    (v : L.stageHeight c) (w : M.stageHeight c') (he : v.val = w.val) :
    ((L.stageRep c).ρ (TimeGroup.map (projOfLE hle) z) v).val = ((M.stageRep c').ρ z w).val := by
  have q := h.quotient hle
  have r := (h.setup L c).match_of_le (h.setup M c') q.sub_le hc
    (TimeGroup.map (projOfLE hle) z⁻¹) z⁻¹ rfl (fun _ _ hp => (q.eval _ hp).symm)
    v w he
  rwa [map_inv _ z, inv_inv, inv_inv] at r

theorem mono : Monotone (Level.height (T := T)) := by
  intro L M hle
  cases L <;> cases M
  · have g := h.stage_le hle (le_refl true)
    exact g
  · exact lie_le_height _
  · exact False.elim hle
  · exact le_rfl

theorem dense :
    Dense {v : T.height | ∃ q : LieQuotient T.K, v.val ∈ (lie q).height} := by
  have mon : Monotone (fun q : LieQuotient T.K => (lie q).height) :=
    fun _ _ le => h.mono (lie_le_lie.mpr le)
  intro v
  have j : v.val ∈ (⨆ q : LieQuotient T.K, (lie q).height).topologicalClosure := v.property
  refine closure_subtype.mpr (closure_mono ?_ j)
  intro w hw
  obtain ⟨q,hq⟩ := (Submodule.mem_iSup_of_directed _ mon.directed_le).mp hw
  exact ⟨⟨w,lie_le_height _ hq⟩, ⟨q,hq⟩, rfl⟩

theorem into_stage (L : T.Level) : L.height ≤ L.stageHeight true := by
  cases L with
  | lie _ => exact le_refl _
  | full =>
    have j : (⨆ q : LieQuotient T.K, (lie q).height) ≤
        (full : T.Level).stageHeight true := by
      refine iSup_le (fun q => ?_)
      have g := h.stage_le (le_full (lie q)) (le_refl true)
      exact g
    exact Submodule.topologicalClosure_minimal _ j (Sub.isClosed_height ..)

omit h [Division] [HeightAPI] in
private theorem pick_sub {G V : Type} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {X Y : Submodule ℂ V} (i : X ≤ Y) (a : UAct G Y) {s : Set X}
    {P : UAct G X → Prop}
    (cl : IsClosed (X : Set V)) (hd : Dense s)
    (inv : ∀ x ∈ s, ∀ z, (a.ρ z (Submodule.inclusion i x)).val ∈ X)
    (iff : ∀ b, P b ↔ ∀ x ∈ s, ∀ z,
      (b.ρ z x).val = (a.ρ z (Submodule.inclusion i x)).val) :
    ∀ (z : G) (x : X) (y : Y), x.val = y.val → ((UAct.pick P).ρ z x).val = (a.ρ z y).val := by
  let j : X →L[ℂ] Y := X.subtypeL.codRestrict Y (fun x => i x.property)
  let f (z : G) : X →L[ℂ] V := Y.subtypeL.comp ((a.ρ z).comp j)
  let g (z : G) := (f z).codRestrict X (fun x =>
    closure_minimal (fun _ hw => inv _ hw z) (cl.preimage (f z).continuous) (hd x))
  have e z x : j (g z x) = a.ρ z (j x) := Subtype.ext rfl
  have inj : Function.Injective j := fun _ _ h => Subtype.ext (congrArg (fun x : Y => x.val) h)
  let r : G →* X →L[ℂ] X :=
    { toFun := g
      map_one' := by
        ext1; apply inj
        rw [e, map_one]; rfl
      map_mul' := by
        intros; ext1; apply inj
        rw [mul_apply_eq_comp, e, e, e, map_mul]; rfl }

  let b : UAct G X :=
    { ρ := r
      continuous_ρ := fun x => continuous_induced_rng.mpr (a.continuous_ρ (j x)).subtype_val
      unitary := fun z x => a.unitary z (j x) }
  have hb := (iff _).mp (UAct.pick_spec ⟨b, (iff b).mpr (fun _ _ _ => rfl)⟩)
  intro z x y he
  rw [← (Subtype.ext he : j x = y)]
  exact closure_minimal (fun _ hw => hb _ hw z)
    (isClosed_eq ((UAct.pick P).ρ z).continuous.subtype_val (f z).continuous) (hd x)

theorem rep_eq_stage (L : T.Level) (z : L.Z) (v : L.height) (w : L.stageHeight true)
    (he : v.val = w.val) :
    (L.heightRep.ρ z v).val = ((L.stageRep true).ρ z w).val := by
  cases L with
  | lie q =>
    have e : (v : (lie q).stageHeight true) = w := Subtype.ext he
    subst w
    rfl
  | full =>
    let i := h.into_stage full
    let a := (full : T.Level).D.heightAct B.heightScalar true
    have law (q : LieQuotient T.K) (x : (lie q).height) (y : T.height)
        (e : x.val = y.val) (z : T.Z) :=
      h.stage_intertwine (le_full (lie q)) (le_refl true) z x (Submodule.inclusion i y) e
    have result := pick_sub (P := FullAction) i a (isClosed_height _) h.dense
    apply result _ _ z v w he
    · rintro y ⟨q,m⟩ z
      change ((full.stageRep true).ρ z (Submodule.inclusion i y)).val ∈ _
      rw [← law q ⟨_,m⟩ y rfl]
      apply lie_le_height q
      exact Subtype.prop _
    · intro b
      constructor
      · rintro g y ⟨q,m⟩ z
        let x : (lie q).height := ⟨_,m⟩
        exact (g q z x y rfl).trans (law q x y rfl z)
      · intro g q z x y e
        have m : y.val ∈ (lie q).height := by rw [← e]; exact x.property
        exact (g y ⟨q,m⟩ z).trans (law q x y e z).symm

theorem coherentHeight : T.CoherentHeight where
  mono := h.mono
  dense := h.dense
  intertwine {L M} hle z v w he := by
    let x : L.stageHeight true := Submodule.inclusion (h.into_stage L) v
    let y : M.stageHeight true := Submodule.inclusion (h.into_stage M) w
    rw [h.rep_eq_stage M _ w y rfl, h.rep_eq_stage L _ v x rfl]
    exact (h.stage_intertwine hle le_rfl z x y he).symm

theorem rep_eq_any_stage (L : T.Level) (c : Bool) (z : L.Z) (v : L.height)
    (w : L.stageHeight c) (he : v.val = w.val) :
    (L.heightRep.ρ z v).val = ((L.stageRep c).ρ z w).val := by
  let x := Submodule.inclusion (h.into_stage L) v
  rw [h.rep_eq_stage L z v x rfl]
  have g := h.stage_intertwine (le_refl L) (Bool.le_true c) z w x he.symm
  symm
  rwa [show TimeGroup.map (projOfLE (le_refl L)) z = z from Prod.ext rfl (projOfLE_refl ..)]
    at g

/-- If the height vector of A belongs to the level space L
(true automatically if L a Lie level), its translates match the representation. -/
theorem action_realize (L : T.Level) {d : Type} [Fintype d] {A : Diagram d (L.horiz c).R.B}
    (ha : (L.D.sub.scalar B.heightScalar c).Horizontal A) (x : d → ℂ) (v : L.height)
    (he : B.heightScalar.vec (A.post (L.horiz c).realize.bundleAF) x = v.val) (z : L.Z) :
    B.heightScalar.vec
        ((A.post (L.D.translate c z).bundleAF).post (L.horiz c).realize.bundleAF) x =
      (Real.sqrt (TimeGroup.scale z) : ℂ) • (L.heightRep.ρ z⁻¹ v).val := by
  rw [h.rep_eq_any_stage _ c _ _ (L.D.sub.hvec B.heightScalar c A x)]
  · exact (h.setup L c).action_realize ha x z
  · rw [L.D.sub.coe_hvec _ _ ha]; exact he.symm

theorem dense_level (L : T.Level) :
    Dense {v : L.height | ∃ q : LieQuotient T.K,
      lie q ≤ L ∧ v.val ∈ (lie q).height} := by
  cases L with
  | lie q => exact fun v => subset_closure ⟨q,le_refl _,v.property⟩
  | full =>
    apply h.dense.mono
    rintro v ⟨q,hq⟩
    exact ⟨q,le_full _,hq⟩

variable [Division.Laws] [PencilExtension.{0}]

/-- Unary families at Lie stages are dense in every level. -/
theorem dense_lie_unary (L : T.Level) (c : Bool)
    (hsame : ∀ q : LieQuotient T.K, (lie q).height ≤ (lie q).stageHeight c) :
    Dense {v : L.height | ∃ (q : LieQuotient T.K) (_ : lie q ≤ L)
      (A : Diagram Unit ((lie q).horiz c).R.B),
      ((lie q).D.sub.scalar B.heightScalar c).Horizontal A ∧
      ((lie q).D.sub.hvec B.heightScalar c A 1).val = v.val} := by
  intro v
  refine closure_minimal ?_ isClosed_closure (h.dense_level L v)
  rintro w ⟨q,hle,hw⟩
  have := (h.setup L c).coherent
  let y : (lie q).stageHeight c := ⟨_, hsame q hw⟩
  have hle' : (lie q).stageHeight c ≤ (lie q).height :=
    by
      have g := h.stage_le (le_refl (lie q)) (Bool.le_true c)
      exact g
  have d := (lie q).D.sub.dense_hvec (h.setup L c).scalar c y
  have e := closure_subtype.mp d
  refine closure_subtype.mpr (closure_mono ?_ e)
  rintro _ ⟨_,⟨A,ha,rfl⟩,rfl⟩
  exact ⟨⟨_,h.mono hle (hle' ((lie q).D.sub.hvec B.heightScalar c A 1).property)⟩,
    ⟨q,hle,A,ha,rfl⟩, rfl⟩

theorem dense_unary (L : T.Level) (c : Bool)
    (hsame : ∀ q : LieQuotient T.K, (lie q).height ≤ (lie q).stageHeight c) :
    Dense {v : L.height | ∃ A : Diagram Unit (L.horiz c).R.B,
      (L.D.sub.scalar B.heightScalar c).Horizontal A ∧
      (L.D.sub.hvec B.heightScalar c A 1).val = v.val} := by
  apply (h.dense_lie_unary L c hsame).mono
  rintro v ⟨q,hle,A,ha,e⟩
  obtain ⟨A',ha',_,eq⟩ := (h.inclusion hle (le_refl c)).families ha
  exact ⟨A',ha',(eq _).symm.trans e⟩

attribute [local instance] InnerProductSpace.complexToReal
open scoped InnerProductSpace

/-- Approximation at a level by a unary family satisfying the action formula.
For completed families, `hsame` is trivial. For uncompleted families,
it asks for no change in height space on completion at Lie levels. -/
theorem efficient (L : T.Level) (c : Bool)
    (hsame : ∀ q : LieQuotient T.K, (lie q).height ≤ (lie q).stageHeight c)
    (v : L.height) {ε : ℝ} (he : 0 < ε) :
    ∃ (A : Diagram Unit (L.horiz c).R.B) (w : L.height),
      (L.D.sub.scalar B.heightScalar c).Horizontal A ∧
      B.heightScalar.vec (A.post (L.horiz c).realize.bundleAF) 1 = w.val ∧
      (gram A 1 1).re + ‖v‖ ^ 2 - 2 * ⟪v,w⟫_ℝ < ε := by
  obtain ⟨w,⟨A,ha,e⟩,g⟩ := Metric.mem_closure_iff.mp (h.dense_unary L c hsame v)
    (Real.sqrt (ε / 2)) (by positivity)
  have := (h.setup L c).coherent
  obtain ⟨A',ha',eq,f⟩ := (L.D.sub.isHeight (h.setup L c).scalar c).refine_unary
    (L.D.sub.scalar_valid (h.setup L c).scalar c) ha (half_pos he)
  change L.D.sub.hvec B.heightScalar c A' 1 = _ at eq
  refine ⟨A',w,ha',?_,?_⟩
  · exact (L.D.sub.coe_hvec _ _ ha' _).symm.trans ((congrArg Subtype.val eq).trans e)
  · have j : dist v w ^ 2 < ε / 2 := by
      rw [← Real.sq_sqrt (half_pos he).le]
      exact pow_lt_pow_left₀ g dist_nonneg (by decide)
    rw [dist_eq_norm, norm_sub_sq_real] at j
    change _ - ‖(L.D.sub.hvec B.heightScalar c A 1).val‖ ^ 2 < ε / 2 at f
    rw [e] at f
    change (gram A' 1 1).re - ‖w‖ ^ 2 < ε / 2 at f
    linarith

end HeightSetup
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
