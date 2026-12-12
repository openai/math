module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Gluing.CuspGeometry
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspCorrection
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceCosts
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.DiskInsertion
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Trivialization


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyGluing

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal UpperHalfPlane Real

universe u

open FieldRecovery

open Function.Periodic
open UpperHalfPlane (ofComplex ofComplex_apply)
open scoped MatrixGroups unitInterval

variable {R : LevelThreeModel} {r : Roof R.p} {s : LevelThreeCuspData R r} {D : Type}
  {X : Type u} [MetricSpace X] [Space X] [WSpace X]
  {gate : ℍ → X ≃ᵢ X} {P : D → X} {H A A' B : ℝ}
  (m : CuspCorrectionData s gate P H A A' B) (d : D)

omit [Space X] in
/-- To check liquidity on a patch in tile coordinates. -/
lemma liquid_via_tile [DiskSpace X]
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
    {f : T → X} (t : Tile T) {U : Set T} (sub : U ⊆ t.target)
    (h : WHolo (f ∘ t) (t.source ∩ t ⁻¹' U)) :
    WeakHarmonic f U := by
  have hmaps : MapsTo t.symm U (t.source ∩ t ⁻¹' U) := fun y hy ↦
    ⟨t.map_target (sub hy), show t _ ∈ U by rwa [t.right_inv (sub hy)]⟩
  exact ((weakHarmonic_iff_wHolo.mpr h).comp_hol
    (fun _ hy ↦ t.hol_symm (sub hy)) hmaps).congr (fun y hy ↦
      congrArg f (t.right_inv (sub hy)).symm)

def hinge (_m : CuspCorrectionData s gate P H A A' B) (x : r.cap.X) :=
  gate (Function.invFun (base r) x)

lemma hinge_base (τ : ℍ) : hinge m (base r τ) = gate τ :=
  m.gate_inv _ _ (r.cap.embed.injective (Function.invFun_eq (f := base r) ⟨τ,rfl⟩))

lemma hinge_wind (z : ℂ) : hinge m (wind r z) = gate (ofComplex z) :=
  hinge_base m _

structure Socket (b : ℝ) (f k : r.cap.X → X) : Prop where
  in_hold : Hold f
  out_hold : Hold k
  mem : ∀ x, f x ∈ m.K d
  turns : ∀ x ∈ ridge r b, hinge m x (f x) = k x

section
variable [Triad] [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]

theorem swap [Score.{u,u}] {a b : ℝ} (ha : 1 ≤ a) (hab : a < b)
    {f k f' k' : r.cap.X → X}
    (h : Socket m d b f k) (h' : Socket m d b f' k')
    (in_eq : EqOn f f' (ridge r a)ᶜ) (out_eq : EqOn k k' (ridge r a)ᶜ) :
    cost k' + cost f = cost k + cost f' := by
  refine Score.rule (Crew.bot r.cap.X)
    ⟨⟨h.in_hold,h'.in_hold,h.out_hold,h'.out_hold⟩, ridge r a,
      (ridge_closed s ha).isCompact, in_eq, out_eq, ?_⟩
  intro x hx
  have hn := ridge_nhds s ha hab hx
  obtain ⟨τ, -, ex⟩ := hx
  obtain ⟨t,ht,et⟩ := wind_tile r (high_coe τ)
  have ex' := (et ht).trans ((wind_coe _).trans ex)
  obtain ⟨U,hU,K,α,ha,reg⟩ := m.regular τ τ.im_pos
  have tx : x ∈ t.target := ex' ▸ t.map_source ht
  have rev : t.symm x = τ := ex' ▸ t.left_inv ht
  obtain ⟨V,sub,hv,xv⟩ := _root_.mem_nhds_iff.mp (inter_mem hn
    (inter_mem (t.open_target.mem_nhds tx) (t.continuousAt_symm tx
      (show U ∩ high ∈ 𝓝 (t.symm x) from
        rev.symm ▸ inter_mem hU (high_open.mem_nhds (high_coe τ))))))
  have target : V ⊆ t.target := fun _ hy ↦ (sub hy).2.1
  have small {z} (hz : z ∈ t.source) (hz' : t z ∈ V) : z ∈ U ∩ high := by
    rw [← t.left_inv hz]
    exact (sub hz').2.2
  have gatez {z} (hz : z ∈ t.source) : hinge m (t z) = gate (ofComplex z) := by
    rw [et hz, hinge_wind]
  refine ⟨V, fun y ↦ hinge m y, xv, hv,
    fun y hy ↦ ⟨(hinge m y).isometry, m.gate_w _,
      h.turns _ (sub hy).1, h'.turns _ (sub hy).1⟩,
    ?_, t,target,K,α,ha,?_⟩
  · intro ι _ P hp loaded _ u trial
    obtain ⟨j,hu⟩ := trial
    have inside (y) : u y ∈ m.K d := by
      apply hu.mem hp (m.closed d)
        (fun _ hi _ hj ↦ m.convex d _ hi _ hj) (m.stable d)
        (fun _ ↦ m.convex d _ (h.mem _) _ (h'.mem _) j)
      rw [loaded.bay]
      trivial
    have op := hv.inter hp.isOpen_ocean
    apply liquid_via_tile t (inter_subset_left.trans target)
    refine (m.action d _
      (t.isOpen_inter_preimage op)
      (fun z hz ↦ (small hz.1 hz.2.1).2) (u ∘ t)
      ((hu.weakHarmonic.mono inter_subset_right) t) (fun _ _ ↦ inside _)).congr ?_
    intro z hz
    simp [gatez hz.1]
  · intro y hy
    have my : y ∈ m.K d := by
      rcases hy with (⟨w,-,rfl⟩|⟨w,-,rfl⟩)
      · exact h.mem w
      · exact h'.mem w
    intro z hz w hw
    dsimp only
    rw [gatez hz.1, gatez hw.1]
    exact reg d y my _ (small hz.1 hz.2).1 _ (small hw.1 hw.2).1

end

variable {f k : D → r.cap.X → X}

private lemma gate_hold (hf : EvenLip f) (hm : ∀ d x, f d x ∈ m.K d)
    (τ : ℍ)
    (eq : ∀ᶠ y in 𝓝 (base r τ), ∀ d, k d y = hinge m y (f d y)) :
    ∃ U ∈ 𝓝 (τ : ℂ), ∃ K α : ℝ≥0, 0 < α ∧
      ∀ d, HolderOnWith K α (k d ∘ wind r) U := by
  let z : ℂ := τ
  have ht := wind_tile r (high_coe τ)
  obtain ⟨T, hT, L, hl⟩ := hf.at_tile ht
  obtain ⟨t, hz, he⟩ := ht
  have cont : Tendsto (wind r) (𝓝 z) (𝓝 (base r τ)) := by
    rw [← wind_coe τ, ← he hz]
    exact (t.continuousAt hz).congr'
      ((t.open_source.eventually_mem hz).mono (fun _ hw ↦ he hw))
  obtain ⟨V,hV,K,α,ha,hk⟩ := m.regular τ τ.im_pos
  let U := T ∩ V ∩ (wind r) ⁻¹' {y | ∀ d, k d y = hinge m y (f d y)} ∩ ball z (1/2)
  have hU : U ∈ 𝓝 z := inter_mem (inter_mem (inter_mem hT hV) (cont eq))
    (ball_mem_nhds _ (by norm_num))
  have diam (x) (hx : x ∈ U) (y) (hy : y ∈ U) : edist x y ≤ ↑(1 : ℝ≥0) := by
    have hxy : dist x y ≤ 1 := by
      linarith [mem_ball.mp hx.2, mem_ball.mp hy.2, dist_triangle_right x y z]
    simpa [edist_dist] using ENNReal.ofReal_le_ofReal hxy
  let β := min 1 α
  refine ⟨U, hU, L + K, β, lt_min one_pos ha, fun d x hx y hy ↦ ?_⟩
  have low : HolderOnWith L β (f d ∘ wind r) U := by
    simpa using (((hl d).holderOnWith).mono
      (show U ⊆ T from fun _ h ↦ h.1.1.1)).of_le diam (show β ≤ 1 from min_le_left ..)
  have high : HolderOnWith K β (fun z ↦ gate (ofComplex z) (f d (wind r y))) U := by
    simpa using ((hk d _ (hm d (wind r y))).mono
      (show U ⊆ V from fun _ h ↦ h.1.1.2)).of_le diam (show β ≤ α from min_le_right ..)
  rw [Function.comp_apply, Function.comp_apply, hx.1.2 d, hy.1.2 d, hinge_wind, hinge_wind,
    ENNReal.coe_add, add_mul]
  refine (edist_triangle _ _ _).trans (add_le_add ?_ (high _ hx _ hy))
  rw [IsometryEquiv.edist_eq]
  exact low _ hx _ hy

lemma gate_glue [Triad] {ref : D → r.cap.X → X} {a b : ℝ}
    (ha : 1 ≤ a) (hab : a < b)
    (hf : EvenLip f) (hm : ∀ d x, f d x ∈ m.K d)
    (href : EvenLip ref)
    (hin : ∀ x ∈ ridge r b, ∀ d, k d x = hinge m x (f d x))
    (hout : ∀ x, x ∉ ridge r a → ∀ d, k d x = ref d x) : EvenHold k := by
  apply EvenHold.cover
  intro x
  by_cases hx : x ∈ ridge r a
  · have hn := ridge_nhds s ha hab hx
    obtain ⟨τ,-,rfl⟩ := hx
    exact ⟨wind r, τ, wind_coe _, wind_tile r (high_coe τ),
      gate_hold m hf hm τ (mem_of_superset hn (fun y hy ↦ hin y hy))⟩
  obtain ⟨t, ht, rfl⟩ := Tile.exists_center x
  obtain ⟨U,hU,L,hl⟩ := href t 0 ht
  refine ⟨t,0,rfl,.of_tile _ ht,_,
    inter_mem hU (t.continuousAt ht ((ridge_closed s ha).isOpen_compl.mem_nhds hx)),
    L,1,one_pos, fun d ↦ LipschitzOnWith.holderOnWith ?_⟩
  exact on_congr ((hl d).mono inter_subset_left) (fun _ hz ↦ hout _ hz.2 d)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyGluing
