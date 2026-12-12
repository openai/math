module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatRelaxation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatEulerLimit
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatStepScaling

/-!
# Applying minimizing movements to the field space
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u

section
variable
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
  {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
  {X : Type*} [MetricSpace X]
  {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} {f : k.Plane → X}

public lemma Euler.square {τ : ℝ} {x : ℕ → k.Plane → X} (e : Euler g B ρ f τ x) :
    ∀ n, Square g ρ (x n)
  | 0 => e.start
  | n+1 => (e.step n).square

public lemma Test.price (hf : Test g B ρ f) :
    ENNReal.ofReal (price g B ρ f) = relax g B ρ f :=
  ENNReal.ofReal_toReal hf.finite.ne

public lemma price_nonneg : 0 ≤ price g B ρ f := ENNReal.toReal_nonneg

variable [Space X]

structure Bridge (L : FieldSpace g ρ) (B : Form X) extends ConvexCost L.Q where
  mem ⦃f : k.Plane → X⦄ (hf : Square g ρ f) : L.pt hf ∈ dom ↔ Test g B ρ f
  value ⦃f : k.Plane → X⦄ (hf : Square g ρ f) : val (L.pt hf) = price g B ρ f
  test ⦃f : k.Plane → X⦄ (hf : Admissible g ρ f) : Test g B ρ f

lemma make (L : FieldSpace g ρ) (h : RelaxFacts g B ρ) :
    Nonempty (Bridge L B) := by
  choose r hr eq using L.surj
  let J x := relax g B ρ (r x)
  have val {f} (hf : Square g ρ f) : J (L.pt hf) = relax g B ρ f :=
    h.congr (hr _) hf (by rw [← L.dist_pt (hr _) hf,eq,dist_self])
  let d := {x | J x < ∞}
  let V x := (J x).toReal
  have pos x : 0 ≤ V x := ENNReal.toReal_nonneg
  have equiv {x v} (hv : 0 ≤ v) : x ∈ d ∧ V x ≤ v ↔ J x ≤ ENNReal.ofReal v := by
    change J x < ∞ ∧ _ ↔ _
    constructor
    · exact fun h => (ENNReal.le_ofReal_iff_toReal_le h.1.ne hv).mpr h.2
    · intro h
      have h' := h.trans_lt ENNReal.ofReal_lt_top
      exact ⟨h', (ENNReal.le_ofReal_iff_toReal_le h'.ne hv).mp h⟩
  have convex {x y} (hx : J x < ∞) (hy : J y < ∞) (t : I) :
      chord x y t ∈ d ∧ V (chord x y t) ≤ (1 - (t : ℝ)) * V x + t * V y := by
    have i := sub_nonneg.mpr t.2.2
    have j := t.2.1
    have m := mul_nonneg i (pos x)
    have n := mul_nonneg j (pos y)
    rw [equiv (add_nonneg m n), ENNReal.ofReal_add m n, ENNReal.ofReal_mul i, ENNReal.ofReal_mul j]
    unfold V
    rw [ENNReal.ofReal_toReal hx.ne,ENNReal.ofReal_toReal hy.ne]
    rw [← eq x,← eq y, L.chord_pt,val,val,val]
    exact h.convex (hr _) (hr _) t
  refine ⟨{
    dom := d
    val := V
    pos := pos
    convex := fun _ hx _ hy t => (convex hx hy t).1
    jensen := fun _ _ hx hy t => (convex hx hy t).2
    epi := ?_
    mem := ?_
    test := h.test
    value _ hf := congrArg ENNReal.toReal (val hf)
  }⟩
  · rw [← isSeqClosed_iff_isClosed]
    intro a b ha ht
    have nn n := (pos _).trans (ha n).2
    refine (equiv (ge_of_tendsto' ht.snd_nhds nn)).mpr ?_
    have hd : Tendsto (fun n => d₂ g p (r (a n).1) (r b.1)) atTop (𝓝 0) := by
      simp_rw [← fun n => L.dist_pt (hr (a n).1) (hr b.1),eq]
      exact tendsto_iff_dist_tendsto_zero.mp ht.fst_nhds
    exact (h.lower _ _ (fun _ => hr _) (hr _) hd).trans
      ((liminf_le_liminf (.of_forall fun n => (equiv (nn n)).mp (ha n))).trans_eq
        (ENNReal.tendsto_ofReal ht.snd_nhds).liminf_eq)
  · intro f hf
    change J _ < ∞ ↔ _
    rw [val]
    exact ⟨fun h => ⟨hf,h⟩,fun h => h.finite⟩

namespace Bridge
variable {L : FieldSpace g ρ} (M : Bridge L B) {y z : k.Plane → X} {τ : ℝ}

lemma point (hf : Test g B ρ f) : L.pt hf.toSquare ∈ M.dom := (M.mem _).mpr hf

lemma obj (hτ : 0 < τ) (hf : Square g ρ f) (hy : Test g B ρ y) :
    objective g B ρ f τ y =
      ENNReal.ofReal (M.toConvexCost.obj τ (L.pt hf) (L.pt hy.toSquare) / (2 * τ)) := by
  rw [objective, ConvexCost.obj, M.value,dist_comm,L.dist_pt,add_div,
    mul_div_cancel_left₀ _ (by positivity : 2 * τ ≠ 0), ENNReal.ofReal_add price_nonneg
      (by positivity), hy.price]

lemma win (hτ : 0 < τ) (hf : Square g ρ f) (hy : Square g ρ y)
    (e : L.pt hy = M.prox τ (L.pt hf)) : Win g B ρ f τ y := by
  obtain ⟨_,hr,-⟩ := hf.reference
  have yt := (M.mem hy).mp (by
    rw [e]
    exact (M.spec hτ ⟨_,M.point (M.test hr)⟩ _).1)
  have strong (z) (hz : Square g ρ z) :
      objective g B ρ f τ y + ENNReal.ofReal (d₂ g p y z ^ 2 / (2 * τ)) ≤
        objective g B ρ f τ z := by
    rcases eq_or_lt_of_le (le_top (a := relax g B ρ z)) with hz'|hz'
    · simp [objective,hz']
    rw [M.obj hτ hf yt,M.obj hτ hf ⟨hz,hz'⟩, ← ENNReal.ofReal_add
      (div_nonneg (M.obj_nonneg hτ.le _ _) (by positivity)) (by positivity),
      ← L.dist_pt hy hz,e, ← add_div]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (M.optimal hτ _ (M.point ⟨hz,hz'⟩)) (by positivity))
  refine ⟨yt,strong, fun {ε} he =>
    ⟨objective g B ρ f τ y + ENNReal.ofReal (ε ^ 2 / (2 * τ)), ?_, ?_⟩⟩
  · rw [M.obj hτ hf yt]
    exact ENNReal.lt_add_right ENNReal.ofReal_ne_top (by positivity)
  · intro z hz hl
    by_contra! h
    exact (strong z hz |>.trans_lt hl).not_ge (add_le_add le_rfl
      (ENNReal.ofReal_le_ofReal (by gcongr)))

lemma prox_iff (hτ : 0 < τ) (hf : Square g ρ f) (hy : Square g ρ y) :
    Prox g B ρ f τ y ↔ L.pt hy = M.prox τ (L.pt hf) := by
  constructor
  · intro hp
    obtain ⟨z,hz,e⟩ := L.surj (M.prox τ (L.pt hf))
    rw [← e]
    rw [← dist_eq_zero]
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε he => ?_) dist_nonneg
    rw [dist_comm,L.dist_pt]
    obtain ⟨_,h,sm⟩ := (M.win hτ hf hz e).small he
    exact (sm _ hy ((hp.min _ hz).trans_lt h)).le
  · exact fun eq => ⟨hy,fun z hz => le_self_add.trans ((M.win hτ hf hy eq).strong z hz)⟩

lemma euler (hτ : 0 < τ) (hf : Test g B ρ f)
    {x : ℕ → k.Plane → X} (hx : ∀ n, Square g ρ (x n)) :
    Euler g B ρ f τ x ↔ ∀ n, L.pt (hx n) = M.grid τ (L.pt hf.toSquare) n := by
  constructor
  · intro he n
    induction n with
    | zero => rw [ConvexCost.grid_zero,← dist_eq_zero,L.dist_pt]; exact he.init
    | succ n ih =>
      rw [ConvexCost.grid_succ,← ih]
      exact (M.prox_iff hτ (hx n) _).mp (he.step n)
  · intro he
    exact ⟨hx 0,(L.dist_pt _ hf.toSquare).symm.trans (dist_eq_zero.mpr (he 0)),
      fun n => (M.prox_iff hτ (hx n) (hx _)).mpr (by rw [he,he,ConvexCost.grid_succ])⟩

include M in
lemma iteration (hf : Test g B ρ f) (hτ : 0 < τ) : ∃ x, Euler g B ρ f τ x := by
  choose x hx he using fun n => L.surj (M.grid τ (L.pt hf.toSquare) n)
  exact ⟨x,(M.euler hτ hf hx).mpr he⟩

variable {F : ℝ → k.Plane → X}

lemma path_iff (hf : Test g B ρ f) (hF : ∀ t, 0 ≤ t → Square g ρ (F t)) :
    HeatPath g B ρ f F ↔ ∀ t, ∀ ht : 0 ≤ t, L.pt (hF t ht) = M.limit (L.pt hf.toSquare) t := by
  constructor
  · intro hp t ht
    refine tendsto_nhds_unique ?_ (M.tendsto (M.point hf) ht)
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [small_pos,hp.tendsto t hε] with τ hτ h
    obtain ⟨x,e⟩ := M.iteration hf hτ
    rw [← (M.euler hτ hf e.square).mp e, L.dist_pt]
    exact h e t ⟨ht,le_rfl⟩ _ (grid_estimates hτ ht).1
  · intro he
    refine ⟨hF,fun T ε hε => ?_⟩
    filter_upwards [small_pos, M.uniform (M.point hf) T hε] with τ hτ h x e t ht n hn
    rw [← L.dist_pt (e.square _) (hF t ht.1), (M.euler hτ hf e.square).mp e, he t ht.1]
    exact h t ht n hn

include M
lemma trace (hf : Test g B ρ f) (hp : HeatPath g B ρ f F) : HeatTrace g B ρ f F := by
  have eq := (M.path_iff hf hp.square).mp hp
  have val (t) (ht : 0 ≤ t) : price g B ρ (F t) = M.val (M.limit (L.pt hf.toSquare) t) := by
    rw [← eq t ht,M.value]
  have v {s t} (hs : 0 ≤ s) (hst : s ≤ t) : EqOn (fun r => price g B ρ (F r))
      (fun r => M.val (M.limit (L.pt hf.toSquare) r)) (uIcc s t) := by
    rw [uIcc_of_le hst]; exact fun _ hr => val _ (hs.trans hr.1)
  have x := M.point hf
  exact {
    start := by rw [← L.dist_pt (hp.square le_rfl) hf.toSquare, eq _ le_rfl, M.zero x, dist_self]
    test t ht := (M.mem (hp.square ht)).mp (by rw [eq t ht]; exact M.limit_mem x ht)
    continuous t ht := by
      refine (tendsto_iff_dist_tendsto_zero.mp (M.continuous x t ht)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [← eq t ht, ← eq s hs,L.dist_pt]
    antitone s hs t ht hst := by
      dsimp only
      rw [val t ht,val s hs]
      exact M.antitone x hs ht hst
    integral s t hs hst := (M.integral x hs hst).congr
      ((v hs hst).symm.mono uIoc_subset_uIcc)
    evi G hG s t hs hst := by
      have ht := hs.trans hst
      rw [intervalIntegral.integral_congr (v hs hst),
        ← L.dist_pt (hp.square ht) hG.toSquare, ← L.dist_pt (hp.square hs) hG.toSquare,
        eq t ht, eq s hs, ← M.value hG.toSquare]
      exact M.evi x hs hst (M.point hG)
  }

lemma winches (hf : Square g ρ f) (hτ : 0 < τ) : StepScaling g B ρ f τ where
  step := by
    obtain ⟨z,hz,e⟩ := L.surj (M.prox τ (L.pt hf))
    refine ⟨z, (M.prox_iff hτ hf hz).mpr e, fun y hy => ?_⟩
    have eq := (M.prox_iff hτ hf hy.square).mp hy
    exact ⟨M.win hτ hf _ eq, by rw [← L.dist_pt hy.square hz,eq,e,dist_self]⟩
  grid ht _ hx := by
    have hg := (M.euler hτ ht hx.square).mp hx
    refine ⟨fun n => ?_, fun i j hij => ?_, fun i => ?_⟩
    · rw [← M.mem (hx.square _),hg]
      exact M.toConvexCost.mem hτ (M.point ht) n
    · dsimp only
      rw [← M.value (hx.square i),← M.value (hx.square j),hg,hg]
      exact M.anti hτ (M.point ht) hij
    · rw [← L.dist_pt (hx.square i) hf, hg, ← M.value hf]
      have h := M.pos (L.pt hf)
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow (2 * _)]
      exact M.displacement hτ (M.point ht) i

lemma facts (hf : Test g B ρ f) : VariationalFacts g B ρ f where
  step τ hτ := by
    obtain ⟨z,hz,k⟩ := (M.winches hf.toSquare hτ).step
    exact ⟨z,hz, fun y hy => ⟨(k y hy).1.test,(k y hy).2⟩⟩
  iteration _ := M.iteration hf
  exists_limit := by
    choose F hF eq using fun t => L.surj (M.limit (L.pt hf.toSquare) t)
    exact ⟨F,(M.path_iff hf (fun t _ => hF t)).mpr (fun t _ => eq t)⟩
  trace _ := M.trace hf
  unique _ _ hp hq t ht := by
    rw [← L.dist_pt (hp.square ht) (hq.square ht), (M.path_iff hf _).mp hp t ht,
      (M.path_iff hf _).mp hq t ht, dist_self]

end Bridge
end

public theorem Variational.of_prerequisites [Harbor] [Fields.{u}] [Relaxation.{u}] :
    Variational.{u} where
  grid _ _ := grid_estimates
  facts hr _ hf := by
    obtain ⟨M⟩ := make (Fields.space _ hr.coast).some (Relaxation.facts hr)
    exact M.facts hf

public theorem CalibrationLaws.of_prerequisites [Harbor] [Fields.{u}] [Relaxation.{u}] :
    CalibrationLaws.{u} where
  facts hr _ hf _ hτ := by
    obtain ⟨M⟩ := make (Fields.space _ hr.coast).some (Relaxation.facts hr)
    exact M.winches hf hτ

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
