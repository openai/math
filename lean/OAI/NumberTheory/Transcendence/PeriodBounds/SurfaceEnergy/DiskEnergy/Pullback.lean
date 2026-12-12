module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.BoundaryEnergy

/-!
# Transformations and pullback

The Charge assembly step (*Arithmetic estimates* §C). Pullback mechanism:
transform boundary flux with a weight per hole; weights sum
fiberwise to a constant. Exact N-sheeted pullback as an application.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

variable {ι κ : Type} {P : ι → Port S} {Q : κ → Port T}

theorem flux.twist {X : Type*} [MetricSpace X] [Space X] {g : S → X → X}
    (hl : IsLocallyConstant g) {p : Port S} (hp : p.sound) (f : S → X) (x y : X) :
    flux (fun z => g z (f z)) p x y = flux (g p.center ∘ f) p x y := by
  refine flux.congr (fun z => ?_) x y
  filter_upwards [hp.buffer_sound.filter_mono nhdsWithin_le_nhds] with s hs
  exact congrFun (hl.apply_eq_of_isPreconnected hs.preconnected (p.read_mem s z)
    (p.add s).center_mem_disk) _

variable {X : Type*} [MetricSpace X] [WSpace X] [Space X]

section

variable [IsSurface S] [CompactSpace S] [Finite ι] [Nonempty X] [PureSpace X]

theorem fee_twist [DiskSpace X] (hp : Legal P)
    {g : S → X → X} (hl : IsLocallyConstant g) (hw : ∀ x, WMap (g x))
    (hi : ∀ x, Isometry (g x)) :
    (fun a : ι → X => fee P (fun i => g (P i).center (a i))) = fee P := by
  have h := hp.rates X
  refine Rate.eq_fee ⟨?_, ?_⟩ h.solve
  · intro x
    refine le_antisymm ?_ (h.nonneg _)
    have e := h.support ((filled_const x).twist hp hl hw) (fun _ => x)
    simp_rw [fun i => flux.twist hl (hp.sound i) (fun _ => x), Function.comp_def] at e
    simpa [h.const] using e
  · intro a b f hf
    simp_rw [fun x => (hi x).map_chord]
    have k := h.value _ (fun i => g (P i).center (b i)) (hf.twist hp hl hw)
    simp_rw [fun i => flux.twist hl (hp.sound i) f] at k
    rw [tsum_congr (fun i => flux.map (hi (P i).center) f (P i) (a i) (b i))] at k
    exact k

end

/-- EmbeddingLaw transformation. -/
def Pipes (X : Type*) [MetricSpace X] [WSpace X] [Space X]
    (Q : κ → Port T) (P : ι → Port S) (k : κ → ι) (w : κ → ℝ) : Prop :=
  ∀ {a : ι → X} {f : S → X}, Filled P a f →
    ∃ g, Filled Q (a ∘ k) g ∧ ∀ j y,
      flux g (Q j) (a (k j)) y = w j * flux f (P (k j)) (a (k j)) y

theorem Reads.pipes [DiskSpace X] [IsSurface S]
    {p : T → S} {k : κ → ι} (h : Reads Q P p k) :
    Pipes X Q P k (fun _ => 1) := by
  intro a f hf
  refine ⟨f ∘ p, ⟨hf.continuous.comp
    (continuous_iff_continuousAt.mpr fun x => (h.hol x).continuousAt),
    fun j _ hx => hf.eq _ (h.disk j hx),
    hf.weakHarmonic.comp_hol (fun x _ => h.hol x) h.ocean⟩, ?_⟩
  intro j y
  rw [one_mul]
  apply flux.congr
  exact fun z => (h.read j z).mono fun _ he => congrArg f he

theorem by_unit_track {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : f 0 = g 0)
    (hd : ∀ t ∈ Ico (0:ℝ) 1, ∃ d,
      HasDerivWithinAt f d (Ici t) t ∧ HasDerivWithinAt g d (Ici t) t) :
    f 1 = g 1 := by
  choose! d hf' hg' using hd
  exact eq_of_has_deriv_right_eq hf' hg' hf.continuousOn hg.continuousOn he
    1 (right_mem_Icc.mpr zero_le_one)

theorem tsum_over_weight [Finite κ] [Finite ι] {k : κ → ι} {w : κ → ℝ} {d : ℝ}
    (hw : ∀ i, (∑' j : {j // k j = i}, w j) = d) (f : ι → ℝ) :
    (∑' j, w j * f (k j)) = d * ∑' i, f i := by
  classical
  let := Fintype.ofFinite κ
  let := Fintype.ofFinite ι
  rw [tsum_fintype, ← Fintype.sum_fiberwise k, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hw i, tsum_fintype, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [j.prop]

theorem tsum_weight_one [Finite κ] {k : κ → ι} {d : ℕ}
    (hd : ∀ i, {j | k j = i}.ncard = d) (i : ι) :
    (∑' _j : {j // k j = i}, (1:ℝ)) = d := by
  change (∑' _j : ({j | k j = i} : Set κ), (1:ℝ)) = d
  let := Fintype.ofFinite ({j | k j = i} : Set κ)
  rw [← hd i, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, tsum_fintype]
  simp

variable [IsSurface S] [CompactSpace S] [Finite ι] [IsSurface T] [CompactSpace T] [Finite κ]
  [CompleteSpace X] [DiskSpace X] [PureSpace X] [Nonempty X] [MeromorphicJets.ImmersionExistence]

theorem Legal.pull_by_rate (hp : Legal P) {H : (ι → X) → ℝ} (hc : Continuous H)
    (h0 : ∀ x, H (fun _ => x) = 0)
    {d : ℝ} (a : ι → X)
    (hd : ∀ b t, t ∈ Ico (0:ℝ) 1 → ∀ f, Filled P (slide b a t) f →
      HasDerivWithinAt (fun s => H (slide b a s))
        (-(d * ∑' i, flux f (P i) (slide b a t i) (a i)) / (1-t)) (Ici t) t) :
    H a = d * fee P a := by
  have r := hp.rates X
  obtain ⟨x⟩ := ‹Nonempty X›
  let b : ι → X := fun _ => x
  rw [← slide_one b a]
  refine by_unit_track (hc.comp (continuous_slide b a))
    (continuous_const.mul ((r.continuous hp).comp (continuous_slide b a)))
    (by simp [b, r.const, h0]) (fun t ht => ?_)
  obtain ⟨f,hf⟩ := r.solve (slide b a t)
  refine ⟨_, hd b t ht f hf, ?_⟩
  rw [← mul_neg, mul_div_assoc]
  exact (r.right b a ht hf).const_mul _

omit [Finite ι] in
theorem Legal.cont_comp (hq : Legal Q) (k : κ → ι) :
    Continuous (fun a : ι → X => fee Q (a ∘ k)) :=
  ((hq.rates X).continuous hq).comp (continuous_pi fun _ => continuous_apply _)

omit [IsSurface S] [CompactSpace S] [Finite ι] [CompleteSpace X] [DiskSpace X]
    [MeromorphicJets.ImmersionExistence] in
theorem Pipes.der {k : κ → ι} {w : κ → ℝ} (h : Pipes X Q P k w)
    (hq : Legal Q) {a b : ι → X} {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1)
    {f : S → X} (hf : Filled P (slide a b t) f) :
    HasDerivWithinAt (fun s => fee Q (slide a b s ∘ k))
      (-(∑' j, w j * flux f (P (k j)) (slide a b t (k j)) (b (k j))) / (1-t)) (Ici t) t := by
  obtain ⟨g,hg,e⟩ := h hf
  rw [← tsum_congr (fun j => e j (b (k j)))]
  exact (hq.rates X).right (a ∘ k) (b ∘ k) ht hg

theorem Pipes.pull {k : κ → ι} {w : κ → ℝ} (h : Pipes X Q P k w)
    (hp : Legal P) (hq : Legal Q)
    {d : ℝ} (hd : ∀ i, (∑' j : {j // k j = i}, w j) = d) (a : ι → X) :
    fee Q (a ∘ k) = d * fee P a := by
  refine hp.pull_by_rate (hq.cont_comp k) (fun x => (hq.rates X).const x) _ ?_
  intro b t ht f hf
  rw [← tsum_over_weight hd]
  exact h.der hq ht hf

theorem Pipes.pull_sum (hp : Legal P)
    {L : Type} [Finite L] {T : L → Type}
    [∀ l, TopologicalSpace (T l)] [∀ l, ChartedSpace ℂ (T l)]
    [∀ l, IsSurface (T l)] [∀ l, CompactSpace (T l)]
    {κ : L → Type} [∀ l, Finite (κ l)] {Q : ∀ l, κ l → Port (T l)} (hq : ∀ l, Legal (Q l))
    {k : ∀ l, κ l → ι} {w : Sigma κ → ℝ}
    (h : ∀ l, Pipes X (Q l) P (k l) (fun j => w ⟨l,j⟩))
    {d : ℝ} (hd : ∀ i, (∑' j : {j : Sigma κ // k j.1 j.2 = i}, w j) = d) (a : ι → X) :
    (∑' l, fee (Q l) (a ∘ k l)) = d * fee P a := by
  let := Fintype.ofFinite L
  let (l : L) := Fintype.ofFinite (κ l)
  rw [tsum_fintype]
  have hc : Continuous (fun b : ι → X => ∑ l, fee (Q l) (b ∘ k l)) :=
    continuous_finsetSum _ (fun l _ => (hq l).cont_comp (k l))
  refine hp.pull_by_rate hc
    (fun x => Finset.sum_eq_zero fun l _ => ((hq l).rates X).const x) _ ?_
  intro b t ht f hf
  rw [← tsum_over_weight hd, tsum_fintype, Fintype.sum_sigma,
    ← Finset.sum_neg_distrib, Finset.sum_div]
  apply HasDerivWithinAt.fun_sum
  intro l _
  simpa only [tsum_fintype] using Pipes.der (h l) (hq l) ht hf

theorem Reads.pull {p : T → S} {k : κ → ι} (h : Reads Q P p k)
    (hp : Legal P) (hq : Legal Q)
    {d : ℕ} (hd : ∀ i, {j | k j = i}.ncard = d) (a : ι → X) :
    fee Q (a ∘ k) = d * fee P a :=
  Pipes.pull h.pipes hp hq (tsum_weight_one hd) a

theorem fee_reindex (hp : Legal P) (e : κ ≃ ι) (a : ι → X) :
    fee (P ∘ e) (a ∘ e) = fee P a := by
  have h : Reads (P ∘ e) P id e := by
    refine ⟨fun _ => contMDiffAt_id, fun x hx => mem_ocean.mpr fun i => ?_,
      fun _ => mapsTo_id _, fun _ _ => .of_forall (fun _ => rfl)⟩
    obtain ⟨j,rfl⟩ := e.surjective i
    exact mem_ocean.mp hx j
  have hd (i) : {j | e j = i}.ncard = 1 := by
    rw [show {j | e j = i} = {e.symm i} by ext; exact (e.eq_symm_apply).symm,
      ncard_singleton]
  simpa using h.pull hp (hp.comp e.injective) hd a

variable (X)
theorem Legal.prices (hp : Legal P) : Prices P X where
  const := (hp.rates X).const
  nonneg := (hp.rates X).nonneg
  twist a _ hl hw hi := congrFun (fee_twist hp hl hw hi) a
  convex := (hp.rates X).chord
  continuous := (hp.rates X).continuous hp
  levels := hp.levels
  psh := (hp.rates X).psh hp
  lip := (hp.rates X).lip hp
  rate := (hp.rates X).right
  compare hq :=
    (hp.rates X).compare (hq.rates X).toRate
      ((hp.rates X).cont (hp.rates X).solve _ _)
      ((hq.rates X).cont (hq.rates X).solve _ _)
  reindex a _ _ e := fee_reindex hp e a
  pull hq _ _ h := h.pull hp hq
  pull_sum hq _ _ h _ hd :=
    Pipes.pull_sum (w := fun _ => 1) hp hq (fun l => (h l).pipes) (tsum_weight_one hd)

theorem Charge.of_prerequisites.{u} : Charge.{u} where
  for_fee hp X := by intros; exact hp.prices X
  unique hp := by intros; rename_i J h; exact h.eq_fee (fun a => ⟨_,hp.filled a⟩)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
