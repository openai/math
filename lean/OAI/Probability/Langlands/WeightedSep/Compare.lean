module

public import OAI.Probability.Langlands.WeightedSep.Costs
import OAI.Probability.Langlands.WeightedSep.Weak
import OAI.NumberTheory.Langlands.Score.NormalizedD1
import OAI.NumberTheory.Langlands.ScoreClip
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Comparing normal slots

Clip standardized base panel X. To estimate displacement, compare
to clipped Z = √j/(j+t) times the total (more precisely: the sum of
the two tiles, which is close to the total). Z itself moves little;
its positive cut also moves little as it has little mass near zero.

We only use weak proximity to model laws, not convergence of moments.
-/

noncomputable section

namespace OAI.Probability.Langlands.WeightedSep

open NumberTheory.Langlands

open MeasureTheory Real Set Score Filter _root_.Topology Separation
open scoped symmDiff

section

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

def trim (X : Score L) := X.clip (-20) 20

theorem trim_range (X : Score L) : (trim X).InRange (-20) 20 :=
  inRange_clip X (by norm_num)

theorem trim_gt (X : Score L) : (trim X).gt 0 = X.gt 0 := by
  rw [trim, gt_clip]
  norm_num

theorem trim_map {M : Type*} [CompleteLattice M] [Ranked M] [CutOK M]
    (f : RankHom L M) (X : Score L) :
    trim (f.mapScore X) = f.mapScore (trim X) := by
  erw [trim, trim, clip_eq_map, clip_eq_map, RankHom.mapScore_map]

variable {X Y U V : Score L} {f g : ℝ × ℝ → ℝ}

theorem realizes_trim (hu : (X.pairGrid Y).Realizes U f) :
    (X.pairGrid Y).Realizes (trim U) (fun p => clip (f p)) := by
  have e : clip = fun x => max (min x 20) (-20) := by
    funext x
    unfold clip
    grind
  rw [e, trim, clip_eq_map]
  exact hu.map ..

/-- Reading costs on a two-score grid. -/
theorem read_score (hu : (X.pairGrid Y).Realizes U f) (hv : (X.pairGrid Y).Realizes V g) :
    (trim U).nd2 (trim V) ^ 2 = ∫ p, (clip (f p) - clip (g p))^2 ∂X.npairLaw Y := by
  have h := npairLaw_of_pair (realizes_trim hu) (realizes_trim hv)
  rw [nd2_sq_eq_integral, ← h.map_eq,
    integral_map h.measurable.aemeasurable (by fun_prop)]

theorem read_bit (hu : (X.pairGrid Y).Realizes U f) (hv : (X.pairGrid Y).Realizes V g) :
    (view .bit (trim U)).nd2 (view .bit (trim V)) ^ 2 =
      (X.npairLaw Y).real {p | ¬ (0 < f p ↔ 0 < g p)} := by
  have e : {p | 0 < f p} ∆ {p | 0 < g p} = {p | ¬ (0 < f p ↔ 0 < g p)} := by
    ext; simp only [Set.mem_symmDiff, mem_ofPred]; tauto
  rw [bit_cost, trim_gt, trim_gt, nrdist, ← hu.cut_gt, ← hv.cut_gt,
    Grid.rdist_cut _ (hu.event_gt _) (hv.event_gt _), npairLaw_real, e, law_pairGrid]

theorem read_score_mass (X Y : Score L) :
    mass .score (trim X) = ∫ p, clip p.1 ^ 2 ∂X.npairLaw Y := by
  have h := nlaw_of_pair (realizes_trim (X.realizes_fst Y))
  rw [mass, view, nd2_zero_sq, npair_self_eq_integral, ← h.map_eq,
    integral_map h.measurable.aemeasurable (by fun_prop)]

theorem read_bit_mass (X Y : Score L) :
    mass .bit (trim X) = (X.npairLaw Y).real {p | 0 < p.1} := by
  rw [mass_bit, trim_gt, ← nlaw_real_Ioi]
  exact ((X.fst_nlaw Y).measureReal_preimage measurableSet_Ioi.nullMeasurableSet).symm

/-- Threshold displacement controlled by margin and displacement. -/
theorem margin_bound (hx : X.L2) (hy : Y.L2) {d : ℝ} (hd : 0 < d) :
    (view .bit (trim X)).nd2 (view .bit (trim Y)) ^ 2 ≤
      X.nlaw.real {x | |x| ≤ d} + X.nd2 Y ^ 2 / d^2 := by
  rw [read_bit (X.realizes_fst Y) (X.realizes_snd Y)]
  have h : {p : ℝ × ℝ | ¬ (0 < p.1 ↔ 0 < p.2)} ⊆
      Prod.fst ⁻¹' {x | |x| ≤ d} ∪ {p | d^2 ≤ (p.1-p.2)^2} := by
    rintro ⟨x,y⟩
    simp only [mem_ofPred, mem_union, mem_preimage, sq_le_sq, abs_of_pos hd]
    grind
  refine (measureReal_mono h).trans ((measureReal_union_le ..).trans (add_le_add ?_ ?_))
  · exact ((X.fst_nlaw Y).measureReal_preimage
      (measurableSet_le (by fun_prop) (by fun_prop)).nullMeasurableSet).le
  · rw [le_div_iff₀ (by positivity), mul_comm, nd2_sq_eq_integral]
    apply mul_meas_ge_le_integral_of_nonneg (.of_forall (fun _ => sq_nonneg _))
    change Integrable _ (ENNReal.ofReal ((rk (⊤ : L))⁻¹) • X.pairLaw Y)
    rw [← law_pairGrid]
    exact (((X.realizes_fst Y).memLp hx).sub
      ((X.realizes_snd Y).memLp hy)).integrable_sq.smul_measure ENNReal.ofReal_ne_top

/-- Standardization. -/
def unit (n : ℕ) (X : Score L) := X.scale (√n)⁻¹

theorem law_unit (j t : ℕ) (X Y : Score L) :
    (unit j X).npairLaw (unit t Y) = (X.npairLaw Y).map (standardize j t) :=
  (npairLaw_of_pair ((X.realizes_fst Y).scale (show 0 ≤ (√j)⁻¹ by positivity))
    ((X.realizes_snd Y).scale (show 0 ≤ (√t)⁻¹ by positivity))).map_eq.symm

variable {j t : ℕ}

theorem undo_unit (hj : 0 < j) (X : Score L) : (unit j X).scale √j = X := by
  rw [unit, scale_scale _ (by positivity) (by positivity),
    mul_inv_cancel₀ (by positivity), scale_one]

def factor (j t : ℕ) := (√j)⁻¹ / (1 + (t : ℝ)/j)

theorem factor_bounds (hj : 0 < j) (t : ℕ) : factor j t ∈ Icc 0 1 := by
  have h : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  unfold factor
  exact ⟨by positivity, (div_le_one (by positivity)).mpr
    ((inv_le_one_of_one_le₀ (one_le_sqrt.mpr h)).trans (le_add_of_nonneg_right (by positivity)))⟩

theorem realizes_mark (hj : 0 < j) (ht : 0 < t) (X Y : Score L) :
    ((unit j X).pairGrid (unit t Y)).Realizes ((X+Y).scale (factor j t))
      (landmark (√((t : ℝ)/j))) := by
  have h := ((unit j X).realizes_fst (unit t Y)).scale (sqrt_nonneg j)
  have k := ((unit j X).realizes_snd (unit t Y)).scale (sqrt_nonneg t)
  rw [undo_unit hj] at h
  rw [undo_unit ht] at k
  convert (h.add k).scale (factor_bounds hj t).1 using 1
  ext p
  rw [landmark, sq_sqrt (by positivity), sqrt_div (by positivity), factor]
  field_simp

end

variable {ε η δ d : ℝ}
  {C : Ac} [Abel C] [Measured C] [LengthComplete C] {E : C}
  {I J K : Type} [Finite I] [Finite J] [Finite K]

theorem tile_trim_unit (F : Panel I E) (e : J ≃ K × I) (j : ℕ) :
    trim (unit j (F.tile e)) = (trim (unit j F)).tile e := by
  unfold unit
  rw [← tile_scale]
  exact trim_map _ _

/-- Statistics for two tiles imply base quality. -/
theorem quality [Nonempty I] (F : Panel I E) (e : J ≃ I × I)
    (he : 0 < len C E) (hε : 0 < ε)
    (h : BaseStats ((F.tile e).npairLaw (F.tile (e.trans (Equiv.prodComm I I)))) ε) :
    Good ε (trim F) := by
  let X := F.tile e
  let Y := F.tile (e.trans (Equiv.prodComm I I))
  have v (m : Mode) (k : J ≃ I × I) :
      (view m (trim F)).tile k = view m (trim (F.tile k)) := by
    rw [← view_tile, tile, tile, trim_map]
  have mon (m) : mass m (trim F) = mass m (trim X) := by
    unfold X mass
    rw [← nd2_tile _ _ e, tile_zero, v]
  refine ⟨he, trim_range F, ?_, ?_, ?_⟩
  · rw [mon, read_score_mass X Y]
    exact h.score
  · rw [mon, read_bit_mass X Y]
    exact h.bit
  · intro m
    rw [switch, ← nd2_reindex _ _ e.symm, ← tile_eq, reindex_tile, v, v]
    change _ ≤ (view m (trim X)).nd2 (view m (trim Y)) ^ 2
    cases m
    · rw [view, view, read_score (X.realizes_fst Y) (X.realizes_snd Y)]
      exact (sub_le_self _ hε.le).trans h.score_exchange
    · rw [read_bit (X.realizes_fst Y) (X.realizes_snd Y)]
      exact h.bit_exchange

variable [QLinear C]

/-- Triangle estimate at both resolutions. -/
theorem bit_triangle_move (X Z : Panel I E) (g : MatIso I I) :
    (view .bit X).moved2 g ^ 2 ≤
      2 * (view .bit X).nd2 (view .bit Z) ^ 2 + (view .bit Z).moved2 g ^ 2 := by
  have h := bit_triangle X Z (g.act X)
  have k := bit_triangle Z (g.act Z) (g.act X)
  rw [view_act] at h
  rw [view_act, view_act, g.nd2_act, nd2_comm (view .bit Z) (view .bit X)] at k
  unfold moved2
  linarith

theorem moved_trim {Z : Panel I E} (hz : Z.L2) (g : MatIso I I) :
    (trim Z).moved2 g ≤ Z.moved2 g := by
  have e : g.act (trim Z) = trim (g.act Z) := (trim_map _ _).symm
  rw [moved2, e, moved2, nd2, nd2]
  exact div_le_div_of_nonneg_right (d2_clip_le hz (hz.act g) ..) (sqrt_nonneg _)

theorem move_bound {x : ℝ} (hx : 0 ≤ x) {X Y Z : Panel I E}
    (hη : η ∈ Icc 0 1) (hd : 0 < d)
    (r : (X.pairGrid Y).Realizes Z (landmark (√x)))
    (hz : Z.L2) (h : CompareStats (X.npairLaw Y) (√x) η d)
    (g : MatIso I I) (hm : Z.moved2 g ≤ η) (hm' : Z.moved2 g ≤ η*d) (m : Mode) :
    (view m (trim X)).moved2 g ^ 2 ≤ price m x + 20*η := by
  have w := X.realizes_fst Y
  obtain ⟨h₀,h₁⟩ := hη
  have sq : η^2 ≤ η := by nlinarith only [h₀,h₁]
  cases m
  · let a := (trim X).nd2 (trim Z)
    have ha : a^2 ≤ x/(1+x) + η := by
      unfold a
      rw [read_score w r]
      simpa only [sq_sqrt hx] using h.score
    have ha' : a ≤ 2 := by
      have : x/(1+x) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      nlinarith only [ha,this,h₁,sq_nonneg (a-2)]
    have hb : (trim X).moved2 g ≤ 2*a + η := by
      have k := (abs_le.mp (abs_moved2_sub (trim_range X).l2 (trim_range Z).l2 g)).2
      exact (sub_le_iff_le_add.mp k).trans
        (add_le_add le_rfl ((moved_trim hz g).trans hm))
    refine (pow_le_pow_left₀ (moved2_nonneg ..) hb _).trans ?_
    rw [price, mul_div_assoc]
    linarith only [sq,h₀,ha,mul_le_mul_of_nonneg_right ha' h₀]
  · have hz' : (view .bit (trim Z)).moved2 g ^ 2 ≤ η + η := by
      rw [moved2, ← view_act, show g.act (trim Z) = trim (g.act Z) from (trim_map _ _).symm]
      refine (margin_bound hz (hz.act _) hd).trans (add_le_add ?_ ?_)
      · rw [← (nlaw_of_pair r).measureReal_preimage
          (measurableSet_le (by fun_prop) (by fun_prop)).nullMeasurableSet]
        exact h.small
      · rw [div_le_iff₀ (by positivity)]
        refine (pow_le_pow_left₀ (moved2_nonneg ..) hm' _).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right sq (sq_nonneg _)
    refine (bit_triangle_move _ (trim Z) g).trans ?_
    rw [read_bit w r, price, div_mul_eq_mul_div, mul_div_assoc]
    exact (add_le_add (mul_le_mul_of_nonneg_left h.bit (by norm_num)) hz').trans
      (by linarith only [h₀])

open ProbabilityTheory

variable {j t L N : ℕ} {s : ∀ n, Finset (Gate L n)} {F : WordFamily L E}

/-- Weak-statistic requirement with parameters. -/
def Forces (j t : ℕ) (δ : ℝ) (P : Measure (ℝ × ℝ) → Prop) : Prop :=
  ∀ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ →
    levyProkhorovDist μ ((gaussianReal 0 j).prod (gaussianReal 0 t)) ≤ δ →
    P (μ.map (standardize j t))

theorem forces_near (hj : 0 < j) (ht : 0 < t) {P : Measure (ℝ × ℝ) → Prop}
    (hp : ∀ᶠ μ in 𝓝 gaussianPair, P μ.toMeasure) :
    ∀ᶠ δ in 𝓝[>] 0, Forces j t δ P := by
  obtain ⟨d,hd,h⟩ := standardize_near hp hj ht
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hd)] with δ hδ
  exact fun μ hμ hm => h μ hμ (hm.trans hδ)

theorem apply_forces {P} (hp : Forces j t δ P) (he : 0 < len C E)
    (hf : GoodFlags N δ s F) (ht : j+t ≤ N) :
    P ((unit j (front F j t)).npairLaw (unit t (back F j t))) := by
  rw [law_unit]
  refine hp _ (isProbabilityMeasure_npairLaw _ _ ?_) (hf.pair j t ht)
  rw [Sb.rk_top, copies.len_eq]
  exact mul_pos (Nat.cast_pos.mpr Nat.card_pos) he

def Ready (j t : ℕ) (η δ : ℝ) : Prop :=
  ∃ d > 0, 3*δ ≤ η ∧ 3*δ ≤ η*d ∧ Forces j t δ
    (fun μ => CompareStats μ (√((t : ℝ)/j)) η d)

theorem ready_near (hj : 0 < j) (ht : 0 < t) (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] 0, Ready j t η δ := by
  obtain ⟨d,hd,h⟩ := compare_near (show 0 < √((t : ℝ)/j) by positivity) hη
  have small {x : ℝ} (hx : 0 < x) : ∀ᶠ δ in 𝓝[>] 0, 3*δ ≤ x :=
    mem_nhdsWithin_of_mem_nhds (continuousAt_id.const_mul 3
      (ge_mem_nhds (by simpa using hx)))
  filter_upwards [small hη, small (mul_pos hη hd), forces_near hj ht
    (P := fun μ => CompareStats μ (√((t : ℝ)/j)) η d) h]
  exact fun _ a b c => ⟨d,hd,a,b,c⟩

/-- How the base slots are repeated for a test in bucket `t`. -/
@[expose] public def place (L j t : ℕ) :=
  (wordsAdd L j t).trans (Equiv.prodComm ..)

theorem move (he : 0 < len C E) (hf : GoodFlags N δ s F)
    (hj : 0 < j) (ht : 0 < t) (hn : j+t ≤ N) (hη : η ∈ Icc 0 1) (r : Ready j t η δ)
    {g} (hg : g ∈ s (j+t)) (m : Mode) :
    ((view m (trim (unit j (F j)))).tile (place L j t)).moved2 g ^ 2 ≤
      price m ((t : ℝ)/j) + 20*η := by
  obtain ⟨d,hd,hδ,hδ',hp⟩ := r
  let X := front F j t
  let Y := back F j t
  have hxy : (X + Y).L2 := ((hf.bounded j).l2.tile _).add ((hf.bounded t).l2.tile _)
  have small : ((X+Y).scale (factor j t)).moved2 g ≤ 3*δ := by
    rw [moved2_scale _ _ (factor_bounds hj t).1]
    refine (mul_le_of_le_one_left (moved2_nonneg ..) (factor_bounds hj t).2).trans ?_
    have hm : (F (j+t)).moved2 g ≤ δ := hf.motion _ hn _ hg
    refine (sub_le_iff_le_add.mp
      (abs_le.mp (abs_moved2_sub hxy (hf.bounded (j+t)).l2 g)).2).trans ?_
    exact (add_le_add (mul_le_mul_of_nonneg_left (hf.add j t hn) (by norm_num)) hm).trans
      (by linarith)
  rw [← view_tile, ← tile_trim_unit]
  exact move_bound (by positivity) hη hd (realizes_mark hj ht X Y) (hxy.scale _)
    (apply_forces hp he hf hn) g (small.trans hδ) (small.trans hδ') m

/-- Uniformly for large L: for up to two gates per slot count, a
good panel meets all price bounds (both modes). -/
public theorem gate_control {P : ClassPred} (hp : UniformNormal P)
    (hj : 0 < j) (T : ℕ) (hε : 0 < ε) :
    ∀ᶠ L in atTop,
      ∀ (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C], P C →
      ∀ s : ∀ n, Finset (Gate L n), (∀ n, (s n).card ≤ 2) →
      ∃ E : C, ∃ F : WordScore L j E, Good ε F ∧
        ∀ i : Fin T, ∀ g ∈ s (j + (i.val+1)), ∀ m,
          ((view m F).tile (place L j (i.val+1))).moved2 g ^ 2 ≤
            price m ((i.val+1 : ℝ)/j) + ε := by
  let η := min 1 (ε/20)
  have hη : 0 < η := by unfold η; positivity
  have ht : ∀ᶠ δ in 𝓝[>] 0, ∀ i : Fin T, Ready j (i.val+1) η δ := by
    rw [eventually_all]
    exact fun _ => ready_near hj (Nat.succ_pos _) hη
  obtain ⟨δ,hb,hr,hδ⟩ := ((forces_near hj hj (P := fun μ => BaseStats μ ε)
    (base_near hε)).and (ht.and self_mem_nhdsWithin)).exists
  filter_upwards [hp (j + max j T) 2 δ hδ] with L hL
  intro C _ _ _ _ hC s hs
  obtain ⟨E,F,he,hf⟩ := hL C hC s hs
  refine ⟨E,trim (unit j (F j)),quality _ (place L j j) he hε ?_,?_⟩
  · rw [unit, tile_scale, tile_scale]
    exact apply_forces hb he hf (by omega)
  · intro i g hg m
    have ht' : j + (i.val+1) ≤ j + max j T := by omega
    refine (move he hf hj (Nat.succ_pos _) ht' ⟨hη.le,min_le_left ..⟩ (hr i) hg m).trans ?_
    rw [Nat.cast_succ]
    exact add_le_add le_rfl (by linarith only [show η ≤ ε/20 from min_le_right ..])

end OAI.Probability.Langlands.WeightedSep
