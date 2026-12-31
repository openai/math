module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palette.Palette
public import OAI.NumberTheory.Langlands.GaussianDefs
import OAI.NumberTheory.Langlands.LatticeModifications.Palette.Outshine
import OAI.NumberTheory.Langlands.GaussianPair
import OAI.NumberTheory.Langlands.Lot

noncomputable section

/-!
# Numerical conditions sufficient for mesh estimate
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palette

open Real _root_.MeasureTheory Mesh

variable {I : Type}

def plus {n : I → ℕ} (i : I) (_ : Fin (n i)) : ℝ := 1

def leap (m : Micro) := m.M ^ (0.001 : ℝ)

def fuzz (m : Micro) := m.M ^ (-0.004 : ℝ)

def cost (g : ℕ) (m : Micro) := g * (2 * fuzz m ^ 2)

structure Pace (g : ℕ) (e b : ℝ) (m : Micro) : Prop where
  leap : 4 ≤ leap m
  pad : 1 ≤ Palette.leap m * b
  cost : cost g m * Palette.leap m ^ 4 ≤ 1
  fuzz : m.M ^ (-0.35 : ℝ) ≤ fuzz m
  arc : 4 * m.M ^ (-0.35 : ℝ) * m.M ^ (0.301 : ℝ) ≤ Palette.fuzz m ^ 2
  span : 8 * Palette.fuzz m < 1
  fit : 3 * Palette.fuzz m ≤ e
  small : m.lg⁻¹ ≤ e

def Pact (I : Type) [Fintype I] (g : ℕ) (μ e b : ℝ) (m : Micro) (s q : ℝ) : Prop :=
  ∀ {n : I → ℕ} {y : ∀ i, Fin (n i) → ℝ} {z : Fin g → ℝ}
    {k : Mesh.Index n} {w : ℝ} {v c : Backend.Index g n → ℝ}
    {law : Backend.Index g n → Measure (ℝ × ℝ)},
    0 ≤ w → w + ∑ j, v j = m.peak ^ 2 → ∑ j, v j ≤ e * m.peak ^ 2 →
    (∀ j, GaussianPair (law j) (v j) 1 (c j)) →
    Backend.Fit μ plus y z k c e →
    q + (exp (m.lg ^ 20) + 2) * tiny (leap m) (m.peak ^ 2) s ≤
      (canvas law w Finset.univ).real
        (Set.Ici (m.peak ^ 2 + s + b) ×ˢ Backend.success μ plus y z k)

end OAI.NumberTheory.Langlands.LatticeModifications.Palette

/-!
# Collecting mesh credit

Finite step. Given the numerical premises, the margin in Pact
pays for (1) moving synthetic cut contributions to true cuts and
(2) inter-tile conflicts. Sew up, credit disjoint events, harvest.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palette

open _root_.MeasureTheory Real _root_.Filter EN Mesh

variable {I : Type} [Fintype I] {g : ℕ} {μ e b : ℝ} {m : Micro}
  {n : I → ℕ} {K : LabelKit} {G : Geo K} {X : Type}
  {P : Rig n g G X} {u : Riff G X} {L : Strip n g X}

private def block (P : Rig n g G X) : Backend.Index g n → Riff G X
  | .inl r => P.smooth r
  | .inr ⟨k,l⟩ => P.switch k l

private def bill (m : Micro) : Backend.Index g n → ℝ
  | .inl _ => 2 * fuzz m ^ 2
  | .inr _ => 0

private theorem bill_sum : (∑ j : Backend.Index g n, bill m j) = cost g m := by
  simp [Fintype.sum_sum_type, bill, cost]

omit [Fintype I] in
private theorem switch_local (W : Wand G X)
    {C : Chord (State G u.lab)} (h : C.Good) (hb : C.b = u.b)
    (p : X → Prop) [DecidablePred p]
    (hs : ∀ i, (if p i then Chord.Pos else Chord.Neg)
        C (μ-e) 1 ((u.beam i).dir)) :
    ∃ (y : ℝ) (c : X → ℝ) (d : Color ℝ (W.p u).L), ∀ i,
      Spray (W.p u) d i (c i) 0 ∧ μ-e ≤ (if p i then 1 else -1) * (c i - y) := by
  obtain ⟨d,c,hd,hc⟩ := swing (W.p u) C h hb
  refine ⟨C.offset,c,d,fun i => ⟨hd i, ?_⟩⟩
  specialize hs i
  split_ifs at hs ⊢
  · simpa using (hc i _).1 hs
  · simpa using (hc i _).2 hs

private theorem smooth_local (W : Wand G X) (pace : Pace g e b m)
    (hp : Panorama P u L m (μ-e)) (hL : L.Good m μ)
    (x : X) (r : Fin g) :
    ∃ (c : X → ℝ) (d : Color ℝ (W.p (P.smooth r)).L),
      ∀ i, L.tile i = L.tile x →
        Spray (W.p (P.smooth r)) d i (c i) (2*fuzz m ^ 2) ∧ |c i - L.z i r| ≤ e := by
  obtain ⟨l,tl,hl⟩ := hL.left x r
  obtain ⟨j,tj,hj⟩ := hL.right x r
  let J := {i | L.tile i = L.tile x}
  let D := W.p (P.smooth r)
  have arc : 4 * m.M ^ (-0.35 : ℝ) * L.span ≤ fuzz m ^ 2 :=
    (mul_le_mul_of_nonneg_left hL.span.2 (by positivity)).trans pace.arc
  have span := lt_of_lt_of_le pace.span hL.span.1
  have one (i) (hi : i ∈ J) := smooth D l j i
    (hp.smooth_b r) (fun a => hp.smooth_var r a i)
    (z := fun i => L.z i r) (hL.bound i r) hl hj (by positivity) pace.fuzz arc span
    (I := J) tl.symm tj.symm hi
    (fun a ha b hb => hp.smooth r a b (Eq.trans ha (Eq.symm hb)))
  choose! c hc hd using one
  exact ⟨c, _, fun i hi => ⟨hd i hi,(hc i hi).trans pace.fit⟩⟩

private theorem markers (W : Wand G X) (pace : Pace g e b m)
    (hp : Panorama P u L m (μ-e)) (hL : L.Good m μ) (x : X) :
    ∃ y, ∃ c : X → Backend.Index g n → ℝ, (∀ i, L.tile i = L.tile x →
      Backend.Fit μ plus y (L.z i) (L.track i) (c i) e) ∧
      ∀ j, ∃ d, ∀ i ∈ {i | L.tile i = L.tile x},
        Spray (W.p (block P j)) d i (c i j) (bill m j) := by
  choose C good hb hs using hp.switch
  choose y cs ds hds using fun k l => switch_local W (good k l) (hb k l)
    (fun i => l.val < (L.track i k).val) (hs k l)
  choose cr dr hdr using smooth_local W pace hp hL x
  let c (i : X) : Backend.Index g n → ℝ
    | .inl r => cr r i
    | .inr ⟨k,l⟩ => cs k l i
  refine ⟨y,c,fun i hi => ⟨by simp [plus], fun r => (hdr r i hi).2, ?_⟩, ?_⟩
  · intro k l
    rw [plus, one_mul]
    exact (hds k l i).2
  · rintro (r|⟨k,l⟩)
    · exact ⟨dr r, fun i hi => (hdr r i hi).1⟩
    · exact ⟨ds k l, fun i _ => (hds k l i).1⟩

private theorem total (hp : Panorama P u L m (μ-e)) :
    u.song = P.detector.song + (P.extra.song + ∑ j, (block P j).song) := by
  rw [hp.total, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [block]
  abel

private theorem total_var (hp : Panorama P u L m (μ-e)) (i : X) :
    (P.detector.beam i).variance + (P.extra.beam i).variance +
      ∑ j, ((block P j).beam i).variance = m.peak ^ 2 := by
  rw [add_assoc, ← hp.variance i]
  simp only [← Riff.variance_song, total hp, map_add, map_sum]

private theorem small (hp : Panorama P u L m (μ-e)) (pace : Pace g e b m) (i : X) :
    ∑ j, ((block P j).beam i).variance ≤ e * m.peak ^ 2 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  exact (hp.small i).trans (mul_le_mul_of_nonneg_right pace.small (sq_nonneg _))

variable {s q : ℝ} [Fintype X]

private theorem collect' (W : Wand G X) (pace : Pace g e b m)
    (pact : Pact I g μ e b m s q)
    (hp : Panorama P u L m (μ-e)) (beacons : Beacons P L m) (hL : L.Good m μ)
    (hx : (Fintype.card X : ℝ) ≤ exp (m.lg ^ 20)) :
    Fintype.card X * q ≤ rk (⨆ i, ((W.p u).light i).ge (m.peak ^ 2 + s)) := by
  apply harvest
  intro x
  let J := {i | L.tile i = L.tile x}
  obtain ⟨y,c,fit,hs⟩ := markers W pace hp hL x
  obtain ⟨v,R,d,hR,hvar,hd⟩ := sew W _ _ J c (bill m) _ (total hp) hs
  let D := d.push R.rightHom
  let S i := Backend.success μ plus y (L.z i) (L.track i)
  let T := tiny (leap m) (m.peak ^ 2) s
  have tpos : 0 ≤ T := (exp_pos _).le
  refine ⟨J,rfl,D.grade,(fun i => D.read ⁻¹' S i),(Fintype.card X + 1) * T, ?_, ?_⟩
  · intro i hi j hj ne
    have disj : Disjoint (S i) (S j) := by
      apply Backend.disjoint_success
      exact or_iff_not_imp_right.mpr fun h =>
        hL.diff i j (Eq.trans hi (Eq.symm hj)) (not_not.mp h) ne
    exact disj.preimage _
  intro i hi
  have hm : MeasurableSet (S i) := Backend.measurableSet_success ..
  refine ⟨?_, D.meas hm, ?_⟩
  · have h : Beacon P.detector i {j | j ∉ J} (leap m) := by
      rw [show {j | j ∉ J} = {j | L.tile i ≠ L.tile j} by
        ext j
        change (¬ L.tile j = L.tile x) ↔ _
        rw [← (show L.tile i = L.tile x from hi), eq_comm]
        rfl]
      exact beacons i
    exact outshine W s R hR (fun j => (hvar j).trans (hp.variance j))
      d.grade h ((by norm_num : (2:ℝ) ≤ 4).trans pace.leap)
      hp.detector_b (fun j => hp.detector_var j i)
  obtain ⟨z,law,near,ink,pair⟩ := hd i hi
  rw [hp.variance, bill_sum] at near
  have low := pact (add_nonneg (RayBeam.variance_nonneg _) (RayBeam.variance_nonneg _))
    (total_var hp i) (small hp pace i) pair (fit i hi)
  rw [← ink, D.ink_ge _ _ hm] at low
  have fee := near.gap_add s pace.leap pace.pad pace.cost
  have high := cutLaw_le_add_gap D.grade
    (z.ge (m.peak ^ 2 + s + b)) (((W.p u).light i).ge (m.peak ^ 2 + s)) (D.read ⁻¹' S i)
  linarith only [low, high, fee, mul_le_mul_of_nonneg_right hx tpos]

/-- Counting under numerical conditions. -/
theorem collect (W : Wand G X) (pace : Pace g e b m)
    (pact : Pact I g μ e b m s q)
    (hp : Panorama P u L m (μ-e)) (hL : L.Good m μ)
    (hx : (Fintype.card X : ℝ) ≤ exp (m.lg ^ 20)) :
    Fintype.card X * q ≤ rk (⨆ i, ((W.p u).light i).ge (m.peak ^ 2 + s)) := by
  obtain ⟨_,_,hp',hbe,h⟩ := backdrop W hp
  exact (collect' W pace pact hp' hbe hL hx).trans (h _)

end OAI.NumberTheory.Langlands.LatticeModifications.Palette

/-!
# Eventual payout

Over a compact score interval, apply the scalar probability estimate
at finitely many padded thresholds. The numerical costs are negligible
even at full sample count.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palette

open MeasureTheory.Langlands

open Real _root_.MeasureTheory _root_.Filter EN Mesh
open scoped _root_.Topology

local notation "l" => comap Micro.M atTop

theorem lg_top : Tendsto Micro.lg l atTop :=
  tendsto_log_atTop.comp tendsto_comap

theorem peak_top : Tendsto Micro.peak l atTop := by
  refine tendsto_atTop_mono (fun m => ?_) tendsto_comap
  exact le_mul_of_one_le_right m.M_pos.le (one_le_pow₀ m.lg_gt.le)

theorem leap_top : Tendsto leap l atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp tendsto_comap

theorem fuzz_zero : Tendsto fuzz l (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_comap

theorem cost_zero (g : ℕ) :
    Tendsto (fun m => cost g m * leap m ^ 4) l (𝓝 0) := by
  convert (fuzz_zero.const_mul (g * 2 : ℝ)) using 1
  · ext m
    unfold cost leap fuzz
    rw [mul_assoc, mul_assoc, ← rpow_mul_natCast m.M_pos.le, ← rpow_mul_natCast m.M_pos.le,
      ← rpow_add m.M_pos, mul_assoc]
    norm_num
  · rw [mul_zero]

variable {g : ℕ} {e b : ℝ}

theorem pace (g : ℕ) (he : 0 < e) (hb : 0 < b) :
    ∀ᶠ m in l, Pace g e b m := by
  filter_upwards [
    leap_top.eventually (eventually_ge_atTop 4),
    (leap_top.atTop_mul_const hb).eventually (eventually_ge_atTop 1),
    (cost_zero g).eventually (gt_mem_nhds zero_lt_one),
    fuzz_zero.eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num)),
    fuzz_zero.eventually (gt_mem_nhds (show 0 < e/3 by positivity)),
    lg_top.inv_tendsto_atTop.eventually (gt_mem_nhds he),
    (show Tendsto Micro.M l atTop from tendsto_comap).eventually (eventually_ge_atTop 1)]
    with m h1 h2 h3 (h4 : fuzz m < _) (h5 : fuzz m < _) h6 h7
  refine ⟨h1,h2,h3.le, rpow_le_rpow_of_exponent_le h7 (by norm_num), ?_,
    by linarith only [h4], by linarith only [h5], h6.le⟩
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity))
    (by positivity))
  unfold leap fuzz
  rw [← rpow_add m.M_pos, ← rpow_add m.M_pos, ← rpow_mul_natCast m.M_pos.le]
  exact rpow_le_rpow_of_exponent_le h7 (by norm_num)

def ratio (m : Micro) :=
  (exp (m.lg ^ 20) + 2) * (m.peak * √(2*π)) * exp (-(leap m)/4)

theorem ratio_zero : Tendsto ratio l (𝓝 0) := by
  have hl : Tendsto (fun m : Micro => m.lg ^ 20 / leap m) l (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (20:ℕ) (by norm_num : (0:ℝ) < 0.001))
      |>.tendsto_div_nhds_zero
    simp only [rpow_natCast] at h
    exact h.comp tendsto_comap
  have hs : Tendsto (fun m => 3 * √(2*π) * exp (-(leap m)/8)) l (𝓝 0) := by
    simpa [neg_div] using
      (tendsto_exp_neg_atTop_nhds_zero.comp (leap_top.atTop_div_const (by norm_num : (0:ℝ)<8)))
        |>.const_mul (3 * √(2*π))
  refine squeeze_zero' (.of_forall (by intro m; unfold ratio; positivity)) ?_ hs
  filter_upwards [hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/256))]
    with m (hm : m.lg ^ 20 / leap m < _)
  rw [div_lt_iff₀ (by unfold leap; positivity)] at hm
  have hp : m.peak ≤ exp (31 * m.lg ^ 20) := by
    have hlg : m.lg ≤ m.lg ^ 20 := le_self_pow₀ m.lg_gt.le (by decide)
    have hν : m.nu ≤ exp (30 * m.lg) := by
      rw [show (30:ℝ) = (30:ℕ) from by norm_num, exp_nat_mul]
      exact pow_le_pow_left₀ m.lg_pos.le (by linarith only [add_one_le_exp m.lg]) _
    rw [Micro.peak, ← m.exp_lg]
    refine (mul_le_mul_of_nonneg_left hν (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    linarith only [hlg]
  have hcount : exp (m.lg ^ 20) + 2 ≤ 3 * exp (m.lg ^ 20) := by
    linarith only [one_le_exp (by positivity : 0 ≤ m.lg ^ 20)]
  calc
    ratio m ≤ 3 * exp (m.lg ^ 20) * (exp (31 * m.lg ^ 20) * √(2*π)) * exp (-(leap m)/4) := by
      unfold ratio
      gcongr
    _ = 3 * √(2*π) * exp (m.lg ^ 20 + 31 * m.lg ^ 20 + -(leap m)/4) := by
      rw [exp_add, exp_add]
      ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hm])) (by positivity)

theorem ratio_mul (m : Micro) (s : ℝ) :
    (exp (m.lg ^ 20) + 2) * tiny (leap m) (m.peak ^ 2) s = ratio m * Backend.tail s m.peak := by
  unfold ratio Backend.tail tiny
  rw [sub_eq_add_neg, sub_eq_add_neg, exp_add, exp_add, ← neg_div]
  field_simp

theorem margin (m : Micro) {s x ε α : ℝ} (hb : 0 < b) (hb1 : b ≤ 1/6)
    (hb' : 6*b ≤ ε) (hx : |s-x| < b) (ha : 0 < α)
    (hr : ratio m ≤ b * α) :
    (1-ε) * m.leafTail s * α + (exp (m.lg ^ 20)+2) * tiny (leap m) (m.peak ^ 2) s ≤
      (1-b) * α * Backend.tail (x+2*b) m.peak := by
  set T := Backend.tail s m.peak
  have ht : 0 < T := by unfold T Backend.tail; positivity
  have h₁ : m.leafTail s ≤ T := by
    apply (m.leafTail_le s).trans_eq
    rw [Micro.tail]
    unfold T Backend.tail
    ring
  have h₂ : (1-3*b) * T ≤ Backend.tail (x+2*b) m.peak := by
    have h : 1-3*b ≤ exp (s-(x+2*b)) :=
      le_trans (by linarith only [(abs_lt.mp hx).1]) (add_one_le_exp _)
    apply (mul_le_mul_of_nonneg_right h ht.le).trans_eq
    unfold T
    rw [Backend.tail, Backend.tail, ← mul_div_assoc, ← mul_assoc, ← exp_add,
        show s-(x+2*b)+ -s = -(x+2*b) by ring]
  rw [ratio_mul]
  have h₃ : (1-ε) * m.leafTail s ≤ (1-6*b)*T :=
    mul_le_mul (by linarith) h₁ (m.leafTail_pos _).le (by linarith)
  calc
    _ ≤ (1-6*b)*T*α + b*α*T :=
      add_le_add (mul_le_mul_of_nonneg_right h₃ ha.le) (mul_le_mul_of_nonneg_right hr ht.le)
    _ = (1-5*b)*α*T := by ring
    _ ≤ (1-b)*(1-3*b)*α*T := by
      gcongr
      linarith [sq_nonneg b]
    _ ≤ _ := by
      rw [mul_right_comm (1-b), mul_assoc ((1-b)*α)]
      exact mul_le_mul_of_nonneg_left h₂ (mul_nonneg (by linarith) ha.le)

public theorem master (est : Backend.Estimate.{0} GaussianPair) : Master := by
  intro I _ g ε hε
  let b := min (ε/6) (1/6)
  have hb : 0 < b := by unfold b; positivity
  filter_upwards [est I g b hb] with μ hμ
  obtain ⟨e, he, heμ, H⟩ := hμ
  have ha : 0 < Backend.alpha I g μ := by
    have := he.trans heμ
    unfold Backend.alpha
    positivity
  refine ⟨μ-e, by linarith, by linarith, fun B => ?_⟩
  obtain ⟨J,-,hfin,hJ⟩ := (isCompact_Icc (a := -B) (b := B)).finite_cover_balls hb
  filter_upwards [
    pace g he hb, ratio_zero.eventually (gt_mem_nhds (mul_pos hb ha)),
    peak_top.eventually ((eventually_all_finite hfin).mpr (fun x _ => H (x+2*b)))]
    with m pace hr HE K G X _ W n L P u hL hp hX s hs
  rw [mul_right_comm _ (Fintype.card X : ℝ), mul_comm _ (Fintype.card X : ℝ)]
  refine collect W pace ?_ hp hL hX
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hJ (abs_le.mp hs))
  obtain ⟨hxJ,hx⟩ := Set.mem_iUnion.mp hx
  rw [Metric.mem_ball, Real.dist_eq] at hx
  intro n' y z k w v c law hw hsum hsmall pair fit
  refine (margin m hb (min_le_right ..) ?_ hx ha hr.le).trans ?_
  · linarith only [show b ≤ ε/6 from min_le_left ..]
  have : ∀ j, IsProbabilityMeasure (law j) := fun j => (pair j).prob
  specialize HE x hxJ n' plus y z k w.toNNReal v c law pair
    (by rwa [Real.coe_toNNReal _ hw]) hsmall fit
  rw [prodOrZero_eq_prod] at HE
  refine HE.trans ?_
  rw [canvas_univ, map_measureReal_apply (by fun_prop)
    (measurableSet_Ici.prod (Backend.measurableSet_success ..))]
  refine measureReal_mono ?_
  rintro p ⟨h,h'⟩
  exact ⟨le_trans (by linarith only [(abs_lt.mp hx).2]) h, h'⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Palette
