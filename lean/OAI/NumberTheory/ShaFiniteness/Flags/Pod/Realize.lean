module

public import OAI.NumberTheory.ShaFiniteness.Flags.Pod.Bell
public import OAI.NumberTheory.ShaFiniteness.Flags.Pod.Keep
import OAI.NumberTheory.HeckeWeil.AR.Layers

/-!
# Realizing the meter
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Pod
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq XTR
open OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096


open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace Panels
universe u
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj} {c : Book V}
variable {X : Type u} [Flags X] {ρ : GateAction (OAI.NumberTheory.HeckeWeil.AR.Obj X)}
  {S : CompleteSublattice (OAI.NumberTheory.HeckeWeil.AR.Obj X)} (P : Panels c ρ S)


def dial (v : Vec) : X := assemble X (fun t => P.panel (1,v,t))

lemma dial_cut (v t) : cut (P.dial v) t = P.panel (1,v,t) := by
  rw [dial, cut_assemble]; refine ⟨P.antitone _ _, fun s => ?_, ?_⟩
  · apply tendsto_iff_dist_tendsto_zero.mpr
    have h := Layers.tail_left (bell (OAI.NumberTheory.HeckeWeil.AR.Obj X) v) s
    refine ((tendsto_sub_nhds_zero_iff.mpr h).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≤ s)
    rw [dist_comm,dist_rank_of_le (P.antitone _ _ hx), P.panel_len, P.panel_len]
  · have m := bell_memLp (L := OAI.NumberTheory.HeckeWeil.AR.Obj X) v
    simpa [tailLen, P.panel_len, Layers.tail,bell_mass] using
      Layers.tail_both (m.integrable (by norm_num)) m.integrable_sq

lemma dial_zero : P.dial 0 = 0 :=
  cut_ext fun t => by rw [P.dial_cut,P.panel_zero,cut_zero]

open Window (totalVec keys)
variable {g : Gate} {neg : Bool} {A B : Window}

lemma dial_keep_le (h : ∀ x y, Agree (keys neg A) x y ↔ Agree (keys neg B) (g x) (g y)) :
    P.dial (totalVec neg B) ≤ gateAct ρ g (P.dial (totalVec neg A)) := by
  refine le_iff_cut.mpr fun t => ?_
  apply ge_of_tendsto ((isFil_cut _).left t |>.mono Iio_subset_Iic_self)
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [cut_gateAct, P.dial_cut,P.dial_cut]
  exact P.panel_keep h hx

lemma dial_keep (h : ∀ x y, Agree (keys neg A) x y ↔ Agree (keys neg B) (g x) (g y)) :
    gateAct ρ g (P.dial (totalVec neg A)) = P.dial (totalVec neg B) := by
  refine le_antisymm (le_iff_cut.mpr fun t => ?_) (P.dial_keep_le h)
  have k : P.dial (totalVec neg A) ≤ gateAct ρ g⁻¹ (P.dial (totalVec neg B)) :=
    P.dial_keep_le (fun x y => by rw [h, Gate.apply_inv_apply, Gate.apply_inv_apply])
  rw [cut_gateAct]
  refine ((ρ g).toOrderIso.monotone (le_iff_cut.mp k t)).trans ?_
  rw [←cut_gateAct, ←gateAct_mul, mul_inv_cancel, gateAct_one]

lemma joint [FlagTheory.{u}] (x y : X) :
    ∃ μ : Measure (ℝ × ℝ), IsFiniteMeasure μ ∧
      (∀ a b, μ.real (rect a b) = gap (cut x a) (cut y b)) ∧
      μ.map (fun z => z.1-z.2) = displ y x := by
  obtain ⟨M,h,hx,hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ,law⟩ := h.scores
  have := law.finite
  refine ⟨μ.map (fun ω => (ω x,ω y)), inferInstance, fun a b => ?_, ?_⟩
  · have ha := h.cut_mem hx a
    have hb := h.cut_mem hy b
    have rank {u} (hu : ind u ∈ M) : len u = μ.real (seen u) := by rw [law.measure_seen hu, one_mul]
    have ea := law.seen_cut hx a
    have eb := law.seen_cut hy b
    rw [gap_eq,rank ha,rank (h.patch.inf_mem ha hb),measureReal_congr (law.seen_inf ha hb),
      measureReal_congr (ea.inter eb), measureReal_congr ea, ← measureReal_sdiff
        inter_subset_left (by measurability), sdiff_self_inter,
      rect,Measure.real, Measure.real,Measure.map_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Iio)]
    congr 2; ext; simp
  · rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simpa only [Function.comp_def,ENNReal.ofReal_one,one_smul] using! law.map_diff hy hx

private lemma moment_cover {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {p q} (h : ∀ a b, P.Moment p q ((rect a b).indicator 1) (μ.real (rect a b)))
    {ι : Type} (K : Finset ι) (a b : ι → ℝ) :
    P.Moment p q ((⋃ i ∈ K, rect (a i) (b i)).indicator 1)
      (μ.real (⋃ i ∈ K, rect (a i) (b i))) := by
  classical
  induction K using Finset.induction_on generalizing a b with
  | empty => simpa using! P.moment_zero p q
  | @insert k K _ ih =>
    let A := ⋃ i ∈ K, rect (a i) (b i)
    let B := rect (a k) (b k)
    have e : A ∩ B = ⋃ i ∈ K, rect (max (a i) (a k)) (min (b i) (b k)) := by
      unfold A B; simp [iUnion_inter, rect,prod_inter_prod]
    have inter : P.Moment p q ((A ∩ B).indicator 1) (μ.real (A ∩ B)) := by
      rw [e]; apply ih
    rw [Finset.set_biUnion_insert, union_comm]
    have mb : MeasurableSet B := measurableSet_Ici.prod measurableSet_Iio
    rw [eq_sub_iff_add_eq.mpr (Set.indicator_union_add_inter (1 : Test) A B),
      eq_sub_iff_add_eq.mpr (measureReal_union_add_inter mb (measure_ne_top μ A) (measure_ne_top μ B))]
    exact ((ih a b).add (h _ _)).sub inter

variable [FlagTheory.{u}]

local notation "bellX" => bell (OAI.NumberTheory.HeckeWeil.AR.Obj X)

lemma dial_tail (v w t) :
    (displ (P.dial w) (P.dial v)).real (Ici t) ≤ (bellX (v-w)).real (Ici t) := by
  obtain ⟨μ,_,h,e⟩ := joint (P.dial v) (P.dial w)
  rw [← e, Measure.real, Measure.map_apply (by fun_prop) measurableSet_Ici]
  refine le_mass_tail fun s hs => ?_
  rw [Measure.real, ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
  let cover (K : Finset ℚ) := ⋃ i ∈ K, rect i (i - s)
  have mono : Monotone cover := fun _ _ h => biUnion_subset_biUnion_left h
  apply le_trans (b := μ (⋃ K, cover K))
  · apply measure_mono
    intro z (hz : t ≤ z.1-z.2)
    obtain ⟨i,l,r⟩ := exists_rat_btwn (by linarith : z.2 + s < z.1)
    exact mem_iUnion.mpr ⟨{i}, mem_iUnion₂.mpr ⟨i, by simp, r.le,
      mem_Iio.mpr (lt_sub_iff_add_lt.mpr l)⟩⟩
  rw [mono.measure_iUnion]
  refine iSup_le fun K => ?_
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
  refine P.upper (P.moment_cover (μ := μ) (fun a b => ?_) K (fun i => i) (fun i => i-s)) s ?_
  · rw [h,P.dial_cut,P.dial_cut]
    exact P.moment_rect (1,v) (1,w) a b
  · intro z hz
    obtain ⟨i,_,x,y⟩ := mem_iUnion₂.mp hz
    linarith [mem_Ici.mp x, mem_Iio.mp y]

lemma dial_joint (v w) : displ (P.dial w) (P.dial v) = bellX (v-w) := by
  refine Measure.ext_of_Ici _ _ (fun t =>
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_)
  refine (P.dial_tail _ _ _).antisymm (le_mass_tail fun s hs => ?_)
  apply le_trans (b := (bellX (v-w)).real (Ioi s))
  · exact measureReal_mono (fun x hx => hs.trans_le hx)
  apply le_trans (b := (displ (P.dial w) (P.dial v)).real (Ioi s))
  · have h := P.dial_tail w v (-s)
    have e : (fun z : ℝ => -z) ⁻¹' Ici (-s) = (Ioi s)ᶜ := by ext; simp
    rw [← displ_rev, ← neg_sub, ← bell_neg, Measure.real, Measure.real,
      Measure.map_apply (by fun_prop) measurableSet_Ici,
      Measure.map_apply (by fun_prop) measurableSet_Ici, e, ← Measure.real, ← Measure.real,
      measureReal_compl measurableSet_Ioi,measureReal_compl measurableSet_Ioi, displ_mass,
      bell_mass,total_obj] at h
    exact (sub_le_sub_iff_left _).mp h
  · exact measureReal_mono Ioi_subset_Ici_self

lemma dial_sq (v w) : dist (P.dial v) (P.dial w) ^ 2 = rate X * varianceBits (v-w) := by
  rw [dist_comm, ← displ_second (bt_tight _) (bt_tight _), P.dial_joint,
    bell, integral_smul_measure, smul_eq_mul,total_obj, ENNReal.toReal_ofReal rate_nonneg]
  have h := variance_id_gaussianReal (μ := 0) (v := (varianceBits (v-w)).toNNReal)
  rw [variance_eq_integral (by fun_prop)] at h
  exact congrArg _ (by simpa [varianceBits_nonneg] using h)

include P in
theorem realize : ∃ m : Meter X, m.action = ρ ∧ ∀ z t, cut (m.eval z) t ∈ S := by
  refine ⟨{ action := ρ
            dial := P.dial
            dial_zero := P.dial_zero
            dial_dist_sq := P.dial_sq
            dial_law := fun v => by
              rw [← P.dial_zero, P.dial_joint, bell, total_obj, sub_zero]
            pos := fun _ _ _ h => P.dial_keep (neg := false) h
            neg := fun _ _ _ h => P.dial_keep (neg := true) h }, rfl, fun z t => ?_⟩
  change cut (gateAct ρ z.gate (P.dial z.vec)) t ∈ _
  rw [cut_gateAct,P.dial_cut, ← P.rotate z.gate⁻¹]
  change (ρ z.gate * ρ z.gate⁻¹) _ ∈ _
  rw [map_inv,mul_inv_cancel]
  exact P.mem _

end Panels

universe u

theorem model_works [FlagTheory.{u}] : model.Works.{u} := by
  intro G κ C V c X _ s
  obtain ⟨P⟩ := panels c s
  exact P.realize

end OAI.NumberTheory.ShaFiniteness.Pod
