module

public import OAI.Probability.Langlands.GridSpectrum.Array
import Mathlib.Logic.Equiv.Fintype

/-!
# Stability removes entry noise
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal

namespace OAI.Probability.Langlands.GridSpectrum


abbrev Ctx := Ω × Label × Label

variable {μ : Measure Ω} [IsFiniteMeasure μ]

private lemma many (E : ℕ → Set Ω) (mE : ∀ i, MeasurableSet (E i))
    (sym : ∀ f : Inj, ∃ T, MeasurePreserving T μ μ ∧ ∀ i, T ⁻¹' E i = E (f i))
    {k : ℕ} (hk : 0 < μ (E k)) (n : ℕ) :
    0 < μ (⋂ i : Fin n, E i) := by
  let D (i : ℕ) := ⋃ j ≥ i, E j
  have hd : Antitone D := fun _ _ h ↦ iUnion_mono fun _ ↦ iUnion_mono' fun g ↦ ⟨h.trans g, le_rfl⟩
  have hinf : 0 < μ (⋂ i, D i) := by
    rw [hd.measure_iInter (fun i ↦ (MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun _ ↦ mE _).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
    refine hk.trans_le (le_iInf fun i ↦ ?_)
    obtain ⟨T, mp, h⟩ := sym (Equiv.swap k i).toEmbedding
    rw [← mp.measure_preimage (mE k).nullMeasurableSet, h]
    simp only [Equiv.coe_toEmbedding, Equiv.swap_apply_left]
    exact measure_mono (fun _ hs ↦ mem_iUnion₂.mpr ⟨i,le_rfl,hs⟩)
  by_contra! h
  have zero : μ (⋃ f : Fin n ↪ ℕ, ⋂ i, E (f i)) = 0 := by
    have : Countable (Fin n ↪ ℕ) := DFunLike.coe_injective.countable
    apply measure_iUnion_null
    intro f
    obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair Fin.val f Fin.val_injective f.injective
    obtain ⟨T, mp, e⟩ := sym p.toEmbedding
    have h' := mp.measure_preimage
      (MeasurableSet.iInter fun i : Fin n ↦ mE i).nullMeasurableSet
    simp only [preimage_iInter, e, Equiv.coe_toEmbedding, hp] at h'
    exact h'.trans (le_antisymm h bot_le)
  apply hinf.ne'
  refine measure_mono_null ?_ zero
  intro s hs
  have hi : {j | s ∈ E j}.Infinite := by
    apply infinite_of_not_bddAbove
    rintro ⟨b,hb⟩
    obtain ⟨j,hj,hsj⟩ := mem_iUnion₂.mp (mem_iInter.mp hs (b+1))
    exact (Nat.not_succ_le_self b) (hj.trans (hb hsj))
  let g := hi.natEmbedding _
  exact mem_iUnion.mpr ⟨⟨fun i ↦ g i,
    Subtype.val_injective.comp (g.injective.comp Fin.val_injective)⟩, mem_iInter.mpr fun i ↦ (g i).2⟩

lemma block_positive (he : Exchangeable μ) {S : Set Ctx} (hS : MeasurableSet S)
    {k l : ℕ} (h : 0 < μ (ctx k l ⁻¹' S)) (n : ℕ) :
    0 < μ (⋂ i : Fin n, ⋂ j : Fin n, ctx i j ⁻¹' S) := by
  let id' := Function.Embedding.refl ℕ
  have e : 0 < μ (⋂ j : Fin n, ctx k j ⁻¹' S) := by
    refine many (fun j ↦ ctx k j ⁻¹' S) (fun j ↦ mctx _ _ hS) (fun f ↦ ?_) h _
    exact ⟨_, he.move_mp id' f, fun j ↦ by ext; simp [id']⟩
  refine many (fun i ↦ ⋂ j : Fin n, ctx i j ⁻¹' S)
    (fun i ↦ MeasurableSet.iInter fun _ ↦ mctx _ _ hS) (fun f ↦ ?_) e _
  exact ⟨_, he.move_mp f id', fun i ↦ by ext; simp [id']⟩

def predK (μ : Measure Ω) [IsFiniteMeasure μ] : Kernel Ctx ℝ :=
  condDistrib (entry 0 0) (ctx 0 0) μ

lemma map_move (he : Exchangeable μ) {A : Type*} [MeasurableSpace A]
    {r r' : Ω → A} (mr : Measurable r) (i j : ℕ)
    (e : ∀ s, r (move (Equiv.swap 0 i).toEmbedding (Equiv.swap 0 j).toEmbedding s) = r' s) :
    μ.map r = μ.map r' := by
  let mp := he.move_mp (Equiv.swap 0 i).toEmbedding (Equiv.swap 0 j).toEmbedding
  conv_lhs => rw [← mp.map_eq, Measure.map_map mr mp.measurable]
  exact congrArg (fun f ↦ μ.map f) (funext e)

lemma predK_eq (he : Exchangeable μ) (i j : ℕ) :
    predK μ = condDistrib (entry i j) (ctx i j) μ :=
  condDistrib_eq_of_map (map_move he ((mctx _ _).prodMk (mentry _ _)) i j (fun s ↦ by simp))

lemma pattern_positive (he : Exchangeable μ) {S : Set Ctx} (hS : MeasurableSet S)
    {k l : ℕ} (h : 0 < μ (ctx k l ⁻¹' S)) {n : ℕ} (R : Fin n × Fin n → Set ℝ)
    (mR : ∀ a, MeasurableSet (R a)) (hR : ∀ a c, c ∈ S → 0 < predK μ c (R a)) :
    0 < μ (⋂ a, entry a.1 a.2 ⁻¹' R a) := by
  let D := ⋂ i : Fin n, ⋂ j : Fin n, ctx i j ⁻¹' S
  let B (F : Finset (Fin n × Fin n)) := D ∩ ⋂ a ∈ F, entry a.1 a.2 ⁻¹' R a
  suffices p : ∀ F, 0 < μ (B F) by
    simpa [B] using (p Finset.univ).trans_le (measure_mono inter_subset_right)
  intro F
  induction F using Finset.induction_on with
  | empty => simpa [B, D] using block_positive he hS h n
  | @insert a F ha ih =>
    have mB : MeasurableSet (B F) :=
      (MeasurableSet.iInter (fun _ ↦ MeasurableSet.iInter fun _ ↦ mctx _ _ hS)).inter
        (MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ mentry _ _ (mR _))
    have pull : MeasurableSet[obs (ctx a.1 a.2)] (skip a.1 a.2 ⁻¹' B F) := by
      simp only [B, D, preimage_inter, preimage_iInter, ← preimage_comp]
      apply MeasurableSet.inter
      · apply MeasurableSet.iInter
        intro i
        apply MeasurableSet.iInter
        intro j
        exact skip_ctx _ _ _ _ hS
      · apply MeasurableSet.iInter
        intro b
        apply MeasurableSet.iInter
        intro hb
        refine skip_entry _ _ _ _ (fun e ↦ ?_) (mR b)
        have : b = a := Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e))
        exact ha (this ▸ hb)
    have eq : B (insert a F) = B F ∩ entry a.1 a.2 ⁻¹' R a := by
      simp [B, inter_comm, inter_left_comm]
    rw [eq, ← (he.skip_contract _ _).predict (mctx _ _) (mentry _ _) (mR a) mB pull,
      ← predK_eq he, lintegral_pos_iff_support
        (show Measurable (fun s ↦ predK μ (ctx a.1 a.2 s) (R a)) from
          ((predK μ).measurable_coe (mR a)).comp (mctx _ _)), Measure.restrict_apply' mB]
    refine ih.trans_le (measure_mono fun s hs ↦ ⟨?_, hs⟩)
    exact (hR a _ (mem_iInter.mp (mem_iInter.mp hs.1 a.1) a.2)).ne'

lemma no_pair (he : Exchangeable μ) (hs : Stable μ) (i j : ℕ) {u t : ℝ} (h : u < t) :
    ∀ᵐ s ∂μ, ¬(0 < predK μ (ctx i j s) (Iic u) ∧ 0 < predK μ (ctx i j s) (Ici t)) := by
  let S : Set Ctx := {c | 0 < predK μ c (Iic u)} ∩ {c | 0 < predK μ c (Ici t)}
  rw [ae_iff]
  simp only [not_not]
  change μ (ctx i j ⁻¹' S) = 0
  by_contra! h'
  have mS : MeasurableSet S :=
    (measurableSet_lt measurable_const ((predK μ).measurable_coe measurableSet_Iic)).inter
      (measurableSet_lt measurable_const ((predK μ).measurable_coe measurableSet_Ici))
  obtain ⟨n, hn⟩ := hs (t-u) (sub_pos.mpr h)
  let R (a : Fin n × Fin n) := if a.1.val < a.2.val then Iic u else Ici t
  have p := pattern_positive he mS (pos_iff_ne_zero.mpr h') R
    (by intro a; unfold R; split; exact measurableSet_Iic; exact measurableSet_Ici)
    (by intro a c hc; unfold R; split; exact hc.1; exact hc.2)
  apply p.ne'
  refine measure_mono_null ?_ ((he.mp pos pos).quasiMeasurePreserving.preimage_null hn)
  intro s hmem a b c hab hbc hc
  let a' : Fin n := ⟨a, hab.trans (hbc.trans hc)⟩
  let b' : Fin n := ⟨b, hbc.trans hc⟩
  let c' : Fin n := ⟨c, hc⟩
  have lo : entry a b s ≤ u := by
    simpa [R, a', b', hab] using mem_iInter.mp hmem (a',b')
  have hi : t ≤ entry c b s := by
    simpa [R, c', b', hbc.not_gt] using mem_iInter.mp hmem (c',b')
  change entry a b s + (t-u) ≤ entry c b s
  linarith

lemma pred_support (he : Exchangeable μ) (i j : ℕ) {S : Set ℝ} (hS : MeasurableSet S) :
    ∀ᵐ s ∂μ, entry i j s ∈ S → 0 < predK μ (ctx i j s) S := by
  let B := {c | predK μ c S ≤ 0}
  have mB : MeasurableSet B :=
    measurableSet_le ((predK μ).measurable_coe hS) measurable_const
  rw [ae_iff]
  simp only [Classical.not_imp, not_lt]
  change μ (entry i j ⁻¹' S ∩ ctx i j ⁻¹' B) = 0
  rw [inter_comm, ← setLIntegral_preimage_condDistrib (mctx _ _) (mentry _ _).aemeasurable hS mB,
    ← predK_eq he]
  apply lintegral_eq_zero_of_ae_eq_zero
  exact (ae_restrict_mem (mctx _ _ mB)).mono fun _ hs ↦ le_antisymm hs bot_le

lemma deterministic_bit (he : Exchangeable μ) (hs : Stable μ) (t : ℝ) :
    ∃ b : Ctx → Bool, Measurable b ∧ ∀ᵐ s ∂μ,
      threshold t (sample s) = fun i j ↦ b (ctx i j s) := by
  let b (c : Ctx) : Bool := if 0 < predK μ c (Ici t) then true else false
  refine ⟨b, measurable_const.ite (measurableSet_lt measurable_const
    ((predK μ).measurable_coe measurableSet_Ici)) measurable_const, ?_⟩
  simp only [funext_iff, ae_all_iff]
  intro i j
  filter_upwards [pred_support he i j (S := Ici t) measurableSet_Ici,
    ae_all_iff.mpr fun q : ℚ ↦ pred_support he i j (S := Iic q) measurableSet_Iic,
    ae_all_iff.mpr fun q : {q : ℚ // (q : ℝ) < t} ↦ no_pair he hs i j q.2] with s hi lo sep
  change decide (t ≤ entry i j s) = _
  by_cases h : t ≤ entry i j s
  · simp [b, h, hi h]
  · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_of_not_ge h)
    have hn : ¬ 0 < predK μ (ctx i j s) (Ici t) := fun e ↦ sep ⟨q,hq'⟩ ⟨lo q hq.le, e⟩
    simp [b, h, hn]

end OAI.Probability.Langlands.GridSpectrum
