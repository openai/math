module

public import OAI.NumberTheory.Langlands.BTProduct
public import OAI.NumberTheory.Langlands.BT.AptAPI
public import OAI.NumberTheory.Langlands.ScoreRealize
public import OAI.Combinatorics.Langlands.UpperCodes.GridCode

/-!
# A plate criterion: complements separating incomparables
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Prism

open MeasureTheory Set Filter

variable {B : Type*} [CompleteLattice B] [Ranked B]
  {Y : Type*} [Lattice Y] [Ranked Y] [BT Y]
  {y : Y} {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω]

/-- A two-sided event whose complements specialize disjointly.
These form a sigma algebra. -/
structure Splits (Q : Prism B y) (G : Grid Ω B) (s : Set Ω) : Prop where
  upper : UpperEvent s
  lower : UpperEvent sᶜ
  zero (w : PosReal) : rk (Q.rect w (G.cut s) ⊓ Q.rect w (G.cut sᶜ)) = 0

variable {Q : Prism B y} {G : Grid Ω B} {s t : Set Ω}

lemma Splits.compl (h : Q.Splits G s) : Q.Splits G sᶜ where
  upper := h.lower
  lower := by simpa using h.upper
  zero w := by rw [compl_compl, inf_comm]; exact h.zero w

variable (Q G) (w : PosReal)

private lemma mono (hs : UpperEvent s) (ht : UpperEvent t) (h : s ⊆ t) :
    Q.rect w (G.cut s) ≤ Q.rect w (G.cut t) := Q.rect_mono _ (G.cut_mono hs ht h)

private lemma val (hs : UpperEvent s) : rk (Q.rect w (G.cut s)) = G.law.real s :=
  (Q.rk_rect ..).trans (G.rk_cut hs)

private lemma split_of_cover (hs : UpperEvent s) (hs' : UpperEvent sᶜ)
    (hc : ∀ w : PosReal, Q.rect w (G.cut univ) ≤
      Q.rect w (G.cut s) ⊔ Q.rect w (G.cut sᶜ)) :
    Q.Splits G s where
  upper := hs
  lower := hs'
  zero w := by
    have eq := le_antisymm (sup_le
      (mono Q G w hs .univ (subset_univ _)) (mono Q G w hs' .univ (subset_univ _))) (hc w)
    have e := rk_sup_add_rk_inf (Q.rect w (G.cut s)) (Q.rect w (G.cut sᶜ))
    rw [eq,val Q G w .univ,val Q G w hs,val Q G w hs',measureReal_add_measureReal_compl hs.meas] at e
    exact (add_eq_left.mp e)

variable {Q G}

lemma Splits.split (hs : Q.Splits G s) (ht : UpperEvent t) :
    Q.rect w (G.cut t) = Q.rect w (G.cut (t ∩ s)) ⊔ Q.rect w (G.cut (t ∩ sᶜ)) := by
  have hp := ht.inter hs.upper
  have hn := ht.inter hs.lower
  symm
  refine eq_of_le_of_rk_ge (sup_le (mono Q G w hp ht inter_subset_left)
    (mono Q G w hn ht inter_subset_left)) ?_
  apply le_trans _ (add_le_of_nonpos_right ((rk_mono (inf_le_inf
    (mono Q G w hp hs.upper inter_subset_right)
    (mono Q G w hn hs.lower inter_subset_right))).trans (hs.zero w).le))
  rw [rk_sup_add_rk_inf,val Q G w hp,val Q G w hn,val Q G w ht]
  exact (measureReal_inter_add_sdiff hs.upper.meas).ge

lemma Splits.cover (hs : Q.Splits G s) :
    Q.rect w (G.cut univ) = Q.rect w (G.cut s) ⊔ Q.rect w (G.cut sᶜ) := by
  simpa using hs.split w .univ

lemma Splits.empty : Q.Splits G ∅ :=
  split_of_cover _ _ .empty (by simp) (fun _ => by rw [compl_empty]; exact le_sup_right)

lemma Splits.union (hs : Q.Splits G s) (ht : Q.Splits G t) : Q.Splits G (s ∪ t) := by
  have hp := hs.upper.union ht.upper
  apply split_of_cover _ _ hp (by rw [compl_union]; exact hs.lower.inter ht.lower)
  intro v
  rw [hs.cover v, ht.split v hs.lower, compl_union]
  exact sup_le
    ((mono Q G v hs.upper hp subset_union_left).trans le_sup_left)
    (sup_le ((mono Q G v (hs.lower.inter ht.upper) hp
      (inter_subset_right.trans subset_union_right)).trans le_sup_left)
      le_sup_right)

private lemma split_inc {u : ℕ → Set Ω} (hm : Monotone u)
    (et : t = ⋃ n, u n) (hp : UpperEvent t) (hn : UpperEvent tᶜ)
    (hu : ∀ n, UpperEvent (u n))
    (hz : ∀ n v, rk (Q.rect v (G.cut (u n)) ⊓ Q.rect v (G.cut tᶜ)) ≤ 0) :
    Q.Splits G t := by
  apply split_of_cover _ _ hp hn
  intro v
  apply ge_of_eq (eq_of_le_of_rk_ge (sup_le
    (mono Q G v hp .univ (subset_univ _)) (mono Q G v hn .univ (subset_univ _))) ?_)
  have ht : Tendsto (fun n => G.law.real (u n)) atTop (nhds (G.law.real t)) :=
    et.symm ▸
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hm)
  rw [val Q G v .univ, ← measureReal_add_measureReal_compl hp.meas]
  apply le_of_tendsto' (ht.add_const _)
  intro n
  rw [← val Q G v (hu n), ← val Q G v hn, ← rk_sup_add_rk_inf]
  exact (add_le_of_nonpos_right (hz n v)).trans (rk_mono (sup_le_sup
    (mono Q G v (hu n) hp (by rw [et]; exact subset_iUnion ..)) le_rfl))

private lemma Splits.inc {u : ℕ → Set Ω} (hm : Monotone u)
    (hu : ∀ n, Q.Splits G (u n)) : Q.Splits G (⋃ n, u n) := by
  let t := ⋃ n, u n
  have hp : UpperEvent t := by
    refine ⟨.iUnion (fun n => (hu n).upper.meas), ?_⟩
    intro x y hxy hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n,(hu n).upper.upper hxy hn⟩
  have hn : UpperEvent tᶜ := by
    refine ⟨hp.meas.compl, ?_⟩
    intro x y hxy hx hy
    obtain ⟨n,hy⟩ := mem_iUnion.mp hy
    exact (hu n).lower.upper hxy (fun h => hx (mem_iUnion.mpr ⟨n,h⟩)) hy
  apply split_inc hm rfl hp hn (fun n => (hu n).upper)
  intro n v
  exact (rk_mono (inf_le_inf_left _
    (mono Q G v hn (hu n).lower (compl_subset_compl.mpr (subset_iUnion ..))))).trans
    ((hu n).zero v).le

lemma Splits.iUnion {u : ℕ → Set Ω}
    (hu : ∀ n, Q.Splits G (u n)) : Q.Splits G (⋃ n, u n) := by
  rw [← iUnion_accumulate]
  apply Splits.inc (monotone_accumulate)
  intro n
  induction n with
  | zero => simpa using hu 0
  | succ n ih => rw [accumulate_succ]; exact ih.union (hu _)

variable (Q G)

/-- The σ-algebra of two-sided events with specializing complement. -/
@[instance_reducible]
def splitSigma : MeasurableSpace Ω where
  MeasurableSet' := Q.Splits G
  measurableSet_empty := .empty
  measurableSet_compl _ := Splits.compl
  measurableSet_iUnion _ := Splits.iUnion

private lemma inter_of_forks (hs : UpperEvent s) (ht : UpperEvent t)
    {c} (hc : Q.Splits G c) (hl : (s ∪ t) ∩ c ⊆ s) (hr : (s ∪ t) ∩ cᶜ ⊆ t) :
    Q.rect w (G.cut (s ∩ t)) = Q.rect w (G.cut s) ⊓ Q.rect w (G.cut t) := by
  have hu := hs.union ht
  have hi := hs.inter ht
  apply eq_of_le_of_rk_ge (le_inf (mono Q G w hi hs inter_subset_left)
    (mono Q G w hi ht inter_subset_right))
  have e : Q.rect w (G.cut (s ∪ t)) = Q.rect w (G.cut s) ⊔ Q.rect w (G.cut t) := by
    refine le_antisymm ?_ (sup_le (mono Q G w hs hu subset_union_left)
      (mono Q G w ht hu subset_union_right))
    rw [hc.split w hu]
    exact sup_le_sup (mono Q G w (hu.inter hc.upper) hs hl) (mono Q G w (hu.inter hc.lower) ht hr)
  apply le_of_eq
  rw [← add_right_inj (rk (Q.rect w (G.cut s) ⊔ Q.rect w (G.cut t)))]
  rw [rk_sup_add_rk_inf, ← e]
  simp only [Q.rk_rect,G.cut_union hs ht,G.cut_inter hs ht,rk_sup_add_rk_inf]

open Combinatorics.Langlands.UpperCodes

section
variable [StandardBorelSpace Ω]

/-- If the test bits separate incomparable alternatives, and specialize
as complements, then the whole passive grid specializes. -/
lemma carries_of_separating {ι : Type*} [Countable ι] (f : ι → Set Ω)
    (hf : ∀ i, Q.Splits G (f i))
    (sep : ∀ x y, (∀ i, x ∈ f i ↔ y ∈ f i) → x ≤ y ∨ y ≤ x) :
    Q.Carries G := by
  constructor
  intro v s t hs ht
  have hd : Disjoint (code f '' (s \ t)) (code f '' (t \ s)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨z,hz,e⟩
    rcases sep x z (fun i => by rw [← code_eq_true,← code_eq_true,e]) with h|h
    · exact hz.2 (hs.upper h hx.1)
    · exact hx.2 (ht.upper h hz.1)
  have hm := measurable_code (fun i => (hf i).upper.meas)
  obtain ⟨u,hu,hv,hμ⟩ := ((hs.meas.diff ht.meas).analyticSet_image hm).measurablySeparable
    ((ht.meas.diff hs.meas).analyticSet_image hm) hd
  have hc : Q.Splits G (code f ⁻¹' u) := by
    have : Measurable[Q.splitSigma G] (code f) := by
      let := Q.splitSigma G
      exact measurable_code hf
    exact this hμ
  apply inter_of_forks Q G v hs ht hc
  · rintro x ⟨hx|hx, hc⟩
    · exact hx
    · by_contra hn
      exact Set.disjoint_left.mp hv ⟨x,⟨hx,hn⟩,rfl⟩ hc
  · rintro x ⟨hx|hx, hc⟩
    · by_contra hn
      exact hc (hu ⟨x,⟨hx,hn⟩,rfl⟩)
    · exact hx

end

private lemma sends_bound (w : PosReal)
    {F : Score B} {f : Ω → ℝ} (hf : G.Realizes F f)
    {x} (hx : Q.Sends F x) (hs : UpperEvent s) (b : ℝ)
    (h : ∀ ω ∈ s, b + w ≤ f ω) :
    (Q.rect w (G.cut s)).val.val ≤ shift x (-b) ⊔ y := by
  have hm : G.cut s ≤ F.ge (b+w) := (hf.cut_ge _).symm ▸
    G.cut_mono hs (hf.event_ge _) (fun ω => h ω)
  refine le_trans (show (Q.rect w (G.cut s)).val.val ≤ (Q.rect w _).val.val
    from Q.rect_mono w hm) ?_
  have he := (hx b).1 (mem_range_self (b+w))
  have pos : 0 < (b+w)-b := by rw [add_sub_cancel_left]; exact w.property
  rw [strip,dite_eq_left pos] at he
  change (fun v => shift (Q.rect v (F.ge (b+w))).val.val b ≤ x ⊔ shift y b) ⟨_,pos⟩ at he
  rw [show (⟨_,pos⟩ : PosReal) = w from Subtype.ext (add_sub_cancel_left ..)] at he
  rwa [shift_le_iff,shift_sup,shift_shift,add_neg_cancel,shift_zero] at he

open BT

variable [MetricSpace Y]

/-- A line seen from the prism origin. Only the opposed pair test is needed. -/
def Travels (f : Ω → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ F H x z,
    G.Realizes F (fun ω => a * f ω) ∧ G.Realizes H (fun ω => -a * f ω)
    ∧ Q.Sends F x ∧ Q.Sends H z ∧ interp x z (1/2) = y

variable [BTMetric Y] [Flat Y]

private lemma no_cross (x z : Y) (hy : interp x z (1/2) = y) :
    (x ⊔ y) ⊓ (z ⊔ y) ≤ y := by
  let m := (0 : Ramp).mix .id (1/2)
  have le : (0 ⊔ m) ⊓ (Ramp.id ⊔ m) ≤ m := by
    intro t
    simp only [m,Ramp.inf_apply,Ramp.sup_apply,Ramp.mix_apply (t := 1/2) (ht := by norm_num)
      (ht' := by norm_num), Ramp.zero_apply,Ramp.id_apply]
    rcases le_total t 0 with h|h
    · exact inf_le_right.trans (sup_le (by linarith) le_rfl)
    · exact inf_le_left.trans (sup_le (by linarith) le_rfl)
  rw [interp_eq_apt] at hy
  change apt x z m = y at hy
  simpa only [apt_inf,apt_sup,apt_zero,apt_id,hy] using monotone_apt x z le

variable {Q G} {f : Ω → ℝ}

lemma Travels.splits (h : Q.Travels G f) (c : ℝ) : Q.Splits G {ω | c < f ω} := by
  obtain ⟨F,H,_,_,hF,hH,-⟩ := h 1 one_pos
  have hp : UpperEvent {ω | c < f ω} := by simpa using hF.event_gt c
  have hn : UpperEvent ({ω | c < f ω}ᶜ) := by
    simpa [compl_ofPred] using hH.event_ge (-c)
  obtain ⟨d,anti,hc,ht⟩ := exists_seq_strictAnti_tendsto c
  let u n := {ω | d n ≤ f ω}
  have hm : Monotone u := fun _ _ le _ hu => (anti.antitone le).trans hu
  have et : {ω | c < f ω} = ⋃ n, u n := by
    ext ω
    simp only [u,mem_ofPred_eq,mem_iUnion]
    exact ⟨fun h => (ht.eventually (ge_mem_nhds h)).exists,
      fun ⟨n,hn⟩ => (hc n).trans_le hn⟩
  have hu (n) : UpperEvent (u n) := by simpa [u] using hF.event_ge (d n)
  apply split_inc hm et hp hn hu
  intro n v
  let a := 2*(v:ℝ)/(d n-c)
  have ha : 0 < a := div_pos (mul_pos (by norm_num) v.property) (sub_pos.mpr (hc n))
  have ea : a * (d n-c) = 2 * v := div_mul_cancel₀ _ (sub_pos.mpr (hc n)).ne'
  obtain ⟨_,_,x,z,hx,hz,sx,sz,e⟩ := h a ha
  let b := a*c + v
  have l := sends_bound Q G v hx sx (hu n) b (fun ω (hw : d n ≤ f ω) => by
    unfold b
    linarith [mul_le_mul_of_nonneg_left hw ha.le])
  have r := sends_bound Q G v hz sz hn (-b) (fun ω (hw : ¬ c < f ω) => by
    unfold b
    linarith [mul_le_mul_of_nonneg_left (not_lt.mp hw) ha.le])
  apply le_of_mul_le_mul_left _ v.property
  rw [BTWin.len_eq,mul_zero]
  apply sub_nonpos.mpr
  apply rk_mono
  apply (inf_le_inf l r).trans
  apply no_cross
  rw [interp_shift_shift x z (by norm_num) (by norm_num), e]
  convert shift_zero y using 2
  ring

variable [StandardBorelSpace Ω]

/-- Lines traveling in the target give preservation if they distinguish
every pair of incomparable alternatives. -/
lemma carries_of_lines {ι : Type*} [Countable ι] (l : ι → Ω → ℝ)
    (hl : ∀ i, Q.Travels G (l i))
    (sep : ∀ x y, (∀ i, l i x = l i y) → x ≤ y ∨ y ≤ x) :
    Q.Carries G := by
  refine carries_of_separating _ _ (fun p : ι × ℚ => {ω | p.2 < l p.1 ω})
    (fun _ => (hl _).splits _) (fun x y h => sep x y fun i => ?_)
  have e (q : ℚ) : q < l i x ↔ q < l i y := h (i,q)
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt|lt
  · obtain ⟨q,hx,hy⟩ := exists_rat_btwn lt
    exact hx.asymm ((e q).mpr hy)
  · obtain ⟨q,hy,hx⟩ := exists_rat_btwn lt
    exact hy.asymm ((e q).mp hx)

end OAI.NumberTheory.Langlands.Prism
