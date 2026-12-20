module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Plant
public import OAI.NumberTheory.RankCircuits.DeskTheory.Spread
public import OAI.NumberTheory.RankCircuits.DeskTheory.Rate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

open Flow (Test Read Ctx Request)
open Kit
variable [WAPI] {k : Kit C}

omit [WAPI] in
lemma span_cases (b : Band) {t : ℝ} (ht : -1 < t) (ht' : t ≤ 0) :
    span b t ≤ 0 ∨ ∃ e : Band, Shutter b t e ∧ span b t = e.ell ∧ e ⊆ b := by
  have ht1 := ht'.trans_lt zero_lt_one
  have ha := neg_lt_iff_pos_add'.mp ht
  have hb := sub_pos.mpr ht1
  have pa := div_pos b.pos ha
  have pb := div_pos b.pos' hb
  rcases le_or_gt (b.b/(1-t)) (b.a/(1+t)) with g|g
  · exact .inl (max_le le_rfl (Real.log_nonpos (div_pos pb pa).le
      ((div_le_one pa).mpr g)))
  · let e : Band := ⟨_,_,pa,g⟩
    refine .inr ⟨e, ⟨ht,ht1,rfl,rfl⟩, max_eq_right e.ell_pos.le, Band.subset_iff.mpr ⟨?_,?_⟩⟩
    · exact (le_div_iff₀ ha).mpr (mul_le_of_le_one_right b.pos.le (by linarith))
    · exact (div_le_iff₀ hb).mpr (le_mul_of_one_le_right b.pos'.le (by linarith))

open Reel

variable {I : Type} [Fintype I] {b : I → Band} {f : I → α → 𝓞 K}

omit [WAPI] [NumberField K] in
lemma mem_array (t : ℝ) (i : I) :
    ⟨b i,f i,t,1⟩ ∈ (Config.shift t (array S b f)).sensors := by
  rw [array, map_sum,sensors_sum]
  exact Multiset.mem_sum.mpr ⟨i, Finset.mem_univ i, by rw [shift_mask]; simp [mask]⟩

namespace Estate

variable [IsGalois ℚ K] (E : Estate k) [Finite α] [Nonempty α]
include E

lemma span_lower (hb : ∀ i, (b i).b ≤ (b i).a * (v.1.val:ℝ)) (hs : Spread v f)
    {t : ℝ} (ht : -1 < t) (ht' : t ≤ 0) :
    (∑ i, span (b i) t) ≤ (fresh C α).loss (Config.shift t (array S b f)) := by
  have g : (Config.shift t (array S b f)).Good := by simp [good_array]
  rw [loss, fresh_e, ← k.desk_e (fresh_ready.upgrade g), le_sub_comm]
  have := E.grading
  have := E.probing
  apply SpreadCap.bound _ hs
  intro i
  rcases span_cases (b i) ht ht' with le | ⟨e,h,eqn,sub⟩
  · exact .inl le
  · refine .inr ⟨e, ?_, E.plant fresh_ready.toStock g (mem_array t i) h, eqn.le⟩
    obtain ⟨l,r⟩ := Band.subset_iff.mp sub
    exact r.trans ((hb i).trans (mul_le_mul_of_nonneg_right l (by positivity)))

lemma rate_lower (hb : ∀ i, (b i).b ≤ (b i).a * (v.1.val:ℝ)) (hs : Spread v f) :
    (∑ i, (b i).rate) ≤ (fresh C α).price .cold (array S b f) := by
  have g (t) : (Config.shift t (array S b f)).Good := by simp [good_array]
  rw [← Config.shift_zero (x := array S b f)]
  refine Eddy.integrate b (fun t => (fresh C α).price .cold (Config.shift t _))
    (fun t => fresh_ready.roll.nonneg (g t)) ?_
  intro s t h st t0
  have sl := fresh_ready.slope (C := C) (g s) (t-s)
  rw [Config.shift_shift,add_sub_cancel] at sl
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (E.span_lower hb hs h (st.trans t0)) (sub_nonneg.mpr st)) _) sl

lemma marker (hb : ∀ i, (b i).b ≤ (b i).a * (v.1.val:ℝ)) (hs : Spread v f) :
    ∃ x : Desk k.setup α, Marker x b f := by
  refine ⟨k.desk (mark_ready (b := b) (f := f)), ?_, ?_, ?_⟩
  · intro i
    exact E.plant fresh_ready.toStock good_array
      (by simpa using mem_array (S := S) (b := b) (f := f) 0 i) (shutter_zero _)
  · rw [k.desk_e,mark, ← fresh_e (C := C), eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
    apply le_antisymm _ (fresh_ready.array_loss (E.arena v) b f)
    simpa [span_zero] using E.span_lower hb hs (by norm_num) le_rfl
  · intro U r d hd c
    rw [k.desk_liquid]
    simpa using mark_ticket (E.rate_lower hb hs) r d hd c

end Estate

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
