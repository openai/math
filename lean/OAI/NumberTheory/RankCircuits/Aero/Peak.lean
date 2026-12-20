module

public import OAI.NumberTheory.RankCircuits.Aero.Case

/-! # Highest box play -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


section replicate

variable {R I : Type} {P : Market R L} [Fintype I]

@[gcongr] lemma repeatBy_le {x y : Ledger P α} (h : x ≤ y) :
    repeatBy I x ≤ repeatBy I y := (repeatBy I).monotone' h

lemma repeatBy_nn {x : Ledger P α} (h : 0 ≤ x) : 0 ≤ repeatBy I x :=
  by simpa using repeatBy_le (I:=I) h

@[simp] lemma repeatBy_coin (c : ℝ) :
    repeatBy I (coin c : Ledger P α) = coin (Fintype.card I * c) := by
  simp [repeatBy_apply, ← nsmul_eq_mul]

lemma pre_repeatBy (g : β → α) (x : Ledger P α) :
    pre (fun b => g ∘ b) (repeatBy I x) = repeatBy I (pre g x) := by
  simp [repeatBy_apply, pre_pre,Function.comp_def]

end replicate


variable {P : Market S.Site L} {σ : K →+* L} {M : Mesh} {t : ℝ}

private def Thin (x : Ledger P α) : Prop :=
  ∃ X : Type, Finite X ∧ ∃ L : Layout S.Site X, ∃ f c, x = post P L f + coin c

private lemma thin_add {x y : Ledger P α} (hx : Thin x) (hy : Thin y) : Thin (x+y) := by
  obtain ⟨_,_,_,_,_,rfl⟩ := hx
  obtain ⟨_,_,_,_,_,rfl⟩ := hy
  rw [add_add_add_comm,post_add,← map_add]
  exact ⟨_,inferInstance,_,_,_,rfl⟩


private lemma thin_post {X} [Finite X] (L : Layout S.Site X) (f) :
    Thin (post P L f : Ledger P α) := ⟨X,inferInstance,L,f,0,by simp⟩

variable [Finite α] [Nonempty α] {x : Config S K α}

private lemma thin_box {u} (hu : u ∈ boxes P σ M n t x) : Thin u := by
  induction x using Config.induction_on generalizing u
  case zero => simp at hu; rw [hu,← post_zero]; exact thin_post ..
  case record => simp at hu; rw [hu,repeatBy_stamp]; exact thin_post ..
  case add h g =>
    rw [map_add] at hu
    obtain ⟨_,ha,_,hb,rfl⟩ := hu
    exact thin_add (h ha) (g hb)
  case mask =>
    rw [boxes_sensor] at hu
    obtain ⟨_,rfl⟩ := hu
    unfold packet wave
    exact ⟨_, inferInstance,_,_,_, rfl⟩


/-- Highest play per copy. -/
def peak (P : Market S.Site L) (σ : K →+* L) (M : Mesh) (n : ℕ) (t : ℝ)
    (x : Config S K α) : ℝ :=
  (⨆ u ∈ boxes P σ M n t x, cost u).toReal / n


lemma peak_max (hn : 0 < n) (hx : x.Sep) :
    IsGreatest (cost '' boxes P σ M n t x) (((n:ℝ) * peak P σ M n t x : ℝ) : EReal) := by
  obtain ⟨u,hu,high⟩ := Set.exists_max_image (boxes P σ M n t x) cost (boxes_finite _)
    ⟨_,base_mem_boxes x⟩
  have hlo : 0 ≤ cost u := by
    refine le_trans ?_ (high _ (base_mem_boxes x))
    rw [cost_repeatBy]
    exact nsmul_nonneg (cost_notes hx) _
  have hhi : cost u ≠ ⊤ := by
    let := Fintype.ofFinite α
    obtain ⟨X,_,L,f,c,rfl⟩ := thin_box hu
    rw [cost_coin,cost_post]
    exact EReal.add_ne_top (embedBot_ne_top _) (EReal.coe_ne_top _)
  rw [peak, mul_div_cancel₀ _ (by positivity),
    show (⨆ u ∈ boxes P σ M n t x, cost u) = cost u from
      le_antisymm (iSup₂_le high) (le_iSup₂_of_le u hu le_rfl), EReal.coe_toReal hhi
        (ne_of_gt (lt_of_lt_of_le (by simp) hlo))]
  exact ⟨⟨_,hu,rfl⟩, by rintro _ ⟨_,hv,rfl⟩; exact high _ hv⟩

lemma peak_witness (P : Market S.Site L) (σ : K →+* L) (M : Mesh) (t : ℝ)
    (hn : 0 < n) (hx : x.Sep) :
    ∃ u ∈ boxes P σ M n t x, cost u = ↑((n:ℝ) * peak P σ M n t x) :=
  (peak_max hn hx).1

lemma le_peak (hn : 0 < n) (hx : x.Sep) {u} (hu : u ∈ boxes P σ M n t x) :
    cost u ≤ ↑((n:ℝ) * peak P σ M n t x) :=
  (peak_max hn hx).2 ⟨_,hu,rfl⟩

lemma peak_le (hn : 0 < n) (hx : x.Sep) {c : ℝ}
    (h : ∀ u ∈ boxes P σ M n t x, cost u ≤ ↑((n:ℝ)*c)) :
    peak P σ M n t x ≤ c := by
  obtain ⟨u,hu,e⟩ := peak_witness P σ M t hn hx
  exact le_of_mul_le_mul_left
    (EReal.coe_le_coe_iff.mp (e.ge.trans (h _ hu))) (by positivity)


lemma peak_nn (hn : 0 < n) (hx : x.Sep) : 0 ≤ peak P σ M n t x := by
  have h := le_peak (P:=P) (σ:=σ) (M:=M) (t:=t) hn hx (base_mem_boxes x)
  rw [cost_repeatBy] at h
  exact nonneg_of_mul_nonneg_right
    (EReal.coe_le_coe_iff.mp ((nsmul_nonneg (cost_notes hx) _).trans h))
    (by positivity)


lemma peak_mono (hn : 0 < n) (hx : x.Sep) (y : Config S K α) :
    peak P σ M n t x ≤ peak P σ M n t (x+y) := by
  apply peak_le hn hx

  intro u hu
  exact (cost_mono (le_add_of_nonneg_right (repeatBy_nn (stock_notes y).pos))).trans
    (le_peak hn hx.add (by rw [map_add]; exact Set.add_mem_add hu (base_mem_boxes y)))


variable {B : Type} {f : α → B} {p q : S.Site}

lemma box_hand {u} (hu : u ∈ boxes P σ M n t x) (h : x.Holds p f) :
    Hand u (repeatBy (Fin n) (stamp P p f)) := by
  obtain ⟨_,he,_,_,rfl⟩ := hu
  rw [Set.mem_singleton_iff] at he
  rw [he]
  exact Hand.more (Hand.map ((stock_notes _).hand.free (stock_stamp ..).pos (held h)) _)


lemma peak_free (hn : 0 < n) (hx : x.Sep) (h : x.Holds p f) :
    peak P σ M n t (x + record p f) = peak P σ M n t x := by
  refine le_antisymm (peak_le hn hx.add ?_) (peak_mono hn hx _)
  rw [map_add,boxes_record]
  rintro _ ⟨_,hu,_,he,rfl⟩
  dsimp only
  rw [Set.mem_singleton_iff.mp he,(box_hand hu h).eq]
  exact le_peak hn hx hu


lemma peak_move (hn : 0 < n) (hx : (x + record p f).Sep) :
    peak P σ M n t (x + record q f) ≤ peak P σ M n t (x + record p f) +
      P.q.dist p q * rangeLog f := by
  apply peak_le hn (by simpa [sep_iff] using hx)
  rw [map_add,boxes_record,mul_add,EReal.coe_add]

  rintro _ ⟨_,hu,_,he,rfl⟩
  rw [Set.mem_singleton_iff.mp he]
  refine (cost_mono (add_le_add le_rfl (repeatBy_le (stamp_move p q f)))).trans ?_
  rw [map_add (repeatBy _),repeatBy_coin,Fintype.card_fin,← add_assoc,cost_coin]
  exact add_le_add (le_peak hn hx (by rw [map_add,boxes_record]; exact Set.add_mem_add hu rfl)) le_rfl


variable [Finite β] [Nonempty β]


lemma boxes_pull (x : Config S K α) {g : β → α} (hg : Function.Surjective g) :
    boxes P σ M n t (pull g x) = pre (fun a => g ∘ a) '' boxes P σ M n t x := by
  induction x using Config.induction_on
  case zero => simp; rfl
  case add h g => rw [map_add,map_add,map_add,h,g,Set.image_add]
  case record => simp [pre_repeatBy]
  case mask =>
    rw [pull_mask,boxes_sensor,boxes_sensor,← Set.range_comp]
    congr 1
    funext o
    simp [packet,debit,Mesh.step,Mesh.span,Set.range_comp,hg.range_eq]
    rw [wave,wave,pre_post]
    rfl


lemma peak_pull (x : Config S K α) (e : β ≃ α) :
    peak P σ M n t (pull e x) = peak P σ M n t x := by
  have hh (u : Ledger P (Fin n → α)) : cost (pre (fun a => e ∘ a) u) = cost u :=
    cost_equiv u (Equiv.arrowCongr (.refl _) e)
  rw [peak,peak, boxes_pull x e.surjective]
  simp_rw [iSup_image,hh]


lemma peak_prod (hn : 0 < n) {y : Config S K β} (hx : x.Valid) (hy : y.Valid) :
    peak P σ M n t (x.prod y) = peak P σ M n t x + peak P σ M n t y := by
  have ee := (hx.prod hy).sep
  have he (u : Ledger P (Fin n → α)) (v : Ledger P (Fin n → β)) :
      cost (pre (fun a => Prod.fst ∘ a) u + pre (fun a => Prod.snd ∘ a) v) =
        cost u + cost v := by
    rw [← cost_prod, ← cost_equiv (pre _ u + pre _ v) (Equiv.arrowProdEquivProdArrow ..),
        map_add (pre _), pre_pre, pre_pre]
    rfl
  apply le_antisymm
  · apply peak_le hn ee
    rw [Config.prod,map_add,boxes_pull x Prod.fst_surjective,boxes_pull y Prod.snd_surjective,
        mul_add,EReal.coe_add]
    rintro _ ⟨_,⟨_,hu,rfl⟩,_,⟨_,hv,rfl⟩,rfl⟩
    exact (he _ _).le.trans (add_le_add (le_peak hn hx.sep hu) (le_peak hn hy.sep hv))
  · apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
    obtain ⟨u,hu,eu⟩ := peak_witness P σ M t hn hx.sep
    obtain ⟨v,hv,ev⟩ := peak_witness P σ M t hn hy.sep
    rw [mul_add, ← EReal.coe_le_coe_iff, EReal.coe_add, ←eu,←ev,←he]
    refine le_peak hn ee ?_
    rw [Config.prod,map_add,boxes_pull x Prod.fst_surjective,boxes_pull y Prod.snd_surjective]
    exact Set.add_mem_add ⟨_,hu,rfl⟩ ⟨_,hv,rfl⟩
