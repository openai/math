module

public import OAI.Probability.Langlands.WeightedSep.Costs
import OAI.Probability.Langlands.WeightedSep.Pad
import OAI.Probability.Langlands.WeightedSep.Compress
import OAI.Probability.Langlands.WeightedSep.Blend
import OAI.Probability.Langlands.WeightedSep.Compare

/-!
# Packing requests on slots, then passing to arbitrary dimensions
-/

noncomputable section

namespace OAI.Probability.Langlands.WeightedSep

open NumberTheory.Langlands

open Filter Score Real Separation

universe u v

variable {ε : ℝ} {j L T : ℕ} {P : ClassPred.{u}}

/-- Extend finitely many pairs to a test list. -/
theorem list_gates (g : ∀ i : Fin T, Mode → Gate L (j + (i.val+1))) :
    ∃ s : ∀ n, Finset (Gate L n), (∀ n, (s n).card ≤ 2) ∧ ∀ i m, g i m ∈ s _ := by
  classical
  have h (n : ℕ) : ∃ s : Finset (Gate L n), s.card ≤ 2 ∧
      ∀ i m (e : j + (i.val+1) = n), (e ▸ g i m : Gate L n) ∈ s := by
    by_cases h : ∃ i : Fin T, j + (i.val+1) = n
    · obtain ⟨i,rfl⟩ := h
      refine ⟨{g i .score, g i .bit}, (Finset.card_insert_le ..).trans (by simp), ?_⟩
      intro k m e
      have : k = i := by omega
      subst k
      cases m <;> simp
    · exact ⟨∅, by simp, fun i _ e => (h ⟨i,e⟩).elim⟩
  choose s h₁ h₂ using h
  exact ⟨s,h₁,fun i m => h₂ _ i m rfl⟩

theorem size_words (L j : ℕ) : Nat.card (Words L j) = (2^L)^j := by
  rw [Nat.card_eq_fintype_card, card_words, mul_comm, pow_mul]

/-- Pack a batch per bucket, subject to width budget. -/
theorem slots (hp : UniformNormal P) (hj : 0 < j) (T : ℕ) (hε : 0 < ε) :
    ∀ᶠ L in atTop,
      ∀ (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C], P C →
      ∀ (A : Fin T → Type v) [∀ i, Fintype (A i)]
        (r : ∀ i, A i → Test (Words L j)),
      (∀ i, ∑ k, (r i k).width ≤ (2^L)^i.val) →
      ∃ E : C, ∃ F : WordScore L j E, Good ε F ∧
        ∀ i k m, (r i k).cost m F ≤ price m ((i.val+1 : ℝ)/j) + ε := by
  let δ := ε/3
  have hd : 0 < δ := by unfold δ; positivity
  have hl : ∀ᶠ L : ℕ in atTop, 4/δ ≤ (2:ℝ)^L :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
      (eventually_ge_atTop _)
  filter_upwards [hl, gate_control hp hj T hd] with L hL ctrl
  intro C _ _ _ _ hC A _ r hr
  let B := Σ b : Fin T × Mode, A b.1
  let test (b : B) := r b.1.1 b.2
  let mode (b : B) := b.1.2
  let c (b : B) := price (mode b) ((b.1.1.val+1 : ℝ)/j)
  suffices ∃ E : C, ∃ F : WordScore L j E, Good δ F ∧
      ∀ b, (test b).cost (mode b) F ≤ c b + ε by
    obtain ⟨E,F,hf,h⟩ := this
    exact ⟨E,F,hf.weaken (by unfold δ; linarith),fun i k m => h ⟨⟨i,m⟩,k⟩⟩
  refine minimax test mode (p := fun b => c b + δ + δ)
    (fun _ => by dsimp [δ]; linarith only [hε]) ?_
  intro w hw
  have budget (i : Fin T) : 4 * ∑ k, ((r i k).width : ℝ) ≤
      Nat.card (Words L (i.val+1)) * δ := by
    have h : ∑ k, ((r i k).width : ℝ) ≤ (2^L)^i.val := by exact_mod_cast hr i
    rw [size_words, pow_succ]
    push_cast
    rw [mul_assoc, mul_comm (4:ℝ)]
    exact mul_le_mul h ((div_le_iff₀ hd).mp hL) (by norm_num) (by positivity)
  choose g hg using fun (i : Fin T) (m : Mode) =>
    compress C (r i) _ δ (budget i) (fun k => w ⟨⟨i,m⟩,k⟩) (fun _ => hw _)
  let e (i : Fin T) := place L j (i.val+1)
  obtain ⟨s,hs,mem⟩ := list_gates (fun i m => (g i m).pull (e i) (e i))
  obtain ⟨E,F,hf,h⟩ := ctrl C hC s hs
  refine ⟨E,F,hf,?_⟩
  unfold B
  rw [Fintype.sum_sigma]
  apply Finset.sum_nonpos
  rintro ⟨i,m⟩ -
  have z := h i _ (mem i m) m
  unfold e at z
  rw [moved2_pull, reindex_tile, Equiv.symm_trans_self] at z
  exact hg i m E F _ hf m _ z

/-- Approximate weighted separation, no scalability required. -/
theorem approx_weighted (hp : UniformNormal P) (hε : 0 < ε) :
    ∀ᶠ D in atTop,
      ∀ (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C], P C →
      ∀ (K : Type) [Finite K] [Nonempty K], Nat.card K = D →
      ∀ (A : Type v) (r : A → Test K) (w : A → ℝ),
      (∀ k, 0 < w k) → (∀ s : Finset A, ∑ k ∈ s, w k ≤ 1) →
      ∃ E : C, ∃ F : Panel K E, Good ε F ∧
        ∀ k m, (r k).cost m F ≤ price m (charge D (r k).width (w k)) + ε := by
  let δ := ε/3
  have hd : 0 < δ := by unfold δ; positivity
  have de : δ + δ + δ = ε := by unfold δ; ring
  obtain ⟨B,hB,hb⟩ := Pad.threshold hd
  obtain ⟨j,hj,T,mesh⟩ := mesh_exists hd
  filter_upwards [eventually_gt_atTop 1,
    slot_exists hj hB (slots.{u,v} hp hj T hd)] with D hD slot
  obtain ⟨L,play,ha,hM,hD'⟩ := slot
  intro C _ _ _ _ hC K _ _ hK A r w hw budget
  let a := D / (2^L)^j
  obtain ⟨p⟩ : Nonempty (Pad (Words L j) K a) := by
    unfold a
    rw [← hK, ← size_words]
    exact Pad.exists_pad
  let g (k) := p.expand (r k)
  choose s hs hm using fun i : Fin T =>
    eligible ((2^L)^i.val) _ (fun k => (g k).pos) w budget
  obtain ⟨E,F,hf,h⟩ := play C hC (fun i => ↥(s i)) (fun _ k => g k)
    (fun i => by simpa only [← Finset.sum_attach (s i), Finset.attach_eq_univ] using hs i)
  have apos : 0 < a := hB.trans_le ha
  obtain ⟨h₁,h₂⟩ := hb a ha
  have hq := p.good apos hf
  refine ⟨E, p.put F, hq.weaken (by linarith only [h₁,de,hd]), ?_⟩
  intro k m
  have h1 : w k ≤ 1 := by simpa using budget {k}
  rcases mesh _ (charge_nonneg hD (r k).pos (hw k) h1) with big | ⟨i,hi,hm'⟩
  · exact ((hq.cost_cap ..).trans (big m)).trans
      (add_le_add le_rfl (by linarith only [de,hd]))
  have hmem : k ∈ s i := by
    apply hm
    rw [show (g k).width = _ from p.width (r k)]
    exact width_le hD (r k).pos (hw k) h1 hD' hM hi
  refine (p.cost_le m _ apos hf).trans ((add_le_add (h i ⟨k,hmem⟩ m) h₂).trans ?_)
  linarith only [hm' m, de]

public theorem primitive_step (hp : UniformNormal P) : Primitive P := by
  intro ε hε
  have he : ∃ δ : ℝ, 0 < δ ∧ ∀ x, 0 ≤ x → x ≤ δ → price .bit x ≤ ε/2 := by
    have hc : Continuous (price .bit) := by
      change Continuous (fun x => (2/π)*arctan (√x))
      fun_prop
    obtain ⟨d,hd,h⟩ := Metric.continuous_iff.mp hc 0 (ε/2) (by positivity)
    refine ⟨d/2,by positivity,?_⟩
    intro x hx hx'
    have h' := h x (show dist x 0 < d by rw [Real.dist_eq, sub_zero, abs_of_nonneg hx]; linarith)
    rw [show price .bit 0 = 0 by simp [price], Real.dist_eq, sub_zero] at h'
    exact (le_abs_self _).trans h'.le
  obtain ⟨δ,hd,h⟩ := he
  refine ⟨δ,hd,?_⟩
  let η := min 0.1 (ε/2)
  filter_upwards [eventually_gt_atTop 1,
    approx_weighted.{u,0} hp (show 0 < η by unfold η; positivity)] with D hD hw
  intro C _ _ _ _ hC I H _ _ _ hi small g
  have : Nonempty I := (Nat.card_pos_iff.mp (hi.symm ▸ by omega)).1
  let r : Test I := ⟨H,g⟩
  obtain ⟨E,F,hf,v⟩ := hw C hC I hi Unit (fun _ => r) (fun _ => 1) (fun _ => one_pos)
    (fun s => by simpa using s.card_le_univ)
  refine ⟨E,hf.pos,F.gt 0,?_,?_⟩
  · rw [← switch_bit]
    refine le_trans ?_ (hf.strong _)
    rw [target]
    linarith only [show η ≤ 0.1 from min_le_left ..]
  · change cutDisp r.g _ ≤ _
    rw [← Test.cost_bit]
    have hx : charge D r.width 1 ≤ δ := by
      rw [charge, div_one, div_le_iff₀ (log_pos (by exact_mod_cast hD))]
      exact small
    exact (v () _).trans (by
      linarith only [h _ (charge_nonneg hD r.pos one_pos le_rfl) hx,
        show η ≤ ε/2 from min_le_right ..])

public theorem weighted_step (hp : UniformNormal P) : Weighted.{u,v} P := by
  intro ε hε s _ hs
  let δ := min (min ε (ε^2)) (min 0.004 ((1/2-s)/5))
  have hd : 0 < δ := by have := sub_pos.mpr hs; unfold δ; positivity
  have hle : (δ ≤ ε ∧ δ ≤ ε^2) ∧ δ ≤ 0.004 ∧ δ ≤ (1/2-s)/5 := by
    rw [← le_min_iff, ← le_min_iff, ← le_min_iff]
  filter_upwards [eventually_gt_atTop 1, approx_weighted.{u,v} hp hd] with D hD hw
  intro C _ _ _ _ hC sc I r p pos budget
  have : Nonempty (Fin D) := ⟨⟨0,by omega⟩⟩
  let q (i) : Test (Fin D) :=
    haveI : Nonempty (Fin (r i).k) := ⟨⟨0,(r i).pos⟩⟩
    ⟨_,(r i).g⟩
  obtain ⟨E,F,hf,h⟩ := hw C hC (Fin D) (Nat.card_fin _) I q p pos budget
  obtain ⟨G,X,hx,hh,hl,c⟩ := hf.correct sc (show 0 < (1 : ℝ)/D by positivity)
  refine ⟨G,X,hl,hx.bound,?_,?_,(mass_bit _).symm.trans hh,?_,?_⟩
  · have : X.nd2 0 ^ 2 ≤ 1 := hx.norm
    nlinarith only [this,sq_nonneg (X.nd2 0 - 1)]
  · have hsw : 1.98 - 5*δ ≤ X.switch ^ 2 := hx.strong .score
    exact le_of_sq_le_sq (by linarith only [hsw,hle.2.1]) (nd2_nonneg ..)
  · rw [← switch_bit]
    refine le_trans ?_ (hx.strong _)
    rw [target]
    linarith only [hle.2.2]
  intro i
  let x := charge D (r i).k (p i)
  have cost (m) : (q i).cost m X ≤ price m x + δ := by
    have v := (c (q i) m).trans (h i m)
    rwa [show (q i).width = _ from Nat.card_fin _] at v
  constructor
  · have hx0 : 0 ≤ x :=
      charge_nonneg hD (r i).pos (pos _) (by simpa using budget {i})
    have sq : (r i).disp X ^ 2 ≤ 4*x/(1+x) + δ := cost .score
    change _ ≤ ε + 2*√(x/(1+x))
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_div_assoc] at sq
    linarith only [sq, sq_sqrt (show 0 ≤ x/(1+x) by positivity), hle.1.2,
      mul_nonneg hε.le (sqrt_nonneg (x/(1+x)))]
  · change cutDisp (q i).g _ ≤ ε + price .bit x
    rw [← Test.cost_bit]
    linarith only [cost .bit, hle.1.1]

end OAI.Probability.Langlands.WeightedSep
