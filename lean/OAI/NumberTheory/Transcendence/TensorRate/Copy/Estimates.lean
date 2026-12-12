module

public import OAI.NumberTheory.Transcendence.TensorRate.Copy.Bounds
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels
public import OAI.NumberTheory.Transcendence.TensorRate.MeanWidth

/-!
# Price-test bookkeeping

Basic sum/product accounting and testing at distortion one.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate.Copy

open Tensor OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped Classical

variable {K S T I X Y : Type} [Field K]
variable {s u : Finset S} {p : Price K S} {x y : Obj K S} {c d : ℝ}

section tensorObj
variable [Finite X]

@[simp]
lemma tensorObj_zero {L : Layout S X} {t : X → K} : tensorObj L t = 0 ↔ t = 0 := Raw.obj_zero
lemma tensorObj_ne {L : Layout S X} {t : X → K} : tensorObj L t ≠ 0 ↔ t ≠ 0 := Raw.obj_ne

lemma tensorObj_supp {L : Layout S X} {t : X → K} : (tensorObj L t).supp ⊆ L.supp :=
  Obj.supp_obj_le _

lemma tensorObj_prod [Finite Y] (L : Layout S X) (M : Layout S Y) (t : X → K) (v : Y → K) :
    tensorObj (L.prod M) (tmul t v) = tensorObj L t * tensorObj M v := rfl

lemma tensorObj_pi {D : I → Type} [Fintype I] [∀ i, Finite (D i)]
    (L : ∀ i, Layout S (D i)) (t : ∀ i, D i → K) :
    tensorObj (Layout.pi L) (tpi t) = ∏ i, tensorObj (L i) (t i) :=
  Raw.pi_obj (fun i => Raw.of (L i) (t i))

lemma tensorObj_power (L : Layout S X) (t : X → K) (n : ℕ) :
    tensorObj (L.pow n) (tpow t n) = tensorObj L t ^ n :=
  (Raw.of L t).power_obj n

lemma tensorObj_map (f : S → T) (L : Layout S X) (t : X → K) :
    tensorObj (L.map f) t = Obj.map f (tensorObj L t) := rfl

end tensorObj

lemma pull_extend {i : S → T} (hi : Function.Injective i) [Nonempty S]
    (p : Price K S) : ∃ q : Price K T, q.pull i = p := by
  obtain ⟨f,h⟩ := hi.hasLeftInverse
  refine ⟨p.pull f, ?_⟩
  ext
  rw [←Price.pull_comp, h.comp_eq_id, Price.pull_apply, Obj.map_id]

/-! ## Width and distance -/

lemma wid_nonneg (p : Price K S) (s : Finset S) : 0 ≤ wid p s := p.width_nonneg _

lemma wid_mono (p : Price K S) (hs : s ⊆ u) : wid p s ≤ wid p u := by
  apply p.width_mono
  simpa using (show (s : Set S) ⊆ u from hs)

lemma width_value (p : Price K S) [Finite I] {g : I → S} {s : Finset S}
    (h : Set.range g = s) : p.width g = wid p s := by
  apply le_antisymm <;> apply p.width_mono <;> simp [h]

lemma wid_pair [DecidableEq S] (p : Price K S) (a b : S) : wid p {a,b} = p.d a b := by
  rw [Price.d, Raw.edge_label]
  exact (width_value p (by ext; simp [eq_comm])).symm

lemma d_self (p : Price K S) (a : S) : p.d a a = 0 := by
  have h := p.colocate (Raw.edge K a a (Fin 2)).obj a
  rw [← Raw.map_obj, Raw.map_edge] at h
  exact h

lemma wid_single (p : Price K S) (a : S) : wid p {a} = 0 := by
  simpa [d_self] using wid_pair p a a

lemma wid_empty (p : Price K S) : wid p ∅ = 0 := by
  cases isEmpty_or_nonempty S with
  | inl _ => exact p.empty_sites _
  | inr h =>
    obtain ⟨a⟩ := h
    exact (wid_nonneg p ∅).antisymm' <| (wid_mono p (Finset.empty_subset _)).trans
      (wid_single p a).le

lemma price_Y (p : Price K S) (b : Bundle S) :
    p (tensorObj b.layout (b.Y K)) = b.charge (wid p) := by
  rw [Bundle.layout, Bundle.Y, tensorObj_pi, Price.prod]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← width_value p (b.coe_ends j).symm]
    exact p.label _
  · exact fun _ _ => Raw.label_ne _ _ _

/-! ## Sums and products -/

lemma fits_self (p : Price K S) (x : Obj K S) : Fits p x (p x) := fun _ => le_rfl
lemma fits_zero (p : Price K S) (c : ℝ) : Fits p 0 c := fun h => (h rfl).elim

namespace Fits

lemma mono (h : Fits p x c) (he : c ≤ d) : Fits p x d := fun z => (h z).trans he

lemma res (h : Fits p x c) (g : x.Res y) : Fits p y c :=
  fun z => (p.res g).trans (h (g.ne z))

lemma mul (h : Fits p x c) (g : Fits p y d) : Fits p (x*y) (c+d) :=
  fun z => (p.mul_le x y).trans <| add_le_add (h (left_ne_zero_of_mul z))
    (g (right_ne_zero_of_mul z))

lemma cancel {y : Obj K S} (h : Fits p (x*y) c) (hy : y ≠ 0) :
    Fits p x (c - p y) :=
  fun z => le_sub_iff_add_le.mpr (p.mul z hy ▸ h (mul_ne_zero z hy))

lemma apply (h : Fits p x c) (he : 0 ≤ c) : p x ≤ c := by
  by_cases z : x = 0
  · simpa [z]
  · exact h z

lemma pow (h : Fits p x c) (n : ℕ) : Fits p (x^n) (n*c) := by
  intro z
  cases n with
  | zero => simp
  | succ n =>
    rw [p.pow]
    gcongr
    exact h (right_ne_zero_of_mul (pow_succ x n ▸ z))

lemma prod [Fintype I] {x : I → Obj K S} {c : I → ℝ}
    (h : ∀ i, Fits p (x i) (c i)) :
    Fits p (∏ i, x i) (∑ i, c i) :=
  fun z => (p.prod_le _ _).trans (Finset.sum_le_sum fun i hi =>
    h i (Finset.prod_ne_zero_iff.mp z i hi))

lemma sum [Finite X] [Fintype I] {L : Layout S X} {t : I → X → K}
    (h : ∀ i, Fits p (tensorObj L (t i)) c) (hL : L.supp ⊆ s) :
    Fits p (tensorObj L (∑ i, t i)) (c + wid p s * bits I) := by
  intro z
  have : Nonempty I := by
    by_contra! hi
    simp at z
  obtain ⟨i,zi,g⟩ := p.sum_hit L t ((↑) : s → S) (by simpa) z
  exact g.trans (add_le_add_left (h i zi) _)

lemma scale (h : Fits p x c) (r) (hr : 0 ≤ r) : Fits (p.scale r hr) x (r*c) :=
  fun z => mul_le_mul_of_nonneg_left (h z) hr

lemma unscale {r} (hr : 0 < r) (h : Fits (p.scale r hr.le) x (r*c)) :
    Fits p x c :=
  fun z => le_of_mul_le_mul_left (h z) hr

end Fits

lemma fits_pull {f : S → T} {p : Price K T} :
    Fits (p.pull f) x c ↔ Fits p (Obj.map f x) c := by simp [Fits]

lemma Cost.mul {w} (h : Cost w s x c) (g : Cost w s y d) :
    Cost w s (x*y) (c+d) :=
  fun p hp => (h p hp).mul (g p hp)

lemma Cost.res {w} (h : Cost w s x c) (g : x.Res y) : Cost w s y c :=
  fun p hp => (h p hp).res g

lemma Uniform.lipschitz [Dist S] (h : Uniform s x c) {r} (hr : 0 < r)
    (hLip : ∀ a ∈ s, ∀ b ∈ s, p.d a b ≤ r * dist a b) :
    Fits p x (r*c) := by
  apply Fits.unscale (inv_pos.mpr hr)
  rw [inv_mul_cancel_left₀ hr.ne']
  exact h _ fun a ha b hb => (inv_mul_le_iff₀ hr).mpr (hLip a ha b hb)

/-! ## Distortion -/

lemma distort_scale (w) (s : Finset S) (p : Price K S) (r hr) :
    distortion w s (p.scale r hr) = r * distortion w s p := by
  simp only [distortion, wid, Price.width_scale, mul_div_assoc]
  rw [Finset.mul₀_sup' hr]

variable [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S]

lemma two_W_pos (hs : 1 < s.card) : 0 < W s := by
  obtain ⟨a,ha,b,hb,h⟩ := Finset.one_lt_card.mp hs
  exact (show 0 < W {a,b} by rw [W_pair]; exact dist_pos.mpr h).trans_le <|
    W_mono (by simp [Finset.insert_subset_iff, ha,hb])

omit [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [MeasurableSpace S] [BorelSpace S] in
lemma two_of_wid_pos (hs : 0 < wid p s) : 1 < s.card := by
  rcases s.eq_empty_or_nonempty with rfl|ne
  · simp [wid_empty] at hs
  apply lt_of_le_of_ne (Finset.card_pos.mpr ne)
  intro e
  obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp e.symm
  simp [wid_single] at hs

omit [BorelSpace S] in
lemma ratio_le (p : Price K S) (hu : u ⊆ s) : wid p u / W u ≤ distortion W s p :=
  Finset.le_sup' (fun t => wid p t / W t) (Finset.mem_powerset.mpr hu)

lemma distortion_nonneg (p : Price K S) (s : Finset S) : 0 ≤ distortion W s p :=
  (div_nonneg (wid_nonneg p s) (W_nonneg _)).trans (ratio_le p (by rfl))

lemma distortion_fee (p : Price K S) (hu : u ⊆ s) : wid p u ≤ distortion W s p * W u := by
  rcases le_or_gt (wid p u) 0 with h|h
  · exact h.trans (mul_nonneg (distortion_nonneg ..) (W_nonneg _))
  exact (div_le_iff₀ (two_W_pos (two_of_wid_pos h))).mp (ratio_le p hu)

lemma distortion_d (p : Price K S) {a b : S} (ha : a ∈ s) (hb : b ∈ s) :
    p.d a b ≤ distortion W s p * dist a b := by
  rw [← wid_pair, ← W_pair]
  exact distortion_fee p (by simp [Finset.insert_subset_iff, ha,hb])

omit [BorelSpace S] in
lemma distortion_hit (h : 0 < distortion W s p) :
    ∃ u ⊆ s, 0 < wid p u ∧ distortion W s p = wid p u / W u := by
  obtain ⟨u,hu,e⟩ := Finset.exists_mem_eq_sup' (Finset.powerset_nonempty s)
    (fun u => wid p u / W u)
  refine ⟨u,Finset.mem_powerset.mp hu, ?_, e⟩
  by_contra! g
  have := h.trans_eq e
  simp [(wid_nonneg p u).antisymm' g] at this

lemma distortion_pos_iff : 0 < distortion W s p ↔ 0 < wid p s := by
  constructor
  · intro h
    obtain ⟨u,hu,g,_⟩ := distortion_hit h
    exact g.trans_le (wid_mono p hu)
  · intro h
    exact pos_of_mul_pos_left (h.trans_le (distortion_fee p (by rfl))) (W_nonneg s)

lemma distortion_test (h : wid p s = 1) :
    0 < distortion W s p ∧
      (∀ a ∈ s, ∀ b ∈ s, p.d a b ≤ distortion W s p * dist a b) ∧
      (∃ u ⊆ s, 2 ≤ u.card ∧ distortion W s p = wid p u / W u) := by
  have d := distortion_pos_iff.mpr (h.symm ▸ zero_lt_one)
  obtain ⟨u,hu,g,e⟩ := distortion_hit d
  exact ⟨d,fun _ ha _ hb => distortion_d p ha hb, u,hu,two_of_wid_pos g,e⟩

omit [BorelSpace S] in
lemma Cost.distorted (h : Cost W s x c) (hp : 0 < distortion W s p) :
    Fits p x (distortion W s p * c) := by
  apply Fits.unscale (inv_pos.mpr hp)
  rw [inv_mul_cancel_left₀ hp.ne']
  apply h
  rw [distort_scale, inv_mul_cancel₀ hp.ne']

lemma units :
    Cost W s x c ↔ ∀ p, wid p s = 1 → Fits p x (distortion W s p * c) := by
  refine ⟨fun h _ hp => h.distorted (distortion_test hp).1, ?_⟩
  intro h p hp
  have hw : 0 < wid p s := distortion_pos_iff.mp (by rw [hp]; exact zero_lt_one)
  have r := inv_pos.mpr hw
  apply Fits.unscale r
  specialize h (p.scale _ r.le) (inv_mul_cancel₀ hw.ne')
  rwa [distort_scale,hp,mul_one] at h

-- Shorter notation for the test condition.
abbrev Test (s : Finset S) (p : Price K S) := distortion W s p = 1

lemma Test.fee (hp : Test s p) (hu : u ⊆ s) : wid p u ≤ W u := by
  simpa only [hp,one_mul] using distortion_fee p hu

lemma Test.short (hp : Test s p) : ShortOn s p := by
  intro a ha b hb
  simpa only [hp,one_mul] using distortion_d p ha hb

lemma Test.ideal (hp : Test s p) {b : Bundle S} (hb : b.On s) :
    p (tensorObj b.layout (b.Y K)) ≤ b.charge W := by
  rw [price_Y]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (hp.fee (hb.ends j)) (bits_nonneg _)

lemma Cost.sum [Finite X] [Fintype I] {L : Layout S X} {t : I → X → K}
    (h : ∀ i, Cost W s (tensorObj L (t i)) c) (hu : u ⊆ s) (hL : L.supp ⊆ u) :
    Cost W s (tensorObj L (∑ i, t i)) (c + W u * bits I) := by
  intro p hp
  exact (Fits.sum (fun i => h i p hp) hL).mono (by
    gcongr
    · exact bits_nonneg _
    · exact Test.fee hp hu)

lemma Uniform.cost (h : Uniform s x c) (hs : s ⊆ u) :
    Cost W u x c := fun p hp =>
  h p fun a ha b hb => Test.short hp a (hs ha) b (hs hb)

end OAI.NumberTheory.Transcendence.TensorRate.Copy
