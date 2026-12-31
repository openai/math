module

public import OAI.NumberTheory.Langlands.LatticeModifications.Price

/-!
# Yaw and price calculus for Seasons
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Worth Filter Pillar
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {s : Spire l}


namespace Worth

lemma yaw_nonneg (n : ℕ) : 0 ≤ yaw n := by unfold yaw; positivity

lemma yaw_lt_one (n : ℕ) : yaw n < 1 := by
  unfold yaw
  exact (div_lt_one (by positivity)).2 (lt_add_one _)

lemma one_sub_yaw (n : ℕ) : 1 - (yaw n : ℝ) = 1 / ((n.sqrt : ℝ) + 1) := by
  unfold yaw
  push_cast
  field_simp
  ring

private lemma sqrt_tendsto :
    Tendsto (fun n : ℕ => (n.sqrt : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun m => by
    filter_upwards [eventually_ge_atTop (m*m)] with n hn
    exact Nat.le_sqrt.mpr hn)

lemma yaw_tendsto :
    Tendsto (fun n : ℕ => (yaw n : ℝ)) atTop (𝓝 1) := by
  have hz : Tendsto (fun n : ℕ => 1 - (yaw n : ℝ)) atTop (𝓝 0) := by
    simp_rw [one_sub_yaw]
    exact tendsto_const_nhds.div_atTop (sqrt_tendsto.atTop_add tendsto_const_nhds)
  simpa only [sub_sub_cancel, sub_zero] using hz.const_sub 1

end Worth

namespace Airspace

def spanR (a : Airspace s) : ℝ := (a.season 0).radius

lemma depth_eq (a : Airspace s) (n : ℕ) :
    a.depth n = ((n : ℝ) + 1) * a.spanR := (add_one_mul _ _).symm

namespace Valid

variable {a : Airspace s}

lemma spanR_pos (ha : a.Valid) : 0 < a.spanR :=
  a.fan.radius_pos (neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr ha.nonzero) ha.small))

lemma depth_pos (ha : a.Valid) (n : ℕ) : 0 < a.depth n := by
  rw [depth_eq]
  exact mul_pos (by positivity) ha.spanR_pos

lemma depth_tendsto (ha : a.Valid) : Tendsto a.depth atTop atTop := by
  rw [funext a.depth_eq]
  exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const ha.spanR_pos

lemma margin_tendsto (ha : a.Valid) :
    Tendsto (fun n => (1 - (yaw n : ℝ)) * a.depth n) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_)
    ((sqrt_tendsto.atTop_div_const (by norm_num : (0:ℝ) < 2)).atTop_mul_const ha.spanR_pos)
  rw [one_sub_yaw, depth_eq, ← mul_assoc, one_div, ← div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_right _ ha.spanR_pos.le
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have : (n.sqrt : ℝ) * n.sqrt ≤ n := by exact_mod_cast Nat.sqrt_le n
  nlinarith [sq_nonneg ((n.sqrt : ℝ) - 1)]

lemma yaw_depth_tendsto (ha : a.Valid) :
    Tendsto (fun n => (yaw n : ℝ) * a.depth n) atTop atTop :=
  yaw_tendsto.pos_mul_atTop zero_lt_one ha.depth_tendsto

end Valid
end Airspace

namespace Eagle

variable {Ω : Mask S} {e : Eagle s Ω} {n : ℕ} {a : Mask S} {x : s.Pair}

lemma coupon_of_mem (h : e.holds n (Ω ⊓ a : Mask S) x) (j : ℝ) (f : e.O.Fee) :
    e.coupon n a j f x = j*((yaw n : ℝ)*e.depth n - (e.season n).shortfall (e.pair x)) +
      f (e.site n x) := ite_eq_left h

lemma coupon_of_notMem (h : ¬ e.holds n (Ω ⊓ a : Mask S) x) (j : ℝ) (f : e.O.Fee) :
    e.coupon n a j f x = 0 := ite_eq_right h

lemma holds_ambient (h : e.holds n (Ω ⊓ a : Mask S) x) : e.holds n Ω x := by
  rcases h with ⟨⟨g, hg, eq⟩, h⟩
  exact ⟨⟨g, hg.1, eq⟩, h⟩

lemma coupon_mono {f g : e.O.Fee} (h : f ≤ g) (n : ℕ) (a : Mask S) (j : ℝ) :
    e.coupon n a j f ≤ e.coupon n a j g := by
  intro x
  unfold coupon
  split
  · exact add_le_add le_rfl (h _)
  · exact le_rfl

lemma coupon_add (n : ℕ) (a : Mask S) (j k : ℝ) (f g : e.O.Fee) :
    e.coupon n a (j+k) (f+g) = e.coupon n a j f + e.coupon n a k g := by
  funext x
  simp only [Pi.add_apply, coupon]
  split <;> ring

lemma coupon_sup (n : ℕ) (a : Mask S) (j : ℝ) (f g : e.O.Fee) :
    e.coupon n a j (f ⊔ g) = e.coupon n a j f ⊔ e.coupon n a j g := by
  funext x
  simp only [Pi.sup_apply, coupon]
  split
  · exact add_sup _ _ _
  · exact (sup_idem _).symm

lemma coupon_inf (n : ℕ) (a : Mask S) (j : ℝ) (f g : e.O.Fee) :
    e.coupon n a j (f ⊓ g) = e.coupon n a j f ⊓ e.coupon n a j g := by
  funext x
  simp only [Pi.inf_apply, coupon]
  split
  · exact add_inf _ _ _
  · exact (inf_idem _).symm

lemma coupon_shift {j : ℝ} {f : e.O.Fee} (h : 0 ≤ e.coupon n a j f) {w : ℝ} (hw : 0 ≤ w) :
    e.coupon n a j (addC f w) ⊔ (fun _ => w) = addC (e.coupon n a j f) w := by
  funext x
  change _ ⊔ w = e.coupon n a j f x + w
  by_cases hx : e.holds n (Ω ⊓ a : Mask S) x
  · have h₁ : 0 ≤ e.coupon n a j f x := h x
    rw [coupon_of_mem hx] at h₁
    rw [coupon_of_mem hx, coupon_of_mem hx]
    show (_ + (_ + w)) ⊔ w = _
    rw [← add_assoc]
    exact sup_eq_left.mpr (le_add_of_nonneg_left h₁)
  · rw [coupon_of_notMem hx, coupon_of_notMem hx, zero_add]
    exact sup_eq_right.mpr hw

namespace Valid

variable {j : ℝ} {f : e.O.Fee}

lemma coupon_large (he : e.Valid) (hj : 0 < j) (hf : f ∈ e.O.costs) (b : ℝ) :
    ∀ᶠ nj in (atTop : Filter ℕ) ×ˢ 𝓝 j, ∀ (a : Mask S) (x : s.Pair),
      e.holds nj.1 (Ω ⊓ a : Mask S) x → b ≤ e.coupon nj.1 a nj.2 f x := by
  obtain ⟨c, -, hc⟩ := he.usable.sound.bounded (e.O.costs.neg_mem hf)
  have ha : Tendsto (fun nj : ℕ × ℝ =>
      nj.2 * ((yaw nj.1 : ℝ)*e.depth nj.1 + -e.spanR)) (atTop ×ˢ 𝓝 j) atTop :=
    tendsto_snd.pos_mul_atTop hj
      ((he.air.yaw_depth_tendsto.comp tendsto_fst).atTop_add tendsto_const_nhds)
  filter_upwards [ha.eventually (eventually_ge_atTop (b+c)),
    tendsto_snd.eventually (lt_mem_nhds hj)] with nj h h' a x hx
  have h₁ := ((e.season nj.1).shortfall_bounds he.air.spanR_pos.le hx.2).2
  rw [coupon_of_mem hx]
  exact le_trans (show b ≤ (b+c) + -c by rw [add_neg_cancel_right]) <|
    add_le_add
      (h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left h₁ _) h'.le))
      (neg_le.mp (hc _))

lemma coupon_nonneg (he : e.Valid) (hj : 0 < j) (hf : f ∈ e.O.costs) :
    ∀ᶠ nj in (atTop : Filter ℕ) ×ˢ 𝓝 j, ∀ a, 0 ≤ e.coupon nj.1 a nj.2 f := by
  filter_upwards [he.coupon_large hj hf 0] with nj h a x
  by_cases hx : e.holds nj.1 (Ω ⊓ a : Mask S) x
  · exact h a x hx
  · rw [coupon_of_notMem hx]
    exact le_rfl

lemma coupon_bounded (he : e.Valid) (hj : 0 ≤ j) (hf : f ∈ e.O.costs)
    (n : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ a x, e.coupon n a j f x ≤ c := by
  obtain ⟨c, -, hc⟩ := he.usable.sound.bounded hf
  refine ⟨max 0 (j*((yaw n : ℝ)*e.depth n)+c), le_max_left .., fun a x => ?_⟩
  by_cases hx : e.holds n (Ω ⊓ a : Mask S) x
  · have h := ((e.season n).shortfall_bounds he.air.spanR_pos.le hx.2).1
    rw [coupon_of_mem hx]
    exact le_max_of_le_right (add_le_add
      (mul_le_mul_of_nonneg_left (sub_le_self _ h) hj) (hc _))
  · rw [coupon_of_notMem hx]
    exact le_max_left ..

variable {g : e.P.O.Fee}

lemma toll_nonneg (he : e.Valid) (hg : e.P.O.Valid g) (side : Bool) :
    0 ≤ e.toll side g :=
  fun _ => hg.nonneg he.province.no_credit _

lemma toll_bounded (he : e.Valid) (hg : g ∈ e.P.O.costs) (side : Bool) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, e.toll side g x ≤ c := by
  obtain ⟨c, -, hc⟩ := he.province.sound.bounded hg
  exact ⟨max 0 c, le_max_left .., fun _ => le_max_of_le_right (hc _)⟩

lemma via_eq_toll (he : e.Valid) (hg : g ∈ e.P.O.costs) (side : Bool) :
    ∀ᶠ n in atTop, ∀ x, e.holds n Ω x →
      e.via side g (e.site n x) = e.toll side g x := by
  filter_upwards [he.portal _ hg] with n h x hx
  cases side
  · exact (h x hx).1
  · exact (h x hx).2

lemma coupon_via (he : e.Valid) (hj : 0 < j) (hf : f ∈ e.O.costs)
    (hg : e.P.O.Valid g) (side : Bool) :
    ∀ᶠ nj in (atTop : Filter ℕ) ×ˢ 𝓝 j, ∀ a,
      e.coupon nj.1 a nj.2 (f + e.via side g) ⊔ e.toll side g =
        e.coupon nj.1 a nj.2 f + e.toll side g := by
  filter_upwards [he.coupon_nonneg hj hf,
    tendsto_fst.eventually (he.via_eq_toll hg.mem side)] with nj h hv a
  funext x
  simp only [Pi.sup_apply, Pi.add_apply]
  by_cases hx : e.holds nj.1 (Ω ⊓ a : Mask S) x
  · have h₁ := h a x
    rw [coupon_of_mem hx] at h₁
    rw [coupon_of_mem hx, coupon_of_mem hx, Pi.add_apply, hv x (holds_ambient hx),
      ← add_assoc]
    exact sup_eq_left.mpr (le_add_of_nonneg_left h₁)
  · rw [coupon_of_notMem hx, coupon_of_notMem hx, zero_add]
    exact sup_eq_right.mpr (he.toll_nonneg hg side x)


lemma coupon_order {I : Type*} {U : Filter I} {n : I → ℕ} {j k : I → ℝ} {c d : ℝ}
    (he : e.Valid) (hn : Tendsto n U atTop)
    (hj : Tendsto j U (𝓝 c)) (hk : Tendsto k U (𝓝 d)) (hlt : c < d)
    {f g} (hf : f ∈ e.O.costs) (hg : g ∈ e.O.costs) :
    ∀ᶠ i in U, ∀ a, e.coupon (n i) a (j i) f ≤ e.coupon (n i) a (k i) g := by
  have hm := he.coupon_nonneg (sub_pos.mpr hlt) (e.O.costs.sub_mem hg hf)
  filter_upwards [(hn.prodMk (hk.sub hj)).eventually hm] with i hi a
  have hx := coupon_add (n i) a (k i - j i) (j i) (g-f) f (e := e)
  rw [sub_add_cancel, sub_add_cancel] at hx
  rw [hx]
  exact le_add_of_nonneg_left (hi a)

end Valid
end Eagle
end OAI.NumberTheory.Langlands.LatticeModifications
