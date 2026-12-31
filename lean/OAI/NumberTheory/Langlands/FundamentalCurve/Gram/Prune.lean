module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gram.Cloud

/-!
# Pruning fee clouds along list injections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gram

open Filter Set MeasureTheory

variable {A Z : Type} [AddCommGroup A] [Module ℝ A]

namespace Test

variable {I J : Type} {q : Z → A} {p : I → A}

theorem const (q : Z → A) (z) (I : Type) : Test q (fun _ : I => q z) :=
  fun _ => ⟨1, z, (one_smul _ _).symm⟩

theorem smul (hp : Test q p) (r : ℝ) : Test q (r • p) := by
  intro i
  obtain ⟨s,z,h⟩ := hp i
  exact ⟨r * s, z, by rw [Pi.smul_apply, h, smul_smul]⟩

theorem comp (hp : Test q p) (e : J → I) : Test q (p ∘ e) :=
  fun j => hp (e j)

theorem zero [One Z] (q : Z → A) (I : Type) : Test q (0 : I → A) :=
  fun _ => ⟨0, 1, (zero_smul _ _).symm⟩

theorem elim (hp : Test q p) {r : J → A} (hr : Test q r) :
    Test q (Sum.elim p r)
  | .inl i => hp i
  | .inr j => hr j

theorem pad [One Z] (hp : Test q p) (e : I ↪ J) : Test q (pad e p) := by
  intro j
  by_cases h : j ∈ range e
  · obtain ⟨i, rfl⟩ := h
    simpa only [pad_apply] using hp i
  · exact ⟨0, 1, by rw [zero_smul, pad_zero _ _ _ h]⟩

end Test

namespace Laws

variable [One Z] {q : Z → A} {d : ℕ} {D : Data A}
  {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem nonneg (h : Laws q d D) {p : I → A} (hp : Test q p) (x) :
    ∀ᵐ w ∂(D.law I), 0 ≤ D.fee p x w := by
  filter_upwards [h.exists_cloud hp] with w hw
  obtain ⟨v,hv⟩ := hw
  change 0 ≤ D.receipt p w x
  rw [← hv]
  exact sq_nonneg _

omit [Nonempty I] in
theorem fee_zero (h : Laws q d D)
    (e : I ↪ J) {p : J → A} (hp : Test q p) (hz : ∀ i, p (e i) = 0) (x) :
    D.fee p (pad e x) =ᵐ[D.law J] 0 := by
  have huv : ∀ᵐ w ∂(D.law J), ∀ i, D.receipt p w (unit (e i)) = 0 :=
    ae_all_iff.mpr fun i => (h.fees J).vanishes p hp (e i) (hz i)
  filter_upwards [h.exists_cloud hp, huv] with w hw hu
  obtain ⟨v,hv⟩ := hw
  simp [← hv, stamp] at hu
  change D.receipt p w (pad e x) = 0
  rw [← hv, stamp, mark_pad]
  simp [mark, hu]


private theorem bound_zero (a b : ℝ) (h : ∀ n : ℤ, 0 ≤ a + n * b) : b = 0 := by
  rcases lt_trichotomy b 0 with hlt | he | hgt
  · obtain ⟨n,hn⟩ := exists_int_gt (-a / b)
    linarith [(div_lt_iff_of_neg hlt).mp hn, h n]
  · exact he
  · obtain ⟨n,hn⟩ := exists_int_lt (-a / b)
    linarith [(lt_div_iff₀ hgt).mp hn, h n]

/-- Vanishing quadratic direction can be removed, by positivity. -/
private theorem fee_add_null (h : Laws q d D)
    {p u : I → A} (hu : Test q u) (hpu : ∀ r : ℝ, Test q (p + r • u))
    {x} (hz : D.fee u x =ᵐ[D.law I] 0) :
    D.fee (p + u) x =ᵐ[D.law I] D.fee p x := by
  obtain ⟨Q,hQ⟩ := (h.fees I).quadratic x
  have hb : ∀ᵐ w ∂(D.law I), ∀ n : ℤ, 0 ≤ Q w (p + (n : ℝ) • u) := by
    apply ae_all_iff.mpr
    intro n
    filter_upwards [h.nonneg (hpu n) x, hQ _ (hpu n)] with _ h1 h2
    exact h1.trans_eq h2
  refine (hQ _ (by simpa using hpu 1)).trans ?_
  refine EventuallyEq.trans ?_ (hQ _ (by simpa using hpu 0)).symm
  filter_upwards [hb, (hQ _ hu).symm.trans hz] with w hw huw
  change Q w u = 0 at huw
  simp only [QuadraticMap.map_add (Q w), QuadraticMap.map_smul, QuadraticMap.polar_smul_right, huw,
    mul_zero, add_zero, smul_eq_mul] at hw
  rw [QuadraticMap.map_add (Q w), huw, bound_zero _ _ hw, add_zero, add_zero]

theorem restrict_fee (h : Laws q d D)
    (e : I ↪ J) {p : J → A} (hp : Test q p) (x : I → ℤ) :
    D.fee p (pad e x) =ᵐ[D.law J] D.fee (p ∘ e) x ∘ D.pull e := by
  refine EventuallyEq.trans ?_ (h.pad_fee e _ (hp.comp _) x)
  let b := pad e (p ∘ e)
  let u := p - b
  have hz (i) : u (e i) = 0 := by simp [u, b, pad_apply]
  have ho {j} (hj : j ∉ range e) : b j = 0 := pad_zero _ _ _ hj
  have ho' {j} (hj : j ∉ range e) : u j = p j := by simp [u, ho hj]
  have hu : Test q u := by
    intro j
    by_cases hj : j ∈ range e
    · obtain ⟨i,rfl⟩ := hj
      exact ⟨0, 1, by rw [hz, zero_smul]⟩
    · rw [ho' hj]; exact hp j
  have hbu (r : ℝ) : Test q (b + r • u) := by
    intro j
    by_cases hj : j ∈ range e
    · obtain ⟨i,rfl⟩ := hj
      simpa only [Pi.add_apply, Pi.smul_apply, hz, smul_zero, add_zero] using
        (hp.comp e).pad e (e i)
    · simpa only [Pi.add_apply, ho hj, zero_add] using hu.smul r j
  simpa only [show b + u = p by simp [u]] using
    h.fee_add_null hu hbu (h.fee_zero e hu hz x)

/-- An ambient cloud restricts to a cloud on each sublist. -/
theorem restrict (h : Laws q d D) (e : I ↪ J) {p : J → A} (hp : Test q p) :
    ∀ᵐ w ∂(D.law J), ∀ v : J → V d, stamp v = D.receipt p w →
      stamp (v ∘ e) = D.receipt (p ∘ e) (D.pull e w) := by
  filter_upwards [ae_all_iff.mpr (h.restrict_fee e hp)] with w hw
  intro v hv
  funext x
  have : stamp (v ∘ e) x = stamp v (pad e x) := by rw [stamp, stamp, mark_pad]
  rw [this, hv]
  exact hw x

theorem receipt_common (h : Laws q d D) (z : Z) :
    D.receipt (fun _ => q z) =ᵐ[D.law I] D.receipt (fun _ => q 1) := by
  filter_upwards [ae_all_iff.mpr ((h.fees I).common z)] with _ hw
  exact funext hw

theorem receipt_smul (h : Laws q d D) {p : I → A} (hp : Test q p) (r : ℝ) :
    D.receipt (r • p) =ᵐ[D.law I] r^2 • D.receipt p := by
  suffices ∀ᵐ w ∂(D.law I), ∀ x, D.fee (r • p) x w = r^2 • D.fee p x w from
    this.mono fun _ hw => funext hw
  apply ae_all_iff.mpr
  intro x
  obtain ⟨Q,hQ⟩ := (h.fees I).quadratic x
  filter_upwards [hQ p hp, hQ _ (hp.smul r)] with _ h1 h2
  rw [h1, h2, QuadraticMap.map_smul, sq]

end Laws
end OAI.NumberTheory.Langlands.FundamentalCurve.Gram
