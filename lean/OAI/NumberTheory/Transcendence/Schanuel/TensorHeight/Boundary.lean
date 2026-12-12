module

public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu

/-!
# Boundary coupons

We allow all three resources to be menus.
A penalty is obtained by a difference of pay functions,
zero at a reference price but arbitrarily high away from it
(on a normalized cross section outside a neighborhood).
Contrast also `Tensor/Flat/Compact` on probes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open TensorPrice
open Filter Topology

set_option maxHeartbeats 50000

variable {K S : Type} [Field K]

private lemma separate_of_lt {p q : Price K S} (base : Menu K S)
    (same : p.pay base = q.pay base) (pos : 0 < p.pay base)
    (x : Menu K S) (lt : p.pay x < q.pay x) :
    ∃ y z : Menu K S, p.pay y < p.pay z ∧ q.pay z < q.pay y := by
  obtain ⟨r, hr, lr⟩ := exists_rat_btwn
    ((div_lt_div_iff_of_pos_right pos).mpr lt)
  let a : ℚ≥0 := ⟨r, by
    exact_mod_cast (div_nonneg (p.pay_nonneg _) pos.le).trans hr.le⟩
  have ad : (0:ℝ) < a.den := by exact_mod_cast a.den_pos
  rw [show (r:ℝ) = (a:ℝ) by simp [a], NNRat.cast_def] at hr lr
  rw [div_lt_div_iff₀ pos ad] at hr
  rw [div_lt_div_iff₀ ad pos] at lr
  refine ⟨x^a.den, base^a.num, ?_, ?_⟩
  · rwa [p.pay_pow, p.pay_pow, mul_comm]
  · rwa [q.pay_pow, q.pay_pow, ← same, mul_comm _ (q.pay x)]

private lemma separate {p q : Price K S} (base : Menu K S)
    (same : p.pay base = q.pay base) (pos : 0 < p.pay base)
    (ne : p ≠ q) :
    ∃ y z : Menu K S, p.pay y < p.pay z ∧ q.pay z < q.pay y := by
  obtain ⟨x, hx⟩ := not_forall.mp (mt Price.ext_pay ne)
  rcases lt_or_gt_of_ne hx with lt|gt
  · exact separate_of_lt base same pos x lt
  obtain ⟨y, z, h, g⟩ := separate_of_lt base same.symm (pos.trans_eq same) x gt
  exact ⟨z, y, g, h⟩

theorem penalty (p : Price K S) (base : Menu K S) (pos : 0 < p.pay base)
    {R : Set (Price K S)} (compact : IsCompact R)
    (norm : ∀ q ∈ R, q.pay base = p.pay base)
    (away : p ∉ R)
    {f : Price K S → ℝ} (cont : Continuous f) :
    ∃ x y : Menu K S, p.pay x = p.pay y ∧ (∀ q : Price K S, q.pay x ≤ q.pay y) ∧
      ∀ q ∈ R, f q ≤ q.pay y - q.pay x := by
  refine compact.induction_on (p:=fun s =>
    ∃ x y : Menu K S, p.pay x = p.pay y ∧ (∀ q : Price K S, q.pay x ≤ q.pay y) ∧
      ∀ q ∈ s, f q ≤ q.pay y - q.pay x) ?_ ?_ ?_ ?_
  · exact ⟨1, 1, rfl, fun _ => le_rfl, by simp⟩
  · rintro s t le ⟨x,y,h,g,k⟩
    exact ⟨x,y,h,g, fun _ hq => k _ (le hq)⟩
  · rintro s t ⟨x,y,h,g,k⟩ ⟨x',y',h',g',k'⟩
    refine ⟨x*x', y*y', by simp [h,h'], fun q => ?_, fun q hq => ?_⟩
    · rw [q.pay_mul, q.pay_mul]
      exact add_le_add (g _) (g' _)
    · rw [q.pay_mul, q.pay_mul]
      rcases hq with hq | hq
      · linarith only [k _ hq, g' q]
      · linarith only [k' _ hq, g q]
  · intro q hq
    obtain ⟨y,x,h,g⟩ := separate base (norm q hq).symm pos (by rintro rfl; contradiction)
    obtain ⟨n, hn⟩ := exists_nat_gt (f q / (q.pay y - q.pay x))
    rw [div_lt_iff₀ (by exact sub_pos.mpr g), mul_sub] at hn
    let z := x^n ⊔ y^n
    have loc : f q < q.pay z - q.pay (x^n) := by
      simp only [z, q.pay_sup, q.pay_pow]
      exact hn.trans_le (sub_le_sub (le_max_right ..) le_rfl)
    refine ⟨{q | f q < q.pay z - q.pay (x^n)}, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt cont ((Price.pay_continuous z).sub
          (Price.pay_continuous (x^n)))).mem_nhds loc),
      x^n, z, ?_, fun q => q.pay_mono le_sup_left, fun _ e => le_of_lt e⟩
    simp only [z, p.pay_sup, p.pay_pow]
    exact (max_eq_left (mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg n))).symm

variable [Finite S]

private def ruler : Menu K S :=
  Menu.single (Raw.label K id (Fin 2)).obj (Raw.label_ne _ _ _)

private lemma ruler_pay (p : Price K S) : p.pay ruler = p.width id :=
  p.pay_single _

private lemma width_cont : Continuous (fun p : Price K S => p.width id) :=
  Price.continuous_eval _

/-- Inner/outer alternative on a boundary price, in terms of
three menu resources (demand, credit, yield). -/
def BoundaryBound (U : Set (Price K S)) (γ R : ℝ) (D C Y : Menu K S) (q : Price K S) : Prop :=
  (∃ (t : ℝ) (ht : 0 < t), q.scale t ht.le ∈ U ∧
    t * q.pay D ≤ t * q.pay C + (γ - 1) ∧
    t * q.pay C + (γ - 10) ≤ t * q.pay Y)
    ∨ (q.pay D ≤ q.pay C ∧ q.pay C + R * q.width id ≤ q.pay Y)

namespace BoundaryBound

variable {p : Price K S} {U : Set (Price K S)} {γ R : ℝ} {D C Y : Menu K S}

lemma unscale {t : ℝ} (ht : 0 < t) (h : BoundaryBound U γ R D C Y (p.scale t ht.le)) :
    BoundaryBound U γ R D C Y p := by
  rcases h with ⟨u, hu, mem, d, y⟩ | ⟨d,y⟩
  · left
    have eq : p.scale (u*t) (mul_pos hu ht).le =
        (p.scale t ht.le).scale u hu.le := by
      ext
      simp [mul_assoc]
    refine ⟨u*t, mul_pos hu ht, by rwa [eq], ?_, ?_⟩
    · simpa only [Price.pay_scale, mul_assoc] using d
    · simpa only [Price.pay_scale, mul_assoc] using y
  · right
    simp only [Price.pay_scale, Price.width_scale] at d y
    refine ⟨(mul_le_mul_iff_right₀ ht).mp d, (mul_le_mul_iff_right₀ ht).mp ?_⟩
    rwa [mul_add, mul_left_comm t R]

variable [Laws]

lemma all {w : ℝ} (hw : 0 < w) (h : ∀ q : Price K S, q.width id = w → BoundaryBound U γ R D C Y q)
    (p : Price K S) : BoundaryBound U γ R D C Y p := by
  rcases (p.width_nonneg id).eq_or_lt with he | hp
  · have zero : p = 0 := by
      ext x
      rw [Price.zero_apply]
      apply le_antisymm _ (p.nonneg _)
      obtain ⟨r, rfl⟩ := x.exists_rep
      exact (Laws.cost p r id (by simp)).trans (by rw [← he, zero_mul])
    right
    rw [← he, zero]
    simp
  · exact unscale (div_pos hw hp)
      (h _ (by rw [Price.width_scale, div_mul_cancel₀ _ hp.ne']))

end BoundaryBound

private lemma compact_slice [Laws] (w : ℝ) :
    IsCompact {p : Price K S | p.width id = w} :=
  (Laws.compact (fun _ _ => w)).of_isClosed_subset
    (isClosed_eq width_cont continuous_const)
    (fun p hp a b => (Laws.d_width p id a b).trans (le_of_eq hp))

omit [Finite S] in
private lemma seed_coupon (p : Price K S) {γ : ℝ} (hg : 0 ≤ γ)
    {a b : S} (one : p.d a b = 1) :
    ∃ d c y : Menu K S, p.pay y < p.pay d ∧
      p.pay d < p.pay c + (γ - 1) ∧ p.pay c + (γ - 10) < p.pay y := by
  let A := Menu.single (Raw.edge K a b (Fin 2)).obj (Raw.edge_ne _ _ _ _)
  have anchor : p.pay A = 1 := (p.pay_single _).trans one
  refine ⟨A^(⌊γ⌋₊+1), A^4, A^⌊γ⌋₊, ?_⟩
  simp only [p.pay_pow, anchor, mul_one, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  exact ⟨lt_add_one _, by linarith only [Nat.floor_le hg],
    by linarith only [Nat.lt_floor_add_one γ]⟩

theorem coupons [Laws] (p : Price K S) {a b : S} (one : p.d a b = 1)
    {U : Set (Price K S)} (mem : U ∈ 𝓝 p)
    {γ : ℝ} (hg : 0 ≤ γ) (R : ℝ) :
    ∃ D C Y : Menu K S, p.pay Y < p.pay D ∧ ∀ q, BoundaryBound U γ R D C Y q := by
  have pos : 0 < p.width id :=
    (lt_of_lt_of_eq zero_lt_one one.symm).trans_le (Laws.d_width p id a b)
  obtain ⟨d,c,y, gap, hd, hy⟩ := seed_coupon p hg one
  let near := U ∩ {q | q.pay d < q.pay c + (γ - 1) ∧ q.pay c + (γ - 10) < q.pay y}
  have near_mem : near ∈ 𝓝 p := by
    refine inter_mem mem (inter_mem ?_ ?_)
    · exact (isOpen_lt (Price.pay_continuous d)
        ((Price.pay_continuous c).add continuous_const)).mem_nhds hd
    · exact (isOpen_lt ((Price.pay_continuous c).add continuous_const)
        (Price.pay_continuous y)).mem_nhds hy
  obtain ⟨N, sub, opn, pin⟩ := mem_nhds_iff.mp near_mem
  have cont : Continuous (fun q : Price K S =>
      max (q.pay d - q.pay c) (q.pay c + R*q.width id - q.pay y)) :=
    ((Price.pay_continuous d).sub (Price.pay_continuous c)).max
      (((Price.pay_continuous c).add (continuous_const.mul width_cont)).sub
        (Price.pay_continuous y))
  obtain ⟨x,z, eq, mono, big⟩ := penalty p ruler (by rwa [ruler_pay])
    ((compact_slice (p.width id)).diff opn)
    (fun _ h => by rw [ruler_pay, ruler_pay]; exact h.1) (fun h => h.2 pin) cont
  refine ⟨d*x*x, c*x*z, y*z*z, ?_, BoundaryBound.all pos (fun q norm => ?_)⟩
  · simp only [p.pay_mul, eq]
    linarith only [gap]
  · by_cases h : q ∈ N
    · obtain ⟨mem, low, high⟩ := sub h
      left
      have e : q.scale 1 zero_le_one = q := by ext; simp
      refine ⟨1, zero_lt_one, by rwa [e], ?_, ?_⟩
      · simp only [q.pay_mul, one_mul]
        linarith only [low, mono q]
      · simp only [q.pay_mul, one_mul]
        linarith only [high, mono q]
    · obtain ⟨low, high⟩ := max_le_iff.mp (big q ⟨norm,h⟩)
      right
      simp only [q.pay_mul]
      exact ⟨by linarith only [low], by linarith only [high]⟩

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
