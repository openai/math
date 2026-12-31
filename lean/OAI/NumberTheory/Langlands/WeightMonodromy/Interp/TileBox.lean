module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Block.Section.Tile
public import OAI.ArithmeticGeometry.Langlands.Pack.Transfer
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Tile estimates from a packing box

`Good` packages both tile estimates directly in `Near`/`Thin` language.
Use digit counts `bits` giving strict rounding (thus separated sets inject
into residues); each fine cover cell touches at most p⁴ residues.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp.TileBox

open ArithmeticGeometry.Langlands

open Real Block Pack Set
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime]

abbrev lift := algebraMap ℤ_[p] ℚ_[p]

abbrev modP (n : ℕ) := PadicInt.toZModPow (p := p) n

private lemma dist_mod (x y : ℤ_[p]) (n : ℕ) :
    modP n x = modP n y ↔ dist (lift x) (lift y) ≤ exp (-(n * log p)) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [modP, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow, zpow_neg, zpow_natCast, dist_eq_norm_sub,
    exp_neg, exp_nat_mul, exp_log hp]
  rfl

lemma sep_le {d : ℝ} {t : Finset ℚ_[p]} {U : Set ℤ_[p]}
    (hs : Pack.Sep d (t : Set ℚ_[p])) (h : (t : Set ℚ_[p]) ⊆ lift '' U)
    {n : ℕ} (hn : d < n * log p) :
    t.card ≤ (modP n '' U).ncard := by
  choose! f hmem eq using (fun x hx => h (a := x) hx)
  rw [← Set.ncard_coe_finset]
  refine ncard_le_ncard_of_injOn (fun x => modP n (f x))
    (fun x hx => mem_image_of_mem _ (hmem x hx)) ?_
  intro x hx y hy e
  have le := (dist_mod _ _ _).mp e
  rw [eq x hx, eq y hy] at le
  by_contra ne
  exact (Real.exp_strictMono (neg_lt_neg hn)).not_ge ((hs x hx y hy ne).trans le)

lemma cover_le {d L : ℝ} {U : Set ℤ_[p]} (hc : Cover d L (lift '' U))
    {n : ℕ} (hn : n * log p ≤ d) (k : ℕ) :
    ((modP (n + k) '' U).ncard : ℝ) ≤ exp L * p ^ k := by
  obtain ⟨t, ht, h⟩ := hc
  let W := modP (n + k) '' U
  choose! f hf eq using (fun x (hx : x ∈ W) => hx)
  choose! y hy hd using (fun x hx => h _ (mem_image_of_mem _ (hf x hx)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (pow_nonneg (Nat.cast_nonneg _) _))
  norm_cast
  obtain ⟨S⟩ := (inferInstance : Nonempty (Block.Section p n k))
  rw [← Set.ncard_coe_finset,
    ← show (univ : Set (D p k)).ncard = p ^ k by
      rw [ncard_univ, Nat.card_eq_fintype_card, ZMod.card],
    ← ncard_prod]
  refine ncard_le_ncard_of_injOn (fun x => (y x, S.hi x)) (fun x hx => ⟨hy x hx, trivial⟩) ?_
  intro x hx z hz e
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
  apply S.merge.symm.injective
  rw [S.split, S.split, h₂]
  congr 1
  have drop (a : ℤ_[p]) : lo n k (modP (n + k) a) = modP n a :=
    PadicInt.cast_toZModPow _ _ (by omega) _
  rw [← eq x hx, ← eq z hz, drop, drop, dist_mod]
  refine (IsUltrametricDist.dist_triangle_max _ (y x) _).trans
    ((max_le (hd x hx) ?_).trans (exp_le_exp.mpr (neg_le_neg hn)))
  rw [h₁, dist_comm]; exact hd z hz

private lemma image_scale {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (a : R) (U : Set R) :
    f '' ((a * ·) '' U) = (f a * ·) '' (f '' U) := by
  rw [image_image, image_image]
  simp only [map_mul]

variable (B : Box ℚ_[p])

/-- Digit count at the coarse scale. -/
def bits := ⌊B.m / log p⌋₊ + 1

/-- Fine tier has three times as many digits. -/
abbrev Tile := Block.Section p (bits B) (3 * bits B)

lemma bits_pos : 0 < bits B := Nat.succ_pos _

lemma cost_pos (p : ℕ) [Fact p.Prime] : 0 < log p :=
  log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)

lemma lt_bits : B.m < bits B * log p := by
  rw [← div_lt_iff₀ (cost_pos p), bits, Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one _

variable {B}

lemma bits_le (h : B.Valid) : bits B * log p ≤ B.m + log p := by
  rw [bits, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_le_add_iff_right,
    ← le_div_iff₀ (cost_pos p)]
  exact Nat.floor_le (div_nonneg h.pos.le (cost_pos p).le)

abbrev tot (B : Box ℚ_[p]) := bits B + 3 * bits B

lemma cover_tot (h : B.Valid) {U : Set ℤ_[p]} {L : ℝ}
    (hc : Cover (4 * B.m) L (lift '' U)) :
    ((modP (tot B) '' U).ncard : ℝ) ≤ exp (L + 4 * log p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ht : 4 ≤ tot B := by unfold tot; have := bits_pos B; omega
  have hn : ((tot B - 4 : ℕ) : ℝ) * log p ≤ 4 * B.m := by
    rw [Nat.cast_sub ht]
    unfold tot
    push_cast
    linarith only [bits_le h]
  have z := cover_le hc hn 4
  rw [Nat.sub_add_cancel ht] at z
  rw [exp_add, show (4 : ℝ) = ((4 : ℕ) : ℝ) from by norm_num, exp_nat_mul, exp_log hp]
  exact z

lemma zero_near (h : B.Valid) : Near B B.err 0 := by
  obtain ⟨t, ht, hs⟩ := h.double
  refine ⟨t, ht, ?_⟩
  rintro _ ⟨x, hx, _, ⟨_, -, rfl⟩, rfl⟩
  have hx' : x ∈ t := hs (nsmul_subset_nsmul (Subset.refl B.carrier) h.zero (by decide) hx)
  exact ⟨x, hx', by simp [(exp_pos _).le]⟩

private theorem box8 (h : B.Valid) :
    (B.carrier - B.carrier + (B.carrier - B.carrier)) +
      ((B.carrier - B.carrier) - (B.carrier - B.carrier)) = (8 : ℕ) • B.carrier := by
  rw [sub_eq_add_neg (B.carrier - _) _, neg_sub, sub_eq_add_neg B.carrier, h.symm]
  rw [show (8 : ℕ) = 2 * 2 * 2 from rfl, mul_nsmul, mul_nsmul]
  simp only [two_nsmul]

private def base (B : Box ℚ_[p]) : Set ℤ_[p] := lift ⁻¹' B.carrier

private lemma base_image (h : B.Valid) : lift '' base B = B.carrier := by
  apply Subset.antisymm (image_preimage_subset ..)
  exact fun x hx => ⟨⟨x, h.bound x hx⟩, hx, rfl⟩

private def W (B : Box ℚ_[p]) := modP (tot B) '' base B

private lemma zero_W (h : B.Valid) : 0 ∈ W B := by
  have h0 : (0 : ℤ_[p]) ∈ base B := h.zero
  exact ⟨_, h0, map_zero _⟩

private lemma good_near (h : B.Valid) (c : ℤ_[p]) (k : ℝ)
    (hne : Near B k (lift c)) :
    let V := W B - W B
    (((V + V + (V - V)) + ((modP (tot B) c * ·) '' V)).ncard : ℝ) ≤
      exp (B.m + k + 4 * log p) := by
  simp only [W]
  rw [← image_sub, ← image_add, ← image_sub, ← image_add, ← image_scale, ← image_add]
  apply cover_tot h
  rw [image_add, image_scale, image_add, image_add, image_sub, image_sub, image_sub,
    base_image h, box8 h]
  exact hne

private lemma good_double (h : B.Valid) :
    ((W B - W B + (W B - W B)).ncard : ℝ) ≤ exp (B.m + B.err + 4 * log p) := by
  refine le_trans (Nat.cast_le.mpr (ncard_le_ncard ?_))
    (good_near h 0 B.err (by rw [map_zero]; exact zero_near h))
  have hz : 0 ∈ W B - W B := by simpa using sub_mem_sub (zero_W h) (zero_W h)
  exact fun x hx => ⟨_, add_mem_add hx (sub_mem_sub hz hz), _, ⟨_, hz, rfl⟩, by simp⟩

private lemma sep_price (h : B.Valid) (c : ℤ_[p]) (t : Finset ℚ_[p])
    (ht : (t : Set ℚ_[p]) ⊆ B.carrier + ((lift c * ·) '' B.carrier))
    (hs : Pack.Sep (4 * B.m) (t : Set ℚ_[p])) :
    t.card ≤ (W B + ((modP (tot B) c * ·) '' W B)).ncard := by
  rw [W, ← image_scale, ← image_add]
  refine sep_le hs ?_ ?_
  · rwa [image_add, image_scale, base_image h]
  · unfold tot; push_cast; linarith only [lt_bits B]

private lemma pow_bits (B : Box ℚ_[p]) :
    (p : ℝ) ^ bits B = exp (bits B * log p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [exp_nat_mul, exp_log hp]

private lemma covering (h : B.Valid) :
    ∃ (S : Tile B) (F : Set (D p (tot B))),
      F.ncard ≤ exp (B.err + log p) ∧ ∀ x, S.rep x ∈ F + (W B - W B) := by
  apply Block.Section.exists_cover ⟨_, zero_W h⟩
  have hlo : lo (bits B) (3 * bits B) '' W B = modP (bits B) '' base B := by
    rw [W, image_image]
    exact congrArg (· '' base B) (funext fun x => PadicInt.cast_toZModPow (bits B)
      (tot B) (by unfold tot; omega) x)
  rw [hlo]
  have size : exp (B.m - B.err) ≤ (modP (bits B) '' base B).ncard :=
    h.size.trans (Nat.cast_le.mpr (sep_le h.sep
       (by rw [base_image h]; exact subset_rfl) (lt_bits B)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left size (exp_pos _).le)
  rw [pow_bits, ← exp_add, exp_le_exp]
  linarith only [bits_le h]

structure Good (S : Tile B) : Prop where
  errors (c : ℤ_[p]) (k : ℝ) (h : Near B k (lift c)) :
    (S.errors (modP (tot B) c)).ncard ≤ exp (k + 4 * B.err + 8 * log p)
  recovery (c : ℤ_[p]) (δ : ℝ) (z : D p (tot B)) (t : D p (3 * bits B))
      (h : exp (B.m - δ) ≤ (S.hits (modP (tot B) c) z t).ncard) :
    Thin B (δ + 4 * B.err + 10 * log p) (lift c)

theorem exists_good (h : B.Valid) : ∃ S : Tile B, Good S := by
  obtain ⟨S, F, hF, hS⟩ := covering h
  refine ⟨S, ?_, ?_⟩
  · intro c k hne
    have up := (Nat.cast_le (α := ℝ)).mpr (S.errors_bound (modP (tot B) c) hS)
    push_cast at up
    rw [pow_bits] at up
    refine (mul_le_mul_iff_right₀ (exp_pos _)).mp (up.trans ?_)
    refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hF _) (good_near h c k hne)
      (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
    push_cast
    linarith only [lt_bits B]
  · intro c δ z t hh A ht hs
    have lo := (Nat.cast_le (α := ℝ)).mpr
      (S.hits_bound _ (zero_W h) (modP (tot B) c) z t hS)
    push_cast at lo
    apply (mul_le_mul_iff_left₀ (exp_pos (B.m - δ))).mp
    refine (mul_le_mul (Nat.cast_le.mpr (sep_price h c A ht hs)) hh
      (exp_pos _).le (Nat.cast_nonneg _)).trans (lo.trans ?_)
    refine (pow_le_pow_left₀ (by positivity)
      (mul_le_mul hF (good_double h) (Nat.cast_nonneg _) (exp_pos _).le) _).trans ?_
    rw [← exp_add, ← exp_nat_mul, ← exp_add, exp_le_exp]
    push_cast
    exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp.TileBox
