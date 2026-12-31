module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Small
public import OAI.NumberTheory.Langlands.Tile.Word
public import OAI.NumberTheory.Langlands.Tile.Patch
import OAI.ArithmeticGeometry.Langlands.Packing

/-!
# Expansion arithmetic

The images under multiplication by a cheap value, of small tiles
of depth b, fit efficiently into translates of tiles of depth b'.
This also bounds the possible changes of high readings.

Conversely, separated dilates amplify patch volume; this one-directional
lower bound alone suffices for the Height recurrence.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open ArithmeticGeometry.Langlands Combinatorics.Langlands

open NumberField Real Module Set
open scoped Pointwise

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {c : Codec E K} {n b b' : ℕ}

public theorem global_red (c : Codec E K) (n : ℕ) (x : 𝓞 E) :
    Word.Red (c.emb (x : E)) (c.red n x) :=
  ⟨_,rfl,rfl⟩

public theorem patch_lift {hb : b ≤ n} {d : Word K n}
    (hd : d ∈ (Tile.word c hb).patch) :
    ∃ e : 𝓞 E, c.red n e = d ∧ house (e : E) ≤ 2 * c.C * c.base ^ b := by
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩ := hd
  refine ⟨c.τ x - c.τ y, map_sub _ _ _, ?_⟩
  rw [two_mul, add_mul]
  exact (House.house_sub_le ..).trans (add_le_add (c.house_τ x) (c.house_τ y))

/-- A bound for possible changes of high value. -/
public theorem CheapWord.high {z : Word K n} (hb : b ≤ n) (hb' : b' ≤ n)
    {L : ℝ} (hL : 0 ≤ L)
    (h : CheapWord c z L (L + (b' - b : ℝ) * log c.base)) :
    ∃ S : Set (Word K n), logSize S ≤ finrank ℚ E * (log (8 * c.C + 1) + L) ∧
      ∀ d ∈ (Tile.word c hb).patch, ∀ x,
        c.high hb' (x + z * d) - c.high hb' x ∈ S := by
  have := c.C_pos
  have := c.base_pos
  obtain ⟨t, ht, m, a, mp, hm, ha, ht'⟩ := h
  let T := 4 * c.C * exp L
  let S := {e : 𝓞 E | c.red b' e = 0 ∧ house (e : E) ≤ T * c.base ^ b'}
  obtain ⟨sf, sc⟩ := c.packing (T := T) (by unfold T; positivity)
    0 (S := S) (fun _ => id)
  refine ⟨(fun e : 𝓞 E => Word.red n (c.emb e / m)) '' S, ?_, ?_⟩
  · refine (logSize_image_le _ _ sf).trans ?_
    have house_zero : house (0 : E) = 0 := by simpa using house_intCast (K := E) 0
    have sn : S.Nonempty := ⟨0, map_zero _, by simpa [house_zero] using
      (show 0 ≤ T * c.base ^ b' by unfold T; positivity)⟩
    rw [← log_exp L, ← log_mul (by positivity) (by positivity), ← log_pow]
    refine log_le_log (by exact_mod_cast (ncard_pos sf).mpr sn)
      (sc.trans (pow_le_pow_left₀ (by unfold T; positivity) ?_ _))
    unfold T
    linarith [one_le_exp hL]
  intro d hd x
  obtain ⟨e, he, ce⟩ := patch_lift hd
  obtain ⟨f, hf, cf⟩ := patch_lift (d := c.low hb' (x + z * d) - c.low hb' x)
    ((Tile.word c hb').sub_mem_patch _ _)
  let g := a * e - m * f
  have ge : c.emb g = m * (t * c.emb e - c.emb f) := by
    unfold g
    push_cast
    rw [map_sub, map_mul, map_mul, map_natCast, ← ht']
    ring
  have red := (ht.mul (global_red c n e)).sub (global_red c n f)
  rw [he, hf, show z*d - (c.low hb' (x + z*d) - c.low hb' x) =
    c.high hb' (x + z*d) - c.high hb' x by unfold Codec.high; ring] at red
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · apply (global_red c b' g).unique
    rw [ge]
    have r := red.reduce hb'
    rw [map_sub, c.reduce_high, c.reduce_high, sub_self] at r
    simpa using (global_red c b' m).mul r
  · have mn : house (m : E) ≤ exp L := by
      simpa using (house_intCast (K := E) m).le.trans (by simpa using hm)
    unfold g
    push_cast
    refine (House.house_sub_le ..).trans ((add_le_add
      ((house_mul_le ..).trans (mul_le_mul ha ce (house_nonneg _) (by positivity)))
      ((house_mul_le ..).trans (mul_le_mul mn cf (house_nonneg _) (by positivity)))).trans ?_)
    rw [exp_add, sub_mul, exp_sub, exp_nat_mul, exp_nat_mul, exp_log c.base_pos]
    unfold T
    apply le_of_eq
    field_simp
    ring
  · change Word.red _ (c.emb g / _) = _
    rw [ge, mul_div_cancel_left₀ _ (by exact_mod_cast mp.ne')]
    exact red.eq

public theorem CheapWord.gain {z : Word K n} (hb : b ≤ n) (hb' : b' ≤ n)
    {L : ℝ} (hL : 0 ≤ L)
    (h : CheapWord c z L (L + (b' - b : ℝ) * log c.base)) :
    (Tile.word c hb).gain (Tile.word c hb') z ≤
      finrank ℚ E * (log (8 * c.C + 1) + L) + 2 * (Tile.word c hb').loss := by
  obtain ⟨S, volS, hS⟩ := h.high hb hb' hL
  rw [Tile.gain_eq, sub_le_iff_le_add, add_assoc]
  have vol := (Tile.word c hb').patch_err_le
  rw [Body.err, Body.drift, sub_le_iff_le_add, Body.vol, Body.coe_add] at vol
  refine le_trans (logSize_mono ?_) ((logSize_add_le ..).trans (add_le_add volS vol))
  rintro _ ⟨_, ⟨d, hd, rfl⟩, y, hy, rfl⟩
  refine ⟨c.high hb' (z*d), ?_, _, ⟨c.low hb' (z*d), (Tile.word c hb').sec_mem_patch _, _, hy, rfl⟩, ?_⟩
  · simpa using hS d hd 0
  · dsimp only; rw [← add_assoc, Codec.high, sub_add_cancel]


private theorem patch_separated {hb : b ≤ n} {z : 𝓞 E} {w w' : Word K n} {k : ℕ}
    (hw : w ∈ (Tile.word c hb).patch)
    (hw' : w' ∈ (Tile.word c hb).patch)
    (hl : 4 * c.C * c.base ^ b < k * house (z : E))
    (hu : k * house (z : E) + 4 * c.C * c.base ^ b < c.base ^ n) :
    c.red n (k * z) ≠ w' - w := by
  intro eq
  obtain ⟨a, rfl, ha⟩ := patch_lift hw
  obtain ⟨a', rfl, ha'⟩ := patch_lift hw'
  rw [← map_sub, ← sub_eq_zero, ← map_sub] at eq
  have hs : house ((a' : E) - a) ≤ 4 * c.C * c.base ^ b :=
    (House.house_sub_le ..).trans ((add_le_add ha' ha).trans (by ring_nf; exact le_rfl))
  have kne : k * z ≠ a' - a := by
    intro e
    change house (↑(a' - a) : E) ≤ _ at hs
    rw [← e] at hs
    push_cast at hs
    rw [house_nat_mul] at hs
    exact hl.not_ge hs
  refine (c.spacing eq (sub_ne_zero.mpr kne)).not_gt ?_
  push_cast
  exact lt_of_le_of_lt (House.house_sub_le ..)
    ((add_le_add (house_nat_mul ..).le hs).trans_lt hu)

private theorem gain_of_separation
    (hb : b ≤ n) (hb' : b' ≤ n)
    (z : 𝓞 E) (M N : ℕ) [NeZero M]
    (hl : 4 * c.C * c.base ^ b' < N * house (z : E))
    (hu : c.base ^ b * house (z : E) + 4 * c.C * c.base ^ b' < c.base ^ n)
    (hm : ∀ i : Fin M, (i : ℕ) * (N : ℝ) ≤ c.base ^ b) :
    log M ≤ (Tile.word c hb).gain (Tile.word c hb') (c.red n z) +
      finrank ℚ E * log (2 * (c.C + 1) + 1) := by
  have := c.C_pos
  have := c.base_pos
  let k (i : Fin M) := i.val * N
  let a i := c.τ (c.red b (k i))
  let e i := a i - k i
  have sc : logSize (range e) ≤ finrank ℚ E * log (2 * (c.C + 1) + 1) := by
    rw [← log_pow]
    apply log_le_log
      (by exact_mod_cast (ncard_pos (finite_range e)).mpr (range_nonempty e))
    refine (c.packing (by positivity) (0 : Word K b) ?_).2
    rintro _ ⟨i,rfl⟩
    unfold e a
    refine ⟨by rw [map_sub, c.red_τ, sub_self], ?_⟩
    rw [add_mul, one_mul]
    push_cast
    have he : house (k i : E) = k i := by simpa using house_intCast (K := E) (k i)
    exact (House.house_sub_le ..).trans (add_le_add (c.house_τ _) (he.le.trans (by simpa [k] using hm i)))
  let Q : Set (Word K n) := (Tile.word c hb').patch
  let B := (fun x => c.red n z * x) '' ((Tile.word c hb).patch : Set (Word K n)) + Q
  let f i (x : Word K n) := (c.red n z * c.red n (a i) + x, e i)
  have sep (i j : Fin M) (hij : j < i) (x y : Word K n)
      (hx : x ∈ Q) (hy : y ∈ Q) : f i x ≠ f j y := by
    rintro eq
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj eq
    have kk : k j + N ≤ k i := by
      simpa [k,add_mul] using Nat.mul_le_mul_right N (show j.val+1 ≤ i.val from hij)
    have ee : (↑(k i - k j) : 𝓞 E) = a i - a j :=
      (Nat.cast_sub (by omega)).trans (sub_eq_sub_iff_sub_eq_sub.mp e₂).symm
    refine patch_separated (k := k i - k j) (z := z) hx hy
      (hl.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : N ≤ k i - k j))
        (house_nonneg _))) ?_ ?_
    · have em : (↑(k i - k j) : ℝ) ≤ c.base ^ b :=
        (Nat.cast_le.mpr (Nat.sub_le ..)).trans (by simpa [k] using hm i)
      exact (add_le_add_left (mul_le_mul_of_nonneg_right em (house_nonneg _)) _).trans_lt hu
    · rw [ee, mul_comm, map_mul, map_sub, mul_sub, sub_eq_sub_iff_add_eq_add]
      rw [e₁, add_comm]
  have cmp : logSize (univ (α := Fin M) ×ˢ Q) ≤ logSize (B ×ˢ range e) := by
    refine logSize_le_of_injOn (Function.uncurry f) ?_ ?_
    · rintro ⟨i,x⟩ ⟨_, hx⟩
      exact ⟨⟨_, ⟨_, (Tile.word c hb).sec_mem_patch _, rfl⟩, _, hx, rfl⟩, ⟨_,rfl⟩⟩
    · rintro ⟨i,x⟩ ⟨_, hx⟩ ⟨j,y⟩ ⟨_,hy⟩ eq
      rcases lt_trichotomy i j with h | rfl | h
      · exact (sep _ _ h _ _ hy hx eq.symm).elim
      · exact Prod.ext rfl (add_left_cancel (Prod.mk.inj eq).1)
      · exact (sep _ _ h _ _ hx hy eq).elim
  rw [logSize_prod univ_nonempty (show Q.Nonempty from ⟨_, Body.zero_mem _⟩),
    logSize_univ, Nat.card_fin] at cmp
  rw [Tile.gain_eq]
  change _ ≤ logSize B - logSize Q + _
  linarith [cmp.trans (logSize_prod_le ..)]

/-- Converse expansion bound: sufficient lower evidence of archimedean
growth, when depth is adequate for spacing. -/
public theorem house_le_gain (hb : b ≤ n) (hb' : b' ≤ n) (z : 𝓞 E)
    (hz : 0 < house (z : E))
    (hcap : house (z : E) ≤ c.base ^ b')
    (hu : c.base ^ b * house (z : E) + 4 * c.C * c.base ^ b' < c.base ^ n) :
    log (house (z : E)) ≤ (b' - b : ℝ) * log c.base +
      (Tile.word c hb).gain (Tile.word c hb') (c.red n z) +
      finrank ℚ E * log (2 * (c.C + 1) + 1) + log (4 * c.C + 1) := by
  have := c.C_pos
  have := c.base_pos
  let N := ⌊4 * c.C * c.base ^ b' / house (z : E)⌋₊ + 1
  let M := ⌊c.base ^ b / N⌋₊ + 1
  have np : (0 : ℝ) < N := by unfold N; positivity
  have mp : (0 : ℝ) < M := by unfold M; positivity
  have spec := gain_of_separation hb hb' z M N (by
    rw [← div_lt_iff₀ hz]
    unfold N
    push_cast
    exact Nat.lt_floor_add_one _) hu (by
      intro i
      rw [← le_div_iff₀ np]
      exact (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)).trans (Nat.floor_le (by positivity)))
  have m : c.base ^ b ≤ M * (N : ℝ) := by
    rw [← div_le_iff₀ np]
    unfold M
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have n : N * house (z : E) ≤ (4 * c.C + 1) * c.base ^ b' := by
    unfold N
    push_cast
    rw [add_mul, one_mul, add_mul (4 * _), one_mul]
    exact add_le_add ((le_div_iff₀ hz).mp (Nat.floor_le (by positivity))) hcap
  have lm := log_le_log (by positivity) m
  have ln := log_le_log (by positivity) n
  rw [log_pow, log_mul mp.ne' np.ne'] at lm
  rw [log_mul np.ne' hz.ne', log_mul (by positivity) (by positivity), log_pow] at ln
  linarith

end OAI.NumberTheory.Langlands.WeightMonodromy.LT
