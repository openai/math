module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.BoxBasic
public import OAI.NumberTheory.Langlands.FinLaw.Basic
public import OAI.NumberTheory.Langlands.FinLaw.Map

/-!
# Floors and carries

A few convenience inequalities exploiting uniform measure and translation
invariance on boxes. They will let us conveniently bound carry entropy via
the first absolute moment.

Here we expose a bin as a congruence class of a floor, suited for the later
arguments. We also use short names for width (bin count), pitch, and point
coordinates in blur units.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression
open FinLaw

section
variable {g x y : ℝ}

lemma frac_range (x : ℝ) : x - ⌊x⌋ ∈ Set.Ico (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (Int.floor_le x), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)⟩

lemma Cong.frac (h : Cong (ticks 1) x y) :
    x - ⌊x⌋ = y - ⌊y⌋ := by
  have hf (a : ℤ) : Cong (ticks 1) (a:ℝ) 0 :=
    Cong.zero_iff.mpr (mem_ticks.mpr ⟨a, (mul_one _).symm⟩)
  exact tick_unique (h.sub ((hf _).trans (hf _).symm)).mem (frac_range x) (frac_range y)

lemma Cong.floor (h : Cong (ticks g) x y) (hg : g ∈ ticks 1) :
    Cong (ticks g) (⌊x⌋:ℝ) (⌊y⌋:ℝ) := by
  refine Cong.of_mem ?_
  rw [← sub_eq_sub_iff_sub_eq_sub.mp (h.mono (ticks_le hg)).frac]
  exact h.mem


lemma floor_add_tick (x : ℝ) (hy : y ∈ ticks 1) :
    (⌊x + y⌋:ℝ) = (⌊x⌋:ℝ) + y := by
  obtain ⟨n, rfl⟩ := mem_ticks.mp hy
  rw [mul_one, Int.floor_add_intCast, Int.cast_add]

lemma floor_block_range (hg : 0 < g) (hw : g ∈ ticks 1) (x : ℝ) :
    (⌊x⌋:ℝ) - snap g x ∈ Set.Ico 0 g := by
  rw [sub_eq_add_neg, ← floor_add_tick x
    ((ticks 1).neg_mem (ticks_le hw (snap_mem g x))), ← sub_eq_add_neg]
  have h := sub_snap hg x
  refine ⟨?_, (Int.floor_le _).trans_lt h.2⟩
  exact_mod_cast Int.floor_nonneg.mpr h.1

lemma floor_unique (hg : 0 < g) (hw : g ∈ ticks 1)
    (h : Cong (ticks g) (⌊x⌋:ℝ) (⌊y⌋:ℝ)) (block : ⌊x / g⌋ = ⌊y / g⌋) :
    (⌊x⌋:ℝ) = ⌊y⌋ := by
  have e : snap g x = snap g y := by rw [snap, snap, block]
  exact sub_left_inj.mp (tick_unique (h.sub (.refl _)).mem
    (e ▸ floor_block_range hg hw x) (floor_block_range hg hw y))

lemma Cong.tick_div (h : Cong (ticks g) x y) (a : ℝ) :
    Cong (ticks (g / a)) (x / a) (y / a) := by
  rw [Cong.iff, ← sub_div]; exact Compression.tick_div h.mem a
end

section Mean
variable {Ω : Type*} [Finite Ω] [Nonempty Ω]

lemma expect_equiv {Y : Type*} [Finite Y] [Nonempty Y] (e : Ω ≃ Y) (f : Y → ℝ) :
    (unif Ω).expect (fun a => f (e a)) = (unif Y).expect f := by
  rw [← map_unif_equiv e, expect_map]

def carry (x d : ℝ) : ℤ := ⌊x + d⌋ - ⌊x⌋

lemma mean_carry (x d : Ω → ℝ) (e : Ω ≃ Ω)
    (dx : ∀ a, Cong (ticks 1) (x (e a)) (x a + d a)) (de : ∀ a, d (e a) = d a) :
    (unif Ω).expect (fun a => |(carry (x a) (d a):ℝ)|) =
      (unif Ω).expect (fun a => |d a|) := by
  let R a := x a - ⌊x a⌋
  let z a := if 0 ≤ d a then R a else -R a
  have h a : |(carry (x a) (d a):ℝ)| = |d a| + (z a - z (e a)) := by
    unfold z R
    rw [de, (dx a).frac, carry, Int.cast_sub]
    split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.mpr ?_), abs_of_nonneg h]
      · ring
      · exact_mod_cast Int.floor_mono (le_add_of_nonneg_right (a := x a) h)
    · have h := (not_le.mp h).le
      rw [abs_of_nonpos (sub_nonpos.mpr ?_), abs_of_nonpos h]
      · ring
      · exact_mod_cast Int.floor_mono (add_le_of_nonpos_right (a := x a) h)
  simp_rw [h]
  rw [expect_add, expect_sub, expect_equiv, sub_self, add_zero]


lemma rough_carry (x d : Ω → ℝ) {h k : ℝ} (hk : 0 < k) (hd : ∀ a, |d a| ≤ h)
    (even : ∀ u ∈ ticks k, ∃ e : Ω ≃ Ω, ∀ a, Cong (ticks 1) (x (e a)) (x a + u)) :
    (unif Ω).expect (fun a => |(carry (x a) (d a):ℝ)|) ≤ 2 * (h + k) := by
  let b := -snap k (-h)
  have hb := sub_snap hk (-h)
  have lo : h ≤ b := by unfold b; linarith [hb.1]
  have nn : 0 ≤ b := (abs_nonneg _).trans ((hd (Classical.arbitrary Ω)).trans lo)
  have hi : b ≤ h + k := by unfold b; linarith [hb.2]
  have E u (hu : u ∈ ticks k) : (unif Ω).expect (fun a => |(carry (x a) u:ℝ)|) = |u| := by
    obtain ⟨e, he⟩ := even u hu
    simpa using mean_carry x (fun _ => u) e he (fun _ => rfl)
  have mono a ⦃u v⦄ (le : u ≤ v) : (carry (x a) u:ℝ) ≤ carry (x a) v :=
    Int.cast_le.mpr (sub_le_sub_right (Int.floor_mono (by gcongr)) _)


  have f a : |(carry (x a) (d a):ℝ)| ≤ |(carry (x a) b:ℝ)| + |(carry (x a) (-b):ℝ)| := by
    obtain ⟨l, r⟩ := abs_le.mp ((hd a).trans lo)
    exact abs_le.mpr ⟨neg_le.mpr ((neg_le_neg (mono a l)).trans
      (le_add_of_nonneg_of_le (abs_nonneg _) (neg_le_abs _))),
      (mono a r).trans (le_add_of_le_of_nonneg (le_abs_self _) (abs_nonneg _))⟩
  refine ((unif Ω).expect_mono (fun a _ => f a)).trans ?_
  have tb : b ∈ ticks k := (ticks _).neg_mem (snap_mem ..)
  rw [expect_add, E _ tb, E _ ((ticks k).neg_mem tb), abs_neg b, abs_of_nonneg nn, two_mul]
  exact add_le_add hi hi

end Mean

lemma rough_block {Ω : Type*} [Finite Ω] [Nonempty Ω] (x d : Ω → ℝ) {h k b : ℝ}
    (hb : 0 < b) (hk : 0 < k) (hd : ∀ a, |d a| ≤ h)
    (hx : ∀ a, x a ∈ Set.Ico 0 b)
    (even : ∀ u ∈ ticks k, ∃ e : Ω ≃ Ω, ∀ a, Cong (ticks b) (x (e a)) (x a + u)) :
    (unif Ω).expect (fun a => |(⌊(x a + d a) / b⌋:ℝ)|) ≤ 2 * ((h + k) / b) := by
  have m a : ⌊(x a + d a) / b⌋ = carry (x a / b) (d a / b) := by
    have hz : ⌊x a / b⌋ = 0 := Int.floor_eq_zero_iff.mpr
      ⟨div_nonneg (hx a).1 hb.le, (div_lt_one hb).mpr (hx a).2⟩
    rw [carry, hz, sub_zero, add_div]
  simp_rw [m]
  rw [add_div]
  refine rough_carry _ _ (div_pos hk hb) (fun a => ?_) ?_
  · rw [abs_div, abs_of_pos hb]
    gcongr; exact hd _
  · intro u hu
    have hum : u * b ∈ ticks k := by simpa only [div_mul_cancel₀ _ hb.ne'] using tick_mul hu b
    obtain ⟨e, he⟩ := even _ hum
    refine ⟨e, fun a => ?_⟩
    simpa [div_self hb.ne', add_div, mul_div_cancel_right₀ _ hb.ne'] using (he a).tick_div b


namespace Cell

variable (c : Cell)

/-- Width and pitch as real numbers, in blur units. -/
abbrev w : ℝ := c.bins.val

abbrev pitch := c.mesh 1

abbrev pt := c.point 1

lemma side_one : c.side 1 = c.w := mul_one _

lemma w_pos : 0 < c.w := by unfold w; positivity

lemma pitch_pos : 0 < c.pitch := c.mesh_pos zero_lt_one

lemma pitch_le_one : c.pitch ≤ 1 := by
  have : 1 ≤ (c.depth.val:ℝ) := by exact_mod_cast c.depth.pos
  exact one_div_le_one_div_of_le zero_lt_one this |>.trans (by norm_num)

lemma w_tick : c.w ∈ ticks 1 := c.side_one ▸ c.side_tick 1

lemma pt_range (x) : c.pt x ∈ Set.Ico 0 c.w := c.side_one ▸ c.point_Ico zero_lt_one x

lemma floor_pt (x) : (⌊c.pt x⌋:ℝ) = (c.bin x).val := by
  simpa only [pt, snap, div_one, mul_one] using c.snap_point zero_lt_one x

/-- Physical displacement carried by a label (in blur units, cyclic). -/
def At (x : c.Noise) (u : ℝ) : Prop := Cong (ticks c.w) (c.pt x) u

lemma at_pt (x) : c.At x (c.pt x) := Cong.refl _

lemma at_zero : c.At 0 0 := by simpa using c.at_pt 0

lemma exists_at {u : ℝ} (hu : u ∈ ticks c.pitch) : ∃ x, c.At x u := by
  unfold At
  rw [← c.side_one]
  exact (c.trans_point zero_lt_one).cover _ hu


lemma at_scaled {σ : ℝ} (hs : 0 < σ) (x) {u}
    (h : Cong (ticks (c.side σ)) (c.point σ x) u) : c.At x (u / σ) := by
  have := h.tick_div σ
  rwa [side, mul_div_cancel_right₀ _ hs.ne', c.point_one_div hs] at this

namespace At
variable {c} {x y : c.Noise} {u v : ℝ}

lemma cong (h : c.At x u) : Cong (ticks c.w) (c.pt x) u := h

lemma add (h : c.At x u) (k : c.At y v) : c.At (x + y) (u + v) := by
  have p := c.point_add 1 x y
  rw [c.side_one] at p
  exact p.trans (h.cong.add k.cong)

lemma zsmul (h : c.At x u) (j : ℤ) : c.At (j • x) ((j:ℝ) * u) := by
  have p := c.point_zsmul 1 j x
  rw [c.side_one] at p
  apply p.trans
  rw [Cong, ← zsmul_eq_mul, map_zsmul, map_zsmul, h.cong.eq]

lemma neg (h : c.At x u) : c.At (-x) (-u) := by simpa using h.zsmul (-1)

lemma sub (h : c.At x u) (k : c.At y v) : c.At (x - y) (u - v) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg

lemma bin_eq (h : c.At x u) (k : c.At y v) :
    c.bin x = c.bin y ↔ Cong (ticks c.w) (⌊u⌋:ℝ) (⌊v⌋:ℝ) := by
  have p := h.cong.floor c.w_tick
  have q := k.cong.floor c.w_tick
  rw [c.floor_pt] at p q

  have r (a : c.Bin) : (a.val:ℝ) ∈ Set.Ico 0 c.w :=
    ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr a.isLt⟩
  rw [Cong, ← p.eq, ← q.eq]
  exact ⟨fun e => by rw [e], fun e =>
    Fin.ext (Nat.cast_inj.mp (tick_unique (Cong.mem e) (r _) (r _)))⟩

end At

end Cell

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
