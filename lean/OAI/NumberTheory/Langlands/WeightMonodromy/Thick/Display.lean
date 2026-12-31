module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Map
public import OAI.ArithmeticGeometry.Langlands.House.Geometry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OKMod.House

/-!
# Displaying port elements

Each digit port has representatives of controlled archimedean growth. Errors of
the same growth that vanish modulo the port are tiny, by packing. For a tile
we can use the centered literal as a display.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thick

open ArithmeticGeometry.Langlands ArithmeticIntersections

open Filter Topology Real NumberField

/-- A positive sequence with a given exponential growth rate. -/
structure Speed (a : ℕ → ℝ) (r : ℝ) : Prop where
  pos : ∀ j, 0 < a j
  lim : Tendsto (fun j => log (a j) / N j) U.f (𝓝 r)

variable {a b : ℕ → ℝ} {r s : ℝ}

namespace Speed

lemma const {c : ℝ} (h : 0 < c) : Speed (fun _ => c) 0 :=
  ⟨fun _ => h, tendsto_const_nhds.div_atTop tendsto_N⟩

lemma mul (ha : Speed a r) (hb : Speed b s) : Speed (fun j => a j * b j) (r + s) := by
  refine ⟨fun j => mul_pos (ha.pos j) (hb.pos j), ?_⟩
  refine (ha.lim.add hb.lim).congr' (Eventually.of_forall fun j => ?_)
  dsimp only
  rw [log_mul (ha.pos j).ne' (hb.pos j).ne', add_div]

lemma const_mul {c : ℝ} (hc : 0 < c) (ha : Speed a r) : Speed (fun j => c * a j) r := by
  simpa only [zero_add] using (const hc).mul ha

lemma div (ha : Speed a r) (hb : Speed b s) : Speed (fun j => a j / b j) (r - s) := by
  refine ⟨fun j => div_pos (ha.pos j) (hb.pos j), ?_⟩
  refine (ha.lim.sub hb.lim).congr' (Eventually.of_forall fun j => ?_)
  dsimp only
  rw [log_div (ha.pos j).ne' (hb.pos j).ne', sub_div]

lemma max (ha : Speed a r) (hb : Speed b s) :
    Speed (fun j => max (a j) (b j)) (max r s) := by
  refine ⟨fun j => (ha.pos j).trans_le (le_max_left ..), ?_⟩
  refine (ha.lim.max hb.lim).congr' (Eventually.of_forall fun j => ?_)
  dsimp only
  rw [max_div_div_right (N_pos j).le]
  rcases le_total (a j) (b j) with h | h
  · rw [max_eq_right h, max_eq_right (log_le_log (ha.pos j) h)]
  · rw [max_eq_left h, max_eq_left (log_le_log (hb.pos j) h)]

lemma exponential (r : ℝ) : Speed (fun j => exp (r * N j)) r := by
  refine ⟨fun _ => exp_pos _, tendsto_const_nhds.congr' ?_⟩
  exact Eventually.of_forall fun j => by simp [(N_pos j).ne']

end Speed

variable {K : GField} {X Y : ℕ → Type}

/-- Archimedean growth bound for a family of functions, uniform over inputs. -/
def Growth (f : (j : ℕ) → X j → 𝓞 K) (r : ℝ) : Prop :=
  ∃ a, Speed a r ∧ ∀ j x, house (f j x : K) ≤ a j

section
variable {f g : (j : ℕ) → X j → 𝓞 K}

lemma Growth.pre (hf : Growth f r) (y : (j : ℕ) → Y j → X j) :
    Growth (fun j x => f j (y j x)) r := by
  obtain ⟨a, ha, h⟩ := hf
  exact ⟨a, ha, fun j x => h j (y j x)⟩

lemma Growth.mono (hf : Growth f r) (le : r ≤ s) : Growth f s := by
  obtain ⟨a, ha, h⟩ := hf
  have ht := ha.max (Speed.exponential s)
  rw [max_eq_right le] at ht
  exact ⟨_, ht, fun j x => (h j x).trans (le_max_left ..)⟩

lemma Growth.mul (hf : Growth f r) (hg : Growth g s) :
    Growth (fun j x => f j x * g j x) (r + s) := by
  obtain ⟨a, ha, h⟩ := hf
  obtain ⟨b, hb, h'⟩ := hg
  exact ⟨_, ha.mul hb, fun j x => (house_mul_le ..).trans
    (mul_le_mul (h j x) (h' j x) (house_nonneg _) (ha.pos j).le)⟩

lemma Growth.sub (hf : Growth f r) (hg : Growth g r) :
    Growth (fun j x => f j x - g j x) r := by
  obtain ⟨a, ha, h⟩ := hf
  obtain ⟨b, hb, h'⟩ := hg
  have ht := (ha.max hb).const_mul zero_lt_two
  rw [max_self] at ht
  refine ⟨_, ht, fun j x => (House.house_sub_le ..).trans ?_⟩
  rw [two_mul]
  exact add_le_add ((h j x).trans (le_max_left ..)) ((h' j x).trans (le_max_right ..))

end

namespace Port

variable (p : Port K)

lemma tendsto_logCard :
    Tendsto (fun j => logCard (p.cell j) / N j) U.f (𝓝 (K.d * p.width)) := by
  rw [← p.rate_eq_width]
  exact scale.tendsto_rate p.label.lab

open scoped nonZeroDivisors

abbrev frac (j : ℕ) : FractionalIdeal (𝓞 K)⁰ K := p.ideal j

lemma frac_ne (j : ℕ) : p.frac j ≠ 0 :=
  FractionalIdeal.coeIdeal_ne_zero.mpr (p.properSize j)

lemma radius_speed : Speed (fun j => House.radius (p.frac j)) p.width := by
  refine ⟨fun j => House.radius_pos (p.frac_ne j), ?_⟩
  have hd : (K.d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr K.d_pos.ne'
  have h := p.tendsto_logCard.div_const (K.d : ℝ)
  rw [mul_div_cancel_left₀ _ hd] at h
  refine h.congr' (Eventually.of_forall fun j => ?_)
  dsimp only
  rw [div_eq_iff hd, mul_comm, ← mul_div_assoc, ← log_pow]
  have e : House.radius (p.frac j) ^ K.d = Nat.card (p.cell j) := by
    rw [House.radius_pow, frac, FractionalIdeal.coeIdeal_absNorm,
      Rat.cast_natCast, Ideal.absNorm_apply]
    rfl
  rw [e, logCard]

/-- Small representatives. -/
structure Display where
  val : (j : ℕ) → p.cell j → 𝓞 K
  red : ∀ j x, p.red j (val j x) = x
  growth : Growth val p.width

lemma has_display : Nonempty p.Display := by
  obtain ⟨B, hB, hb⟩ := House.exists_smallSpan K
  let c : ℝ := (K.d * B) ^ 2
  have hd := K.d_pos
  have hc : 0 < c := by unfold c; positivity
  have each (j : ℕ) (x : p.cell j) :
      ∃ y : 𝓞 K, p.red j y = x ∧ house (y : K) ≤ c * House.radius (p.frac j) := by
    obtain ⟨x, rfl⟩ := p.surjective_red j x
    obtain ⟨z, h, hz⟩ := hb.representative (p.frac_ne j) x
    obtain ⟨w, hw, he⟩ := (FractionalIdeal.mem_coeIdeal _).mp h
    refine ⟨x - w, ?_, ?_⟩
    · have h0 : p.red j w = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hw
      rw [map_sub, h0, sub_zero]
    · change house ((x : K) - algebraMap (𝓞 K) K w) ≤ _
      rw [he, sub_sub_cancel]
      exact hz
  choose f hf hb' using each
  exact ⟨⟨f, hf, _, p.radius_speed.const_mul hc, hb'⟩⟩

lemma tiny_after [∀ j, Nonempty (X j)]
    {f : (j : ℕ) → X j → 𝓞 K} (hf : Growth f p.width)
    (h0 : ∀ j x, p.red j (f j x) = 0) (g : (j : ℕ) → 𝓞 K → Y j)
    {h : (j : ℕ) → X j → Y j} (he : ∀ j x, g j (f j x) = h j x) :
    scale.Tiny (fun j => Set.range (h j)) := by
  obtain ⟨R, hR, hf⟩ := hf
  let T j := 2 * R j / House.radius (p.frac j)
  have hT : Speed T 0 := by
    simpa only [sub_self] using (hR.const_mul zero_lt_two).div p.radius_speed
  let A j := 2 * max (T j) 1
  have hA : Speed A 0 := by
    simpa only [max_self] using (hT.max (Speed.const zero_lt_one)).const_mul zero_lt_two
  unfold LabScale.Tiny
  have lim := hA.lim.const_mul (K.d : ℝ)
  rw [mul_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun j => div_nonneg (logCard_nonneg _) (N_pos j).le) (fun j => ?_)
  change logCard _ / N j ≤ (K.d : ℝ) * (log (A j) / N j)
  rw [← mul_div_assoc, ← log_pow]
  apply div_le_div_of_nonneg_right _ (N_pos j).le
  let S := Set.range (fun x => (f j x : K))
  obtain ⟨hs, hs'⟩ := House.packing (S := S) (hT.pos j).le (p.frac_ne j) (by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    have hm (x) : (f j x : K) ∈ p.frac j :=
      (FractionalIdeal.mem_coeIdeal _).mpr
        ⟨_, Ideal.Quotient.eq_zero_iff_mem.mp (h0 j x), rfl⟩
    refine ⟨(p.frac j).coeToSubmodule.sub_mem (hm x) (hm y), (House.house_sub_le ..).trans ?_⟩
    rw [show T j * _ = _ from div_mul_cancel₀ (2 * R j) (p.radius_speed.pos j).ne', two_mul]
    exact add_le_add (hf j x) (hf j y))
  have : Finite S := hs
  choose w hw using (fun y : Set.range (h j) => y.property)
  let i (y : Set.range (h j)) : S := ⟨f j (w y), w y, rfl⟩
  have hi : Function.Injective i := by
    intro x y e
    have e' : f j (w x) = f j (w y) := Subtype.ext (congrArg (fun s : S => s.val) e)
    exact Subtype.ext ((hw x).symm.trans (by rw [← he, e', he, hw]))
  refine (logCard_le_of_injective hi).trans (log_le_log (Nat.cast_pos.mpr Nat.card_pos) ?_)
  rw [Nat.card_coe_set_eq]
  refine hs'.trans (pow_le_pow_left₀ (by linarith [hT.pos j]) ?_ _)
  rw [show A j = _ from two_mul (max (T j) 1)]
  exact add_le_add (le_max_left ..) (le_max_right ..)

end Port

def tileDisplay (K : GField) (p : Nat.Primes) (D : ℝ) : (tile K p D).Display where
  val := literal K p D
  red := red_literal K p D
  growth := by
    have hs : Speed (fun j => (tileModulus p D j : ℕ)) (max D 0) :=
      ⟨fun j => Nat.cast_pos.mpr (tileModulus p D j).pos, tendsto_tileModulus p D⟩
    have hc : 0 < OKMod.repBound K + 1 :=
      add_pos_of_nonneg_of_pos (OKMod.repBound_nonneg K) zero_lt_one
    rw [tile_width]
    refine ⟨_, hs.const_mul hc, fun j x => ?_⟩
    rw [mul_comm]
    exact (OKMod.house_rep (n := tileModulus p D j) x).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _))

lemma growth_literal (K : GField) (p : Nat.Primes) (D : ℝ) :
    Growth (literal K p D) (max D 0) := by
  rw [← tile_width K p D]
  exact (tileDisplay K p D).growth

end OAI.NumberTheory.Langlands.WeightMonodromy.Thick
