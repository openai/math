module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Timing.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Repertoire

/-!
# Pair scheduling and annual price margin
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

set_option autoImplicit false

open scoped Classical
open Chorale Filter
open scoped _root_.Topology

variable {Z : Finset ℕ} {ι : Type} [Fintype ι]

/-- Shared between left/right roles, between seasons, and between all the
stands tested in the year.

`fast` is the left-hand packet and `slow` the right-hand one.
`maxCards` is an upper bound on lengths of words.
`α` is an overall inflation rate: one step paid to the profile approximation
per badge; one to limit-comparison of currencies; one per slot to count
against a sticker target instead of its exact ceiling. Also used
for ratio slack in lieu of ideal grid sizes. -/
structure Festival (Z : Finset ℕ) (ι : Type) [Fintype ι] where
  fast : Pkt Z ι
  slow : Pkt Z ι
  Q : Chorale.Program Z
  maxCards : ℕ
  α : ℝ
  c : ℝ
  beat : Z → ℝ
  push : 1 < c
  room : c < α
  fine : α^(Fintype.card (Z × ι)) ≤ 1+Q.ε
  budget : α^(maxCards + Z.card + 6) ≤ 1+Q.ε
  lead : Timing fast α c Q.ε beat
  follow : Timing slow α c Q.ε beat

namespace Festival

lemma make (p q : Pkt Z ι) (Q : Chorale.Program Z) (n : ℕ) :
    ∃ f : Festival Z ι,
      f.fast = p ∧ f.slow = q ∧ f.Q = Q ∧ f.maxCards = n := by
  have small (k : ℕ) : ∀ᶠ α : ℝ in 𝓝[>] 1, α ^ k ≤ 1+Q.ε :=
    (((continuous_id'.pow k).continuousWithinAt).eventually
      (eventually_le_nhds (by simpa using Q.toDrill.pos)))
  obtain ⟨α, ha, fine, bd⟩ := (eventually_mem_nhdsWithin.and
    ((small (Fintype.card (Z × ι))).and (small (n + Z.card + 6)))).exists
  obtain ⟨c, hc, hca⟩ := exists_between (show 1 < α from ha)
  obtain ⟨beat, ⟨lead⟩, ⟨follow⟩⟩ :=
    Timing.pair p q (zero_lt_one.trans hc) hca Q.toDrill.pos
  exact ⟨⟨p, q, Q, n, α, c, beat, hc, hca, fine, bd, lead, follow⟩, rfl, rfl, rfl, rfl⟩

variable (f : Festival Z ι)

lemma expand : 1 < f.α := f.push.trans f.room
lemma cp : 0 < f.c := zero_lt_one.trans f.push
lemma ap : 0 < f.α := zero_lt_one.trans f.expand

def multiplier := f.α ^ Fintype.card (Z × ι)

lemma allowed : f.multiplier ∈ Set.Icc 1 (1+f.Q.ε) :=
  ⟨one_le_pow₀ f.expand.le, f.fine⟩

abbrev air := Timing.air (ι := ι) f.beat

lemma spend (k) (h : k ≤ f.maxCards + Z.card + 6) :
    f.α^k ≤ 1+f.Q.ε :=
  (pow_le_pow_right₀ f.expand.le h).trans f.budget

abbrev keys := Repertoire.keys f.Q

def scale : f.keys.Scale f.α := (f.keys.scale_exists f.α f.expand).some

/-- Factor sizing the extra horizon `E-H`, independent of annual prices. -/
def bumper := 2 + (1 + f.scale.need)/(f.c-1)

lemma thick : 1 < f.bumper := by
  have hp := sub_pos.mpr f.push
  have hn := f.scale.need_pos
  unfold bumper
  exact lt_add_of_lt_of_nonneg (by norm_num) (by positivity)

def premium := 1 + f.bumper + f.scale.need

lemma safe : f.premium < f.c * f.bumper := by
  have h : (1+f.scale.need)/(f.c-1) < f.bumper := by
    unfold bumper
    exact lt_add_of_pos_left _ (by norm_num)
  rw [div_lt_iff₀ (sub_pos.mpr f.push)] at h
  unfold premium
  linarith

lemma reserve_exists {H : ℝ} (hp : 0 < H) :
    ∃ t : ℝ, 0 < t ∧ ∀ g ∈ f.keys.notes, 0 < g →
      t ≤ f.c/g * (f.bumper*H) := by
  suffices h : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ g : f.keys.Key, 0 < (g : ℝ) → t ≤ f.c/g*(f.bumper*H) by
    obtain ⟨t, ht, g⟩ := (eventually_mem_nhdsWithin.and h).exists
    exact ⟨t, ht, fun z hz => g ⟨z, hz⟩⟩
  rw [eventually_all]
  intro g
  rw [eventually_all]
  exact fun h => nhdsWithin_le_nhds (ge_mem_nhds
    (mul_pos (div_pos f.cp h) (mul_pos (zero_lt_one.trans f.thick) hp)))

def program (H : ℝ) (hp : 0 < H) : Program where
  keys := f.keys
  pad := f.α
  pad_gt := f.expand
  scale := f.scale
  launches := Repertoire.starts f.Q
  zero := Repertoire.zero f.Q
  H := H
  E := H + f.bumper*H
  P := f.premium*H
  far g := f.c/g*(f.bumper*H)
  pay := (f.reserve_exists hp).choose
  Hpos := hp
  HE := le_add_of_nonneg_right (mul_pos (zero_lt_one.trans f.thick) hp).le
  Buffer := by unfold premium; apply le_of_eq; ring
  pay_pos := (f.reserve_exists hp).choose_spec.1
  near {g} := (f.reserve_exists hp).choose_spec.2 g
  late {g} _ hg := calc
    _ < (f.c*f.bumper)*H := mul_lt_mul_of_pos_right f.safe hp
    _ = _ := by field_simp

/-- Price slack independent of venue scale. -/
def spare (total : ℝ) : Slack Tint where
  tint := fun _ => Repertoire.floor f.Q
  high := total + Z.card * (f.premium*total)

end Festival

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
