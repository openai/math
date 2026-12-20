module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Flag.Mass
public import OAI.NumberTheory.ShaFiniteness.Thermal.Game.Band

/-!
## The game of a family of flags
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal

open OAI.NumberTheory.HeckeWeil.AR Real
open scoped BigOperators

/-- Leg parameter: root (none) negative, endpoints positive. -/
@[simp] def α (p : Param) {ι : Type} : Option ι → ℝ
  | none => -(1 / ρ p)
  | some _ => 1 / θ p

section
variable (p : Param) {ι : Type}

lemma α_neg : α p (none : Option ι) < 0 :=
  neg_neg_of_pos (one_div_pos.mpr (ρ_pos p))

lemma α_pos (i : ι) : 0 < α p (some i) :=
  one_div_pos.mpr (θ_pos p)

lemma α_ne (l : Option ι) : α p l ≠ 0 := by
  cases l with
  | none => exact (α_neg p).ne
  | some i => exact (α_pos p i).ne'

end

universe u

/-- A capped flag per leg. -/
@[ext] structure Lab (p : Param) (ι : Type) (L : Type u) [FlagTheory.{u}] [RankLat L] where
  x : Option ι → F L
  cap (l) : Capped (x l)

namespace Lab

variable {p : Param} {ι : Type} [FlagTheory.{u}] {L : Type u} [RankLat L]
  (X : Lab p ι L)

def μ (l : Option ι) := mass (α p l) (X.x l)

lemma strict (l) : StrictMono (X.μ l) := mass_strict (α_ne p l) (X.cap l)

lemma nn (l) (I : Seg L) : 0 ≤ I.d (X.μ l) :=
  I.d_nonneg (X.strict l).monotone

lemma μ_bot (l) : X.μ l ⊥ = 0 := mass_bot ..

lemma sub : Submod (X.μ none) := by
  intro U V
  unfold μ mass
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonpos_left (pot_supermod _ _ U V) (α_neg p).le

lemma supermod (i) : Supermod (X.μ (some i)) := by
  intro U V
  unfold μ mass
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (pot_supermod _ _ U V) (α_pos p i).le

def Supported (D : CompleteSublattice L) := ∀ l, Lives D (X.x l)

instance : Zero (Lab p ι L) := ⟨⟨fun _ => 0, fun _ => capped_zero⟩⟩

@[simp] lemma zero_x (l) : (0 : Lab p ι L).x l = 0 := rfl

lemma μ_zero (l) : (0 : Lab p ι L).μ l = len := mass_zero (α_ne p l)

variable [Fintype ι]

def game : Game p L where
  a := X.μ none
  b U := 𝔼 i, X.μ (some i) U
  mono_a := (X.strict _).monotone
  mono_b := fun _ _ h => avg_le fun _ => (X.strict _).monotone h
  sub_a := X.sub
  sup_b U V := by
    simp only [← Finset.expect_add_distrib]
    exact avg_le fun i => X.supermod i U V

lemma game_a : X.game.a = X.μ none := rfl
lemma game_b (U) : X.game.b U = 𝔼 i, X.μ (some i) U := rfl

lemma d_b (I : Seg L) : I.d X.game.b = 𝔼 i, I.d (X.μ (some i)) :=
  (Finset.expect_sub_distrib ..).symm

lemma d_le_b (i : ι) (I : Seg L) : I.d (X.μ (some i)) ≤ N ι * I.d X.game.b := by
  rw [d_b]
  exact single_le_avg (f := fun j => I.d (X.μ (some j))) (fun _ => X.nn _ _) i

lemma projectsCost {D} (h : X.Supported D) (z : ℝ) : ProjectsCost D (X.game.obj z) := by
  have hpot (l) : ProjectsCost D (fun U => -pot (α p l) (X.x l) U) :=
    projectsCost_pair _ (heat_lives _ (h l) (X.cap l))
  have hroot : ProjectsCost D (X.μ none) := by
    have h := (hpot none).mul (neg_nonneg.mpr (α_neg (ι := ι) p).le)
    simpa only [neg_mul_neg] using! h
  have hend (i : ι) : ProjectsCost D (fun U => -X.μ (some i) U) := by
    have h := (hpot (some i)).mul (α_pos p i).le
    simpa only [mul_neg] using! h
  have h := (hroot.mul (exp_pos (K p * z)).le).add (projectsCost_avg hend)
  simpa only [Finset.expect_neg_distrib, ← sub_eq_add_neg] using! h

lemma optimal {D} (h : X.Supported D) {I : Seg L} (ha : I.fst ∈ D) (hb : I.snd ∈ D) (z : ℝ) :
    ∃ U ∈ D, X.game.Opt I z U :=
  X.game.exists_opt_mem I z (X.projectsCost h z) ha hb

lemma zero_a : (0 : Lab p ι L).game.a = len := μ_zero _

variable [Nonempty ι]

lemma zero_b : (0 : Lab p ι L).game.b = len := by
  ext; simp [game_b, μ_zero]

lemma zero_band (I : Seg L) : (0 : Lab p ι L).game.Band I 0 0 :=
  Game.band_zero (zero_a.trans zero_b.symm)

lemma zero_value : (0 : Lab p ι L).game.value ⊤ = total L := by
  rw [Game.value_diag (zero_a.trans zero_b.symm), zero_a]
  simp [Seg.d, Seg.top_fst, Seg.top_snd]

omit [Nonempty ι] in
lemma near (Y : Lab p ι L) (e : ℝ)
    (lo : ∀ l, shift (X.x l) (-e) ≤ Y.x l)
    (hi : ∀ l, Y.x l ≤ shift (X.x l) e) :
    X.game.Near Y.game e := by
  have move (l) (s : ℝ) (I : Seg L) :
      I.d (mass (α p l) (shift (X.x l) s)) = exp (α p l * s) * I.d (X.μ l) :=
    d_mass_shift _ (X.cap l) s I
  constructor
  · intro I
    rw [game_a, game_a, show -e / ρ p = α p (none : Option ι) * e by simp [div_eq_mul_inv]; ring,
      ← move]
    exact d_mass_anti (α_neg p).le (Y.cap _) ((X.cap _).shift _) (hi _) _
  · intro I
    rw [game_a, game_a, show e / ρ p = α p (none : Option ι) * -e by simp [div_eq_mul_inv]; ring,
      ← move]
    exact d_mass_anti (α_neg p).le ((X.cap _).shift _) (Y.cap _) (lo _) _
  · intro I
    rw [d_b, d_b, Finset.mul_expect]
    refine avg_le fun i => ?_
    rw [show -e / θ p = α p (some i) * -e by simp [div_eq_mul_inv]; ring, ← move]
    exact d_mass_mono (α_pos p i).le ((X.cap _).shift _) (Y.cap _) (lo _) _
  · intro I
    rw [d_b, d_b, Finset.mul_expect]
    refine avg_le fun i => ?_
    rw [show e / θ p = α p (some i) * e by simp [div_eq_mul_inv]; ring, ← move]
    exact d_mass_mono (α_pos p i).le (Y.cap _) ((X.cap _).shift _) (hi _) _

lemma exists_band (I : Seg L) : ∃ e : ℝ, X.game.Band I (-e) e := by
  choose l u h using X.cap
  obtain ⟨e, he⟩ := (Set.finite_range (fun i => max (-l i) (u i))).bddAbove
  have hm (i) := max_le_iff.mp (he (Set.mem_range_self i))
  have hn : (0 : Lab p ι L).game.Near X.game e :=
    near 0 _ _ (fun i => (anchor_mono (neg_le.mp (hm i).1)).trans (h i).1)
      (fun i => (h i).2.trans (anchor_mono (hm i).2))
  exact ⟨e, by simpa using (zero_band I).perturb hn⟩

end Lab
end OAI.NumberTheory.ShaFiniteness.Thermal
