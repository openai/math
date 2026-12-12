module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Moment
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

/-! # Consequences of the moment identities

* At a point where the three scaled generators E₄, E₆, Δ are algebraic
  integers, every Hecke tuple coordinate is an algebraic integer.
* Under field conjugation, matching scaled E₄, E₆ at two points
  implies a match of the finite sets of Hecke tuples as well.

Both follow from moments using finite set interpolation. For integrality
we show all powers are contained in a fixed finite ℤ-module.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

namespace Moments

variable {ι α : Type*}

/-- Isolate one point by multiplying by affine factors. -/
private lemma isolate (Good : ((ι → ℂ) → ℂ) → Prop)
    (h : Good (fun _ => 1))
    (step : ∀ f, Good f → ∀ i c d, Good (fun y => f y * (c * y i + d)))
    (x : ι → ℂ) (s : Finset (ι → ℂ)) :
    ∃ f, Good f ∧ f x = 1 ∧ ∀ y ∈ s, y ≠ x → f y = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, h, rfl, by simp⟩
  | insert y s _ ih =>
    obtain ⟨f, hf, hx, hz⟩ := ih
    by_cases he : y = x
    · exact ⟨f, hf, hx, by
        intro w hw hne
        exact hz _ ((Finset.mem_insert.mp hw).resolve_left (he.symm ▸ hne)) hne⟩

    obtain ⟨i, hi⟩ := Function.ne_iff.mp (Ne.symm he)
    let c := (x i - y i)⁻¹
    refine ⟨_, step f hf i c (-(c * y i)), ?_, ?_⟩
    · rw [hx, one_mul, ← sub_eq_add_neg, ← mul_sub]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr hi)
    · intro w hw hne
      rcases Finset.mem_insert.mp hw with rfl|hw
      · simp
      · rw [hz w hw hne, zero_mul]

variable [Fintype ι] [Fintype α]

private def mono (x : ι → ℂ) (m : ι → ℕ) := ∏ i, x i ^ m i

private def aggregate (X : α → ι → ℂ) (f : (ι → ℂ) → ℂ) (m : ι → ℕ) :=
  ∑ a, f (X a) * mono (X a) m

private lemma mono_single [DecidableEq ι] (x : ι → ℂ) (i : ι) (n : ℕ) :
    mono x (Pi.single i n) = x i ^ n := by
  simp [mono, Pi.single_apply]

private lemma change_aggregate [DecidableEq ι] (X : α → ι → ℂ)
    (f : (ι → ℂ) → ℂ) (i : ι) (c d : ℂ) (m : ι → ℕ) :
    aggregate X (fun y => f y * (c * y i + d)) m =
      c * aggregate X f (m + Pi.single i 1) + d * aggregate X f m := by
  unfold aggregate
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_

  have he : mono (X a) (m + Pi.single i 1) = mono (X a) m * mono (X a) (Pi.single i 1) := by
    simp [mono, pow_add, Finset.prod_mul_distrib]
  rw [he, mono_single]
  ring

private lemma aggregate_isolated (X : α → ι → ℂ) (f : (ι → ℂ) → ℂ) (a : α)
    (ha : f (X a) = 1) (hz : ∀ b, X b ≠ X a → f (X b) = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ m, aggregate X f m = c * mono (X a) m := by
  classical
  let s := Finset.univ.filter fun b => X b = X a
  have hs : 0 < s.card := Finset.card_pos.mpr ⟨a, by simp [s]⟩
  refine ⟨s.card, by exact_mod_cast hs.ne', fun m => ?_⟩
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  split
  · rename_i h; rw [h, ha, one_mul]
  · rename_i h; rw [hz _ h, zero_mul]

lemma transfer {β : Type*} [Fintype β] (X : α → ι → ℂ) (Y : β → ι → ℂ)
    (h : ∀ m : ι → ℕ, ∑ a, ∏ i, X a i ^ m i = ∑ b, ∏ i, Y b i ^ m i)
    (a : α) : ∃ b, X a = Y b := by
  classical
  let s := Finset.univ.image X ∪ Finset.univ.image Y
  obtain ⟨f, hf, hx, hz⟩ := isolate (fun f => ∀ m, aggregate X f m = aggregate Y f m)
    (by simpa [aggregate, mono])
    (fun f hf i c d m => by rw [change_aggregate, change_aggregate, hf, hf])
    (X a) s

  obtain ⟨c, hc, he⟩ := aggregate_isolated X f a hx (fun b =>
    hz _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))))
  by_contra! hn
  have h0 : aggregate Y f 0 = 0 := Finset.sum_eq_zero fun b _ => by
    rw [hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
      (Ne.symm (hn b)), zero_mul]
  rw [← hf, he] at h0
  exact hc (by simpa [mono] using h0)

lemma integral_of_pow_mem {M : Submodule ℤ ℂ} (hM : M.FG) {x : ℂ}
    (hx : ∀ n : ℕ, x ^ n ∈ M) : IsIntegral ℤ x := by
  let S := (Polynomial.aeval (R := ℤ) x).range
  have hs : S.toSubmodule ≤ M := by
    rintro _ ⟨p, rfl⟩
    change (Polynomial.aeval x p) ∈ M
    rw [Polynomial.aeval_eq_sum_range]
    exact M.sum_mem (fun i _ => M.smul_mem _ (hx i))
  let : Module.Finite ℤ S := Module.Finite.iff_fg.mpr (hM.of_le hs)
  let y : S := ⟨x, Polynomial.X, Polynomial.aeval_X x⟩
  exact (IsIntegral.of_finite ℤ y).map S.val

lemma integral (X : α → ι → ℂ) {M : Submodule ℤ ℂ} (hM : M.FG)
    (h : ∀ m : ι → ℕ, ∑ a, ∏ i, X a i ^ m i ∈ M)
    (a : α) (i : ι) : IsIntegral ℤ (X a i) := by
  classical
  let Good f := ∃ N : Submodule ℤ ℂ, N.FG ∧ ∀ m, aggregate X f m ∈ N
  have h1 : Good (fun _ => 1) := ⟨M, hM, by simpa [aggregate, mono]⟩
  have step f (hf : Good f) (j c d) : Good (fun y => f y * (c * y j + d)) := by
    obtain ⟨N, hn, hh⟩ := hf
    refine ⟨_, (hn.map (LinearMap.mulLeft ℤ c)).sup (hn.map (LinearMap.mulLeft ℤ d)), fun m => ?_⟩
    rw [change_aggregate]
    exact Submodule.add_mem_sup ⟨_, hh _, rfl⟩ ⟨_, hh _, rfl⟩

  obtain ⟨f, ⟨N, hn, hh⟩, hx, hz⟩ := isolate Good h1 step (X a) (Finset.univ.image X)
  obtain ⟨c, hc, he⟩ := aggregate_isolated X f a hx (fun b =>
    hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
  refine integral_of_pow_mem (hn.map (LinearMap.mulLeft ℤ c⁻¹)) fun n => ?_
  refine ⟨_, hh (Pi.single i n), ?_⟩
  rw [he, mono_single]
  exact inv_mul_cancel_left₀ hc _

end Moments

namespace Point

/-- Scaled value of Δ. -/
def disc (P : Point) := P.s ^ 12 * discriminant P.z

lemma disc_eq (P : Point) : P.disc = (P.A ^ 3 - P.B ^ 2) / 1728 := by
  rw [disc, discriminant_eq_E₄_cube_sub_E₆_sq, A, B]
  ring

lemma disc_ne {P : Point} (hs : P.s ≠ 0) : P.disc ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ hs) (discriminant_ne_zero _)

lemma rescale_disc (P : Point) (c : ℂ) : (P.rescale c).disc = c ^ 12 * P.disc := by
  simp [disc, rescale, mul_pow, mul_assoc]

/-- Points where the scaled generator values are algebraic integers. -/
structure Integral (P : Point) : Prop where
  A : IsIntegral ℤ P.A
  B : IsIntegral ℤ P.B
  disc : IsIntegral ℤ P.disc

variable {w : ℕ} {f : ℍ → ℂ}

private lemma simp_term (P : Point) (a b c : ℕ)
    (h : (w : ℤ) = 4 * a + 6 * b + 12 * c) (t : ℂ) :
    P.s ^ w * (t * E₄ P.z ^ a * E₆ P.z ^ b * discriminant P.z ^ c)
      = t * P.A ^ a * P.B ^ b * P.disc ^ c := by
  rw [show w = 4 * a + 6 * b + 12 * c by exact_mod_cast h, A, B, disc]
  simp only [pow_add, pow_mul, mul_pow]
  ring

lemma level_mem (hf : LevelPoly ⊥ w f) (P : Point) (R : Subring ℂ)
    (ha : P.A ∈ R) (hb : P.B ∈ R) (hd : P.disc ∈ R) :
    P.s ^ w * f P.z ∈ R := by
  induction hf with
  | zero => simp
  | add _ _ ih ih' => rw [Pi.add_apply, mul_add]; exact R.add_mem ih ih'
  | term a b c _ hw t ht =>
    rw [simp_term _ _ _ _ hw]
    exact R.mul_mem (R.mul_mem (R.mul_mem (bot_le (a := R) ht) (R.pow_mem ha _))
      (R.pow_mem hb _)) (R.pow_mem hd _)

theorem Integral.tuple {P : Point} (hp : P.Integral)
    {n : ℕ} (h : Hecke n) (i : Fin 3) : IsIntegral ℤ (P.tup h i) := by
  let s : Set ℂ := {P.A, P.B, P.disc}
  let S := Algebra.adjoin ℤ s
  have hs : S.toSubmodule.FG := fg_adjoin_of_finite (by simp [s])
    (by simpa [s] using And.intro hp.A (And.intro hp.B hp.disc))
  refine Moments.integral P.tup hs (fun m => ?_) h i
  change P.moment n m ∈ S
  rw [moment_eq]
  refine level_mem (moment_poly n m) P S.toSubring ?_ ?_ ?_
  all_goals change _ ∈ Algebra.adjoin ℤ s; apply Algebra.subset_adjoin; simp [s]

variable {P Q : Point}

/-- σ takes scaled values A, B of P to those of Q. -/
structure Matches (σ : ℂ ≃ₐ[ℚ] ℂ) (P Q : Point) : Prop where
  A : σ P.A = Q.A
  B : σ P.B = Q.B

variable {σ : ℂ ≃ₐ[ℚ] ℂ}

lemma Matches.disc (h : Matches σ P Q) : σ P.disc = Q.disc := by
  rw [disc_eq, map_div₀, map_sub, map_pow, map_pow, h.A, h.B, map_ofNat, disc_eq]

lemma Matches.level (h : Matches σ P Q) (hf : LevelPoly ⊥ w f) :
    σ (P.s ^ w * f P.z) = Q.s ^ w * f Q.z := by
  induction hf with
  | zero => simp
  | add _ _ ih ih' => simp only [Pi.add_apply, mul_add, map_add, ih, ih']
  | term a b c _ hw t ht =>
    obtain ⟨n, rfl⟩ := Subring.mem_bot.mp ht
    simp only [simp_term _ _ _ _ hw, map_mul, map_pow, map_intCast, h.A, h.B, h.disc]

theorem Matches.tuple (h : Matches σ P Q) {n : ℕ} (g : Hecke n) :
    ∃ g' : Hecke n, ∀ i, σ (P.tup g i) = Q.tup g' i := by
  have he (m : Fin 3 → ℕ) : σ (P.moment n m) = Q.moment n m := by
    rw [moment_eq, moment_eq]
    exact h.level (moment_poly n m)
  simp only [moment, map_sum, map_prod, map_pow] at he
  obtain ⟨g', hg'⟩ := Moments.transfer (fun g i => σ (P.tup g i)) Q.tup he g
  exact ⟨g', fun i => congrFun hg' i⟩

end Point
end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
