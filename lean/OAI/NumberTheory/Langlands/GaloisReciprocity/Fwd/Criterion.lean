module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Spectrum
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Lever

/-!
# Exposed spectrum criterion

If a positive sum of distinct-simple characters has spectra and satisfies
Cayley–Hamilton in the sense below (in the situation of a Burst), and
the spectrum at some group element is exposed in degree three times
that of the Cayley–Hamilton equation, with peak multiplicity one,
then some coefficient is one exactly.

We also derive that Cayley–Hamilton hypothesis from having spectra of fixed
cardinality (`TraceSpect.level_zero`).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open Multiset Polynomial

private def signed (s : Multiset ℂ) (m : ℕ) :=
  ((s.map Neg.neg).powersetCard m |>.map Multiset.prod).sum

private lemma signed_zero (s) : signed s 0 = 1 := by simp [signed]

private lemma signed_cons (s) (a) (m) :
    signed (a ::ₘ s) (m + 1) = signed s (m + 1) - a * signed s m := by
  simp only [signed, map_cons, powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    map_map, Function.comp_def, prod_cons, sum_map_mul_left, sum_map_neg, neg_mul, ← sub_eq_add_neg]

set_option backward.isDefEq.respectTransparency.types false in
private lemma signed_step (s : Multiset ℂ) (m : ℕ) :
    (s.map fun z => z * signed (s.erase z) m).sum = -((m : ℂ) + 1) * signed s (m + 1) := by
  induction s using Multiset.induction_on generalizing m with
  | empty => simp [signed]
  | cons a s ih =>
    rw [map_cons, sum_cons, erase_cons_head, signed_cons]
    cases m with
    | zero =>
      simp only [signed_zero]
      specialize ih 0
      simp only [signed_zero] at ih
      rw [ih]
      push_cast
      ring
    | succ m =>
      have e (z) (hz : z ∈ s) :
          z * signed ((a ::ₘ s).erase z) (m + 1) =
            z * signed (s.erase z) (m + 1) - a * (z * signed (s.erase z) m) := by
        have : (a ::ₘ s).erase z = a ::ₘ s.erase z := by
          by_cases h : a = z
          · rw [h, erase_cons_head, cons_erase hz]
          · exact erase_cons_tail _ h
        rw [this, signed_cons]
        ring
      rw [map_congr rfl e, sum_map_sub, sum_map_mul_left, ih, ih]
      push_cast
      ring

variable {A : Type*} [Ring A] [Algebra ℂ A] {t : A →ₗ[ℂ] ℂ} {x : A}

public theorem TraceSpect.level_zero {s} (h : TraceSpect t x s) :
    level t x s.card = 0 := by
  have aux (m : ℕ) : ∃ P : ℂ[X], level t x m = aeval x P ∧
      ∀ z ∈ s, P.eval z = signed (s.erase z) m := by
    induction m with
    | zero => exact ⟨1, by simp [level, signed_zero]⟩
    | succ m ih =>
      obtain ⟨P, ex, spec⟩ := ih
      refine ⟨X * P + C (signed s (m + 1)), ?_, ?_⟩
      · have tr : t (x * level t x m) = -((m : ℂ) + 1) * signed s (m + 1) := by
          have := h.trace_eval (X * P)
          rw [map_mul, aeval_X, ← ex,
            map_congr rfl (g := fun z => z * signed (s.erase z) m)
              (fun z hz => by rw [eval_mul, eval_X, spec z hz]), signed_step] at this
          exact this
        have ne : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        dsimp only [level]
        rw [tr, neg_mul, mul_neg, inv_mul_cancel_left₀ ne, neg_smul, sub_neg_eq_add,
          ex, Algebra.smul_def, mul_one, _root_.map_add, map_mul, aeval_X, aeval_C]
      · intro z hz
        have := signed_cons (s.erase z) z m
        rw [cons_erase hz] at this
        rw [eval_add, eval_C, eval_mul, eval_X, spec z hz, this, add_sub_cancel]
  obtain ⟨P, ex, spec⟩ := aux s.card

  rw [ex]
  apply h.vanishes
  intro z hz
  rw [spec z hz, signed, powersetCard_eq_empty, Multiset.map_zero, Multiset.sum_zero]
  have := congrArg Multiset.card (cons_erase hz)
  rw [card_map, ← this, card_cons]
  exact Nat.lt_succ_self _

public theorem Band.Top.level_top (t : A →ₗ[ℂ] ℂ) {b : Band ℂ} {k} {u : ℕ → A}
    (hx : b.Top k u x) (n : ℕ) :
    b.Top (k * n) (fun i => level t (u i) n) (level t x n) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero]
    exact .const 1
  | succ m ih =>
    let L := LinearMap.id - (((m : ℂ) + 1)⁻¹ • t).smulRight (1 : A)
    rw [Nat.mul_succ, add_comm]
    exact (hx.mul ih).map L

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

end

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

universe u

/-- Positive sum of distinct simple characters (operator spectra readable). -/
structure Burst (G : Type) [Group G] where
  I : Type u
  [finite : Fintype I]
  R : I → FRep ℂ G
  simple (i) : (R i).Simple
  distinct : Pairwise fun i j => ¬ (R i).Iso (R j)
  readable (g) : Readable (allRep R g)
  w : I → ℝ
  pos (i) : 0 < w i

namespace Burst

attribute [instance] finite

variable {G : Type} [Group G] (B : Burst G)

abbrev rep := allRep B.R

abbrev tr := tw B.R B.w

lemma trace : IsTrace B.tr := tw_isTrace _ _ B.pos

abbrev char (g) := B.tr (B.rep g)

lemma char_eq (g) : B.char g = ∑ i, B.w i * (B.R i).char g := rfl

def At (g : G) (s : Multiset ℂ) : Prop :=
  ∀ k : ℕ, B.char (g ^ k) = (s.map (· ^ k)).sum

def Equation (n : ℕ) (g : G) : Prop :=
  level B.tr (B.rep g) n = 0

variable {B} {n : ℕ} {g : G} {s : Multiset ℂ}

lemma At.spec (h : B.At g s) : TraceSpect B.tr (B.rep g) s :=
  .of_power B.trace (B.readable g) (fun k => by rw [← map_pow]; exact h k)

theorem coefficient_one (eqn : ∀ g, B.Equation n g)
    {b : Band ℂ} (he : b.Exposed (3 * n)) (hb : b.letters.count b.peak = 1)
    (h : B.At g b.letters) :
    ∃ i, B.w i = 1 := by
  let p := TraceSpect.proj (B.rep g) b.letters b.peak
  have pp : p * p = p := h.spec.idem _
  have tp : B.tr p = 1 := by unfold p; rw [h.spec.proj_trace, hb, Nat.cast_one]
  refine corner_one B.R B.w B.simple B.distinct B.pos pp tp ?_
  intro a d
  apply B.trace.peel pp tp (k := 0) (n := n)
  · simp only [← mul_assoc, pp]
  · rw [mul_assoc, pp]
  have top : b.Top 3 (fun m => B.rep (g ^ m * a * g ^ m * d * g ^ m))
      (p * B.rep a * p * B.rep d * p) := by
    have high := TraceSpect.high b h.spec
    simp only [map_mul, map_pow]
    exact (((high.mul_const _).mul high).mul_const _).mul high
  have eq := ((top.level_top B.tr n).congr (g := fun _ => 0) (fun _ => eqn _)).unique .zero he
  exact (congrArg (_ * ·) eq).trans (mul_zero _)

end Burst
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
