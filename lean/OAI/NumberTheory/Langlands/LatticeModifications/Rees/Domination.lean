module

public import OAI.NumberTheory.Langlands.PriceDefs
public import OAI.NumberTheory.Langlands.Price.MassDef
public import OAI.NumberTheory.Langlands.TriCat.TriBiprod
import OAI.NumberTheory.Langlands.MassSplit
import OAI.NumberTheory.Langlands.Price.Mass

/-!
# Domination via upper-band charges

P4 §97, construction for rees:ranks and rees:extension.
We use *one inequality* on `P.D p` (`turnIm p` on the upper part).
A Rees deformation makes every one of these numbers larger (less negative if
negative). The triangle inequality for that quantity makes this easy — pullbacks
are extensions after cancelling a direct summand on one side. Domination compares
sine ranks and recovers the charges far to the left, just as in the manuscript.

The key lemma here is `Dominated.limit`: domination passes to **pointwise**
limits of the sine-ranks, even with no bounds on tails, provided we know the limits
are themselves realized. Instead of keeping explicit alternating sums with boundary
terms, use the following observation.

Let `dᵢ p := D(Bᵢ,p)-D(Aᵢ,p) ≥ 0`. Then `dᵢ p + dᵢ(p+1) = Δrᵢ p`.
Thus, past both **limiting** phase ranges, `dᵢ p → 0`. Descending step by step,
if `dᵢ(p+1)` converges to the expected `d(p+1)`, likewise `dᵢ p → d p`.
Take the limit in the inequality. No convergence of the actual D's needed.

We state this with objects in categories instead of numerical axioms,
as all our prices have cuts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees

open CategoryTheory Filter Topology

variable {C D E : TriCat.{0}}

/-- Domination for every cut. -/
def Dominated (P : Price C) (X : C) (Q : Price D) (Y : D) : Prop :=
  ∀ p, P.D p X ≤ Q.D p Y

namespace Dominated

lemma refl (P : Price C) (X : C) : Dominated P X P X := fun _ => le_rfl

variable {P : Price C} {X : C} {Q : Price D} {Y : D}

lemma iso {X' : C} (e : X ≅ X') : Dominated P X P X' :=
  fun _ => (P.D_iso _ e).le

lemma trans {R : Price E} {Z : E} (h : Dominated P X Q Y) (g : Dominated Q Y R Z) :
    Dominated P X R Z :=
  fun p => (h p).trans (g p)

lemma rank (h : Dominated P X Q Y) (p : ℝ) : P.r p X ≤ Q.r p Y := by
  rw [P.r_eq, Q.r_eq]
  exact add_le_add (h _) (h _)

lemma mass (h : Dominated P X Q Y) : P.mass X ≤ Q.mass Y :=
  P.mass_le_of_r_le h.rank

lemma r_vanish (h : Dominated P X Q Y) {p : ℝ} (hp : Q.r p Y = 0) : P.r p X = 0 :=
  le_antisymm ((h.rank p).trans_eq hp) (P.r_nonneg _ _)

lemma ge (h : Dominated P X Q Y) {a : ℝ} (ha : Q.Ge a Y) : P.Ge a X := by
  rw [Q.ge_iff_r] at ha
  exact P.ge_iff_r.mpr fun q hq => h.r_vanish (ha q hq)

lemma low (h : Dominated P X Q Y) {a : ℝ} (ha : Q.Low a Y) : P.Low a X := by
  rw [Q.low_iff_r] at ha
  exact P.low_iff_r.mpr fun q hq => h.r_vanish (ha q hq)

/-- Charge equality, by varying p below both phase ranges. -/
lemma charge (h : Dominated P X Q Y) : P.Z X = Q.Z Y := by
  obtain ⟨a, _, ha, _⟩ := P.bounded X
  obtain ⟨b, _, hb, _⟩ := Q.bounded Y
  have le (p : ℝ) (hp : p ≤ min a b) : turnIm p (P.Z X) ≤ turnIm p (Q.Z Y) := by
    rw [← P.D_high (P.high_mono ha (hp.trans (min_le_left _ _))),
      ← Q.D_high (Q.high_mono hb (hp.trans (min_le_right _ _)))]
    exact h p
  have eq (p : ℝ) (hp : p + 1 ≤ min a b) : turnIm p (P.Z X) = turnIm p (Q.Z Y) := by
    apply (le p (by linarith)).antisymm
    simpa [turnIm_add_one] using le _ hp
  let p := min a b - 2
  have hre : turnRe p (P.Z X) = turnRe p (Q.Z Y) := by
    simpa only [turnIm_add_half, neg_inj] using eq (p + 1/2) (by dsimp [p]; linarith)
  have him := eq p (by dsimp [p]; linarith)
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff,
    ← sq_turnRe_add_sq_turnIm p, turnRe_sub, turnIm_sub, hre, him]
  simp

lemma zero (h : Dominated P X Q Y) (hy : Limits.IsZero Y) : Limits.IsZero X :=
  P.mass_eq_zero_iff.mp <| le_antisymm (h.mass.trans_eq (Q.mass_of_isZero hy)) (P.mass_nonneg _)

variable {ι : Type*} {l : Filter ι}

/-- Recover D-dominance from sine data, even without tail convergence. -/
lemma of_losses [l.NeBot] {d : ι → ℝ → ℝ}
    (h : ∀ p, ∀ᶠ i in l, 0 ≤ d i p)
    (t : ∀ p, Tendsto (fun i => d i p + d i (p+1)) l (𝓝 (Q.r p Y - P.r p X))) :
    Dominated P X Q Y := by
  intro p
  refine sub_nonneg.mp (ge_of_tendsto ?_ (h p))
  obtain ⟨_, a, _, ha⟩ := P.bounded X
  obtain ⟨_, b, _, hb⟩ := Q.bounded Y
  obtain ⟨n, hn⟩ := exists_nat_gt (max a b - p)
  induction n generalizing p with
  | zero =>
    have lt : max a b < p := sub_neg.mp (by simpa using hn)
    have gx := P.low_mono ha (le_max_left _ _ |>.trans lt.le)
    have gy := Q.low_mono hb (le_max_right _ _ |>.trans lt.le)
    specialize t p
    rw [Q.r_low gy, P.r_low gx, sub_zero] at t
    rw [Q.D_low gy, P.D_low gx, sub_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t (h p)
      ((h (p+1)).mono fun _ => le_add_of_nonneg_right)
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    rw [show Q.D p Y - P.D p X =
      Q.r p Y - P.r p X - (Q.D (p+1) Y - P.D (p+1) X) by
        rw [P.r_eq, Q.r_eq]; ring]
    simpa only [add_sub_cancel_right] using (t p).sub (ih (p+1) (by linarith))

lemma of_rank_eq (e : ∀ p, P.r p X = Q.r p Y) : Dominated P X Q Y :=
  of_losses (l := pure ()) (d := fun _ _ => 0) (fun _ => Eventually.of_forall (fun _ => le_rfl))
    (fun p => by rw [e p, sub_self]; simp)

/-- Pass domination to the limit pointwise in sine rank, even if D escapes. -/
lemma limit [l.NeBot] {A B : ι → TriCat.{0}} {R : ∀ i, Price (A i)} {S : ∀ i, Price (B i)}
    {a : ∀ i, A i} {b : ∀ i, B i}
    (x : ∀ p, Tendsto (fun i => (R i).r p (a i)) l (𝓝 (P.r p X)))
    (y : ∀ p, Tendsto (fun i => (S i).r p (b i)) l (𝓝 (Q.r p Y)))
    (h : ∀ᶠ i in l, Dominated (R i) (a i) (S i) (b i)) : Dominated P X Q Y := by
  apply of_losses (l := l) (d := fun i p => (S i).D p (b i) - (R i).D p (a i))
    (fun p => h.mono fun _ hi => sub_nonneg.mpr (hi p))
  intro p
  refine ((y p).sub (x p)).congr fun i => ?_
  rw [(R i).r_eq, (S i).r_eq]
  ring

end Dominated

open Limits

/-- Deformation of an extension by pulling back over B.
Only the fiber-sequence property of the pullback matters. -/
lemma dominated_of_ext {X Y B : C} (P : Price C)
    (h : C.ext Y (X ⊞ B) B) : Dominated P X P Y := by
  intro p
  have h := P.D_triangle p h
  rwa [P.D_biprod, add_le_add_iff_right] at h

/-- Dual degeneration (pushout along an endomorphism on B). -/
lemma dominated_of_ext' {X Y B : C} (P : Price C)
    (h : C.ext B (B ⊞ X) Y) : Dominated P X P Y := by
  intro p
  have h := P.D_triangle p h
  rwa [P.D_biprod, add_le_add_iff_left] at h

end OAI.NumberTheory.Langlands.LatticeModifications.Rees
