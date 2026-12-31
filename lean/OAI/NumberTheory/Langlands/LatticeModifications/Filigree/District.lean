module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Host
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Site
public import OAI.NumberTheory.Langlands.LatticeModifications.Legend.Patch

/-!
Abstract geometry for the KH horizontal activation.

Ultimately, `District` is a Lounge at a fan; `Gallery` is the KH site
family from a compatible seal.  However, only those fee and mint
properties spelled out here will be used.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Wall MGL FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

open KH Filter Supply

/-- The economic and clearance data for an exact hub. -/
structure District (g : Rise l Unit) where
  Y : Set (Root g)
  toll : ℝ → (peak g).Pair → ℝ
  rate : Set S.clock.Color → ℚ
  rent : (S.clock.Pigment → ℝ) → ℝ → ℝ

/-- A realization on an orchard of the coupons at all depths. -/
structure Gallery (P : Province l) where
  step : ℝ
  fee : ℕ+ → P.O.Fee

variable {g : Rise l Unit} {P : Province l}

namespace District

variable (a : District g)

abbrev Cut {M : Type} (s : Coffer g M) := s.Cut a.toll a.Y

abbrev site (b : Gallery P) (n : ℕ+) : Site P where
  D := n.val * b.step
  e := b.fee n
  R := a.rent

structure Shows (H : Legend.Patch l) (b : Gallery P) : Prop where
  step : 0 < b.step
  honest : P.Honest
  openAt {y} (v : Venue l y) (j) : v.quake j = peak g → H.OpenAt (P.legend y j) v
  reads (n) (x : (peak g).Pair) :
    b.fee n (P.site _ x) = a.toll (a.site b n).D x
  pays {K} : Belt g K → ∀ n, (a.site b n).Pays K ((8*a.rate K : ℚ) : ℝ)

structure Sound (D : Daylight S) (H : Legend.Patch l) : Prop where
  ordinary : g.Ordinary
  pos (K) : 0 < a.rate K
  radius {K} : Belt g K → ∀ x ∈ a.Y, ((8*a.rate K : ℚ) : ℝ) < D.rate l x K
  hasMint : ∃ M : Type, Countable M ∧ ∃ s : Coffer g M, a.Cut s
  hasVenue : ∃ (P : Province l) (b : Gallery P), a.Shows H b

variable {a} {H : Legend.Patch l} {b : Gallery P}

private lemma read_q (h : a.Shows H b) {q : l.Quake} (e : q = peak g)
    (n) (x : q.Pair) :
    b.fee n (P.site _ x) = a.toll (a.site b n).D (castPair e x) := by
  subst q; exact h.reads n x

lemma Shows.reads_slots (h : a.Shows H b) {y} {v : Venue l y} {Z j}
    (e : v.quake j = peak g) (n) (x : v.Pose Z) (hj : j ∈ Z) :
    b.fee n (P.loc j x) = a.toll (a.site b n).D (castPair e (x.pair ⟨j,hj⟩)) := by
  rw [Province.loc, dite_eq_left hj]
  exact read_q h e n _

lemma Shows.reads_mono (h : a.Shows H b) {y} {v : Venue l y} {Z j}
    (e : v.quake j = peak g) {m n} (hmn : m ≤ n) (x : v.Pose Z) (hj : j ∈ Z)
    {M} {s : Coffer g M} (hc : a.Cut s) :
    b.fee m (P.loc j x) ≤ b.fee n (P.loc j x) := by
  rw [h.reads_slots e m x hj, h.reads_slots e n x hj]
  apply hc.mono
  · exact mul_pos (by exact_mod_cast m.pos) h.step
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show m.val ≤ n.val from hmn))
      h.step.le

end District

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
