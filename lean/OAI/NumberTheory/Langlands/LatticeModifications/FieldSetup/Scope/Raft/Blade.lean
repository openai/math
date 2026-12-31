module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft.Rowlock
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Ink
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Through all digits with a high-row warning
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft

open ArithmeticGeometry.Langlands

open Tori Escape Bands Tags.String
open Rig (K₀ WI WR iDep dep)
open Gauge (Congr)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

open Classical
open _root_.OAI.NumberTheory.Langlands.Witt
open Rig (bump hue pitch)

variable (k : l.Tack)

private abbrev Fq := GaloisField p.val (l.lap k.e)
private lemma card : Nat.card (Fq k) = k.fieldSize :=
  GaloisField.card _ _ (l.lap_pos _).ne'

private noncomputable def emb : Fq k →+* KR p :=
  letI := (ZMod.castHom (n := p.val) (dvd_refl p.val) (KR p)).toAlgebra
  (IsAlgClosed.lift (R := ZMod p.val)).toRingHom

private def ink (t : Fq k) : WK p := WittVector.teichmuller p (emb k t)

private lemma ink_unit {t u : Fq k} (ne : t ≠ u) : IsUnit (ink k t - ink k u) := by
  rw [WittVector.isUnit_iff_coeff_zero, ← WittVector.constantCoeff_apply, map_sub,
    WittVector.constantCoeff_apply, WittVector.constantCoeff_apply, ink, ink,
    WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
  exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ((emb k).injective.ne ne))

private lemma ink_frob (t : Fq k) : (frob ^ l.lap k.e) (ink k t) = ink k t := by
  let := Fintype.ofFinite (Fq k)
  rw [ink, ← zpow_natCast, frob_zpow_teichmuller, zpow_natCast, pfrobEquiv_pow_apply,
    ← map_pow, ← (show Nat.card (Fq k) = p.val ^ l.lap k.e from card k),
    Nat.card_eq_fintype_card, FiniteField.pow_card]

private lemma ink_sep {t u : Fq k} (ne : t ≠ u) :
    dist (hue (noteK p (ink k t))) (hue (noteK p (ink k u))) = 1 := by
  change dist (CpUnram.resLift p ((ink k t).coeff 0)) (CpUnram.resLift p ((ink k u).coeff 0)) = _
  simp only [ink, WittVector.teichmuller_coeff_zero]
  exact Rig.ball_sep _ ((emb k).injective.ne ne)

open Matrix

namespace Stroke

variable {k}

def code (x : Stroke k) : k.Keys → WI p :=
  fun i => x.dial i ()

private def hit (x : Stroke k) (i : k.Keys) (s : WK p)
    (f : (frob ^ l.lap k.e) s = s) : Stroke k where
  head := x.head + Strip.single i (fun _ => s)
  fixed j := by
    simp only [Pi.add_apply, map_add, x.fixed, Strip.single]
    split
    · rw [f]
    · simp

variable {K : Type} [Field K] (g : WK p →+* K) (ℓ : Fin S.n → K)

/-- At the focus factor. -/
def test (x : Stroke k) : K :=
  (((Gauge.map g x.head.u) ()).val *ᵥ ℓ) k.high

private lemma hit_test (x : Stroke k) (i : k.Keys) (s : WK p)
    (f : (frob ^ l.lap k.e) s = s) :
    test g ℓ (hit x i s f) = test g ℓ x + g s * (if i.i = k.high then ℓ i.j else 0) := by
  have entry (j) :
      ((hit x i s f).head.u ()).val k.high j =
        (x.head.u ()).val k.high j +
          if i.i = k.high ∧ j = i.j then s else 0 := by
    rw [← Gauge.matrix_apply, ← Gauge.matrix_apply, Strip.matrix_u, Strip.matrix_u]
    simp only [hit, map_add]
    simp [Strip.m_single, add_assoc, eq_comm]
  change ∑ j, g (((hit x i s f).head.u ()).val k.high j) * ℓ j =
    ∑ j, g ((x.head.u ()).val k.high j) * ℓ j + _
  simp only [entry, map_add, add_mul, Finset.sum_add_distrib]
  by_cases h : i.i = k.high <;> simp [h, apply_ite g]

variable (k)

private lemma test_possible (nz : ℓ ≠ 0) : ∃ x : Stroke k, test g ℓ x ≠ 0 := by
  by_contra! all
  let x : Stroke k := ⟨0, fun _ => map_zero _⟩
  apply nz; funext j
  by_cases h : j = k.high
  · subst j; simpa [test, x] using all x
  let i : k.Keys := ⟨(k.high, j), k.high_strict h⟩
  have := hit_test g ℓ x i 1 (map_one _)
  rw [all, all, map_one, ite_eq_left rfl, one_mul, zero_add] at this
  exact this.symm

lemma ledger (nz : ℓ ≠ 0) (many : 4 ≤ k.fieldSize) :
    Rig.Ledger (k.fieldSize / 2) S.digits
      (fun _ => code '' {x : Stroke k | test g ℓ x ≠ 0}) := by
  have := k.size_pos
  refine ⟨by positivity, (show Set.Nonempty {x : Stroke k | test g ℓ x ≠ 0} from
    test_possible k g ℓ nz).image _, ?_⟩
  rintro _ _ ⟨x, hx, rfl⟩ i r _
  change test g ℓ x ≠ 0 at hx
  let y (t : Fq k) := hit x i (p.val^r * ink k t) (by rw [map_mul, map_pow, map_natCast, ink_frob])
  have ex : ∃ u, ∀ t, t ≠ u → test g ℓ (y t) ≠ 0 := by
    by_cases h : ∃ u, test g ℓ (y u) = 0
    swap
    · exact ⟨0, fun t _ e => h ⟨_, e⟩⟩
    obtain ⟨u, hu⟩ := h
    refine ⟨u, fun t ne ht => ?_⟩
    rw [hit_test, map_mul, mul_right_comm] at hu ht
    have ng := ((ink_unit k ne).map g).ne_zero
    rw [map_sub, sub_ne_zero] at ng
    have eq := (mul_eq_mul_left_iff.mp (add_left_cancel (ht.trans hu.symm))).resolve_left ng
    rw [eq, zero_mul, add_zero] at hu
    exact hx hu
  obtain ⟨u, good⟩ := ex
  let := Fintype.ofFinite (Fq k)
  refine Rig.Offers.mk (fun t => noteK p (ink k t)) (Finset.univ.erase u) ?_ ?_
    (fun _ _ _ _ => ink_sep k)
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card, card, Nat.cast_sub (by omega)]
    have h : (4:ℝ) ≤ k.fieldSize := by exact_mod_cast many
    linarith
  · intro t ht
    refine ⟨y t, good t (Finset.mem_erase.mp ht).1, ?_⟩
    funext j
    simp only [bump, code, dial, Strip.along, y, hit, Strip.shift, Pi.add_apply]
    by_cases h : i = j
    · simp [Strip.single, h]
    · simp [Strip.single, h, Ne.symm h]

end Stroke

open MGL
open Rig (mark Ledger)

variable (a : l.Raft)

/-- Every tack at cursor admits a ledger of safe transitions. -/
def Shore (A : l.Helm → Set (AutoSpace S.n F)) : Prop :=
  ∀ (w : l.Helm) k, w.Here k → ∀ d ∈ A w, ∃ G : Set (Stroke k),
    Ledger (k.fieldSize / 2) S.digits (fun _ => Stroke.code '' G) ∧
    ∀ x ∈ G, mark d (a.rowlock w x) ∈ A (w.push k)

/-- Compact truncation for a journey of arbitrary duration. -/
def Reefs : Prop :=
  ∀ D : Set (AutoSpace S.n F), IsCompact D → ∀ w₀ : l.Helm,
    ∃ A K, a.Shore A ∧ D ⊆ A w₀ ∧ IsCompact K ∧ ∀ w, A w ⊆ K

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft
