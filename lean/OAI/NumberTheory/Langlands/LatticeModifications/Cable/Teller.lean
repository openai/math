module

public import OAI.NumberTheory.Langlands.LatticeModifications.WallCable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Keeping track of determinant price

A pass incurs a fee. Here we do the basic bookkeeping in terms of its
properties only (fees need only make sense for uniformly bounded passes).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cable

open CategoryTheory AG

variable {k : Type} [CommRing k] {p : ℕ} [Fact p.Prime] [ZeroCast k p]
  {X : Space k} {G : GD X} {n : ℕ} {E : Type}
  {a b c : Socket p G n E} {i j : ℕ} {σ : Equiv.Perm E} {D : ℕ}
  {A : Type*} [AddCommGroup A] [Module ℚ A]

/-- Fee with the formal properties of relative Picard. -/
structure Teller (p : ℕ) [Fact p.Prime] [ZeroCast k p] (G : GD X) (n : ℕ) (E : Type)
    (A : Type*) [AddCommGroup A] [Module ℚ A] where
  val {a b : Socket p G n E} : Pass a b → A
  zero {a b : _} {u : Pass a b} : u.Narrow 0 → val u = 0
  comp {a b c : _} {i j : _} {u : Pass a b} {v : Pass b c} :
    u.Narrow i → v.Narrow j → val (u.comp v) = val u + val v
  back {a b : _} {i : _} {u : Pass a b} :
    u.Narrow i → ∀ σ D, val (u.back σ D) = ((p:ℚ)^D)⁻¹ • val u

namespace Teller
variable (t : Teller p G n E A) {u : Pass a b}

lemma cast {a' b'} (e : a = a') (f : b = b') :
    t.val (u.cast e f) = t.val u := by
  subst a' b'
  rfl

lemma refl : t.val (Pass.refl a) = 0 := t.zero Pass.narrow_refl

lemma symm (h : u.Narrow i) : t.val u.symm = -t.val u := by
  rw [eq_neg_iff_add_eq_zero, ← t.comp h.symm h]
  have e : u.symm.comp u = Pass.refl b :=
    Pass.ext (fun x => inv_mul_cancel (u.T x))
  rw [e, refl]

def bill (z : Cable p G n E σ D) : A :=
  ((p:ℚ)^D / ((p:ℚ)^D - 1)) • t.val z.pass

lemma bill_one : t.bill (σ := σ) (D := D) 1 = 0 := by
  rw [bill, t.zero narrow_one, smul_zero]

lemma pass_eq (z : Cable p G n E σ D) (hD : D ≠ 0) :
    t.val z.pass = (1-((p:ℚ)^D)⁻¹) • t.bill z := by
  have h : (1:ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h0 : 0 < (p:ℚ) := zero_lt_one.trans h
  have : (p:ℚ)^D - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ h hD).ne'
  rw [bill, ← mul_smul, show (1-((p:ℚ)^D)⁻¹) * ((p:ℚ)^D / ((p:ℚ)^D - 1)) = 1 by field_simp, one_smul]

lemma bill_eq_iff {z : Cable p G n E σ D} (hD : D ≠ 0) (a) :
    t.bill z = a ↔ t.val z.pass = (1-((p:ℚ)^D)⁻¹) • a := by
  have h : (1:ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have ne : 1 - ((p:ℚ)^D)⁻¹ ≠ 0 :=
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ h hD))).ne'
  rw [pass_eq t z hD, (smul_right_injective A ne).eq_iff]

lemma bill_place {z : Cable p G n E σ D} {u : Pass z.socket b}
    (hz : z.Narrow i) (hu : u.Narrow j) (hD : D ≠ 0) :
    t.bill (z.place u) = t.bill z - t.val u := by
  rw [bill_eq_iff t hD]
  dsimp only [place]
  rw [t.comp (hu.symm.comp hz) (hu.back ..), t.comp hu.symm hz,
    t.back hu, t.symm hu, t.pass_eq z hD, smul_sub, sub_smul _ _ (t.val u), one_smul]
  abel

lemma rollPass {z : Cable p G n E σ 1} (hz : z.Narrow i) (m : ℕ) :
    t.val (z.roll m).pass = (1-((p:ℚ)^m)⁻¹) • t.bill z := by
  induction m with
  | zero =>
    dsimp only [roll, Cable.rollPass]
    rw [cast, refl]
    simp
  | succ m ih =>
    change t.val (((z.roll m).pass.back σ 1 |> z.pass.comp).cast rfl (Socket.back_roll_succ ..)) = _
    rw [cast, t.comp hz ((z.narrow_roll hz m).back ..)]
    change t.val z.pass + t.val ((z.roll m).pass.back σ 1) = _
    rw [t.back (z.narrow_roll hz m),
      t.pass_eq z one_ne_zero, ih, ← mul_smul, ← add_smul]
    rw [pow_one, pow_succ, mul_inv_rev]
    congr 1
    ring

lemma bill_roll {z : Cable p G n E σ 1} (hz : z.Narrow i) {m} (hm : m ≠ 0) :
    t.bill (z.roll m) = t.bill z :=
  (t.bill_eq_iff hm _).mpr (t.rollPass hz m)

/-- Precompose the fee with duality. -/
def mate : Teller p G n E A where
  val v := t.val v.dual
  zero h := t.zero h.dual
  comp {a b c i j u v} hu hv := by
    have e : (u.comp v).dual = u.dual.comp v.dual :=
      Pass.ext fun _ => map_mul _ _ _
    rw [e, t.comp hu.dual hv.dual]
  back h σ D := t.back h.dual σ D

lemma bill_dual (z : Cable p G n E σ D) :
    t.bill z.dual = t.mate.bill z := rfl

end Teller
end OAI.NumberTheory.Langlands.LatticeModifications.Cable
