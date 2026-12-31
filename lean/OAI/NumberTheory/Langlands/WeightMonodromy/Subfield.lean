module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Ink
public import OAI.NumberTheory.Langlands.GField.Restrict

/-!
# Passing an interpolated mark through a field inclusion

Public API for (M:split) in Paper 7. Tiled arrows induced by additive maps of integer
rings; local compatibility for a pair of canvases. See also the separate coarse-proxy
interface.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open NumberField
open scoped Ac

namespace Thick

variable (p : Nat.Primes) (D : ℝ) {K L : GField}

def inclMul (h : K ≤ L) (ξ : 𝓞 L) : 𝓞 K →+ 𝓞 L :=
  (AddMonoidHom.mulLeft ξ).comp
    (RingOfIntegers.mapRingHom (GField.incl h)).toAddMonoidHom

lemma inclMul_apply (h : K ≤ L) (ξ : 𝓞 L) (x : 𝓞 K) :
    inclMul h ξ x = ξ * RingOfIntegers.mapRingHom (GField.incl h) x := rfl

lemma tile_red_eq_zero (j : ℕ) (x : 𝓞 K) :
    (tile K p D).red j x = 0 ↔ ((tileModulus p D j : ℕ) : 𝓞 K) ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

variable (f : 𝓞 K →+ 𝓞 L)

lemma tile_red_ker_le (j : ℕ) :
    ((tile K p D).red j).toAddMonoidHom.ker ≤
      (((tile L p D).red j).toAddMonoidHom.comp f).ker := by
  intro x hx
  obtain ⟨y, rfl⟩ := (tile_red_eq_zero p D j x).mp hx
  apply (tile_red_eq_zero p D j (f _)).mpr
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  exact dvd_mul_right _ _

def tileAdd (j : ℕ) : (tile K p D).cell j →+ (tile L p D).cell j :=
  ((tile K p D).red j).toAddMonoidHom.liftOfRightInverse
    (literal K p D j) (red_literal K p D j) ⟨_, tile_red_ker_le p D f j⟩

lemma tileAdd_red (j : ℕ) (x : 𝓞 K) :
    tileAdd p D f j ((tile K p D).red j x) = (tile L p D).red j (f x) :=
  ((tile K p D).red j).toAddMonoidHom.liftOfRightInverseAux_comp_apply
    (literal K p D j) (red_literal K p D j) _ (tile_red_ker_le p D f j) x

def tileRead : ALab.Approx plan.N (tile K p D).label (tile L p D).label :=
  ALab.Approx.exact _ <| (tile K p D).rep.hom (tile L p D).rep (tileAdd p D f)

lemma tileRead_reps :
    (tile K p D).rep.Reps (tile L p D).rep (tileRead p D f) (fun j => tileAdd p D f j) :=
  (tile K p D).rep.reps_hom (tile L p D).rep (tileAdd p D f)

def onTile : Mor (tile L p D).row (tile K p D).row :=
  plan.dual _ _ (tileRead p D f)

end Thick

namespace Fold
open Thick
variable {V : Type} {n : V → ℝ} {R : AR n} {d : Desk R}
variable {K L : GField} {p : Nat.Primes} {v : V}

/-- Compatibility of rectangles through a subfield. No λ-cost assumptions here:
it's just inclusion of readings. -/
def Canvas.Under (C : Canvas d K p v) (C' : Canvas d L p v) (h : K ≤ L) : Prop :=
  ∀ D (x : StepProfile K.G) ξ a b,
    (((R.win v).map (d.row.map (onTile p D (inclMul h ξ)))).seg a b).push
      (C'.rect D (x.comap (GField.res h)) a b) ≤ C.rect D x a b

/-- Witnessing the relation between two generic inks via compatible rectangles at a
single place. -/
def Ink.Under (i : Ink d K p) (i' : Ink d L p) (h : K ≤ L) : Prop :=
  ∃ v : V, ∃ (C : Canvas d K p v) (C' : Canvas d L p v),
    i.Paints C ∧ i'.Paints C' ∧ C.Under C' h

end Fold

end OAI.NumberTheory.Langlands.WeightMonodromy
