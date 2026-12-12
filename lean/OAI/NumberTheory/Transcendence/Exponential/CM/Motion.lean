module

public import OAI.NumberTheory.Transcendence.Exponential.CM.InertiaAction
import OAI.NumberTheory.Transcendence.Groups.Affine.Units
import OAI.NumberTheory.Transcendence.Shared.PadicSpread
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-!
# Motion on the giant system via cocharacter words

The qbar-points which occur eventually in the image (for split primes)
are dense, since they include all shifted cocharacter values at positive
integers. Thus for a polynomial nonzero somewhere on the torus,
an algebraic witness persists at large split primes.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential
open Filter Groups AGp CMTorus Matrix Arith.Local

/-- A fixed algebraic nonzero value admits only unit preimages in ℤp
for sufficiently large p. -/
public theorem eventually_unit_of_algebraic (x : qbar) (ne : x ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ y, stdEmbInt p y = x → IsUnit y := by
  filter_upwards [primes_eventually_norm_eq_one (Algebra.IsAlgebraic.isAlgebraic x) ne]
    with p h y he
  obtain ⟨ι,j,hj,hx⟩ := exists_place_compatible p 1
  have hι : algebraMap ℚ_[p.val] (Qpbar p) y = ι x :=
    j.injective ((hj y).trans (he.trans (hx x).symm))
  have e := h _ ι
  rw [← hι, norm_algebraMap, norm_one, mul_one] at e
  exact PadicInt.isUnit_iff.mpr e

namespace CMTower
variable {G : GiantField} {K : IntermediateField ℚ ℂ} [NumberField K]
  {n : Type} [Fintype n] [DecidableEq n]
  (t : CMTower G K n)

private def occurs : Set (GL n ℂ) :=
  {w | IsRationalPoint qbar w ∧
    ∀ᶠ p : Nat.Primes in cofinite, (K →+* ℚ_[p.val]) → w ∈ (t.V.galC p).range}

variable [Normal ℚ K] [ExpTheory] [WeilTheory] [Spread.BasicFacts.{0}]

private lemma dense : (torus t.b : Set (GL n ℂ)) ⊆ zClosure t.occurs := by
  refine G.torus_induction _ _
    (subset_zClosure ⟨isRationalPoint_one, Eventually.of_forall fun _ _ => one_mem _⟩) ?_
  intro w hw τ u
  let f (a : ℕ+) := Units.mk0 (a.val : ℂ) (Nat.cast_ne_zero.mpr a.ne_zero)
  have hu : u ∈ zClosure (Set.range f) := by
    have hi : Function.Injective f := fun a b e =>
      Subtype.ext (Nat.cast_injective (R := ℂ) (congrArg Units.val e))
    rw [zClosure_eq_univ_of_infinite_units (Set.infinite_range_of_injective hi)]
    trivial
  have hm : (w, u) ∈ zClosure (t.occurs ×ˢ Set.range f) := by rw [zClosure_prod]; exact ⟨hw,hu⟩
  refine (regular_fst.mul ((regular_cochar t.b _).comp regular_snd)).mapsTo_zClosure ?_ hm
  rintro ⟨x,v⟩ ⟨⟨hx,hx'⟩,a,ha⟩
  change f a = v at ha
  subst v
  have hr : IsRationalPoint qbar (f a) := fun σ _ => Units.ext (map_natCast σ a.val)
  exact ⟨hx.mul (hr.map (equivariantOver_cochar _ _)),
    (hx'.and (t.realizes τ a.val (f a) (Int.cast_natCast ..).symm)).mono
      fun _ h ι => mul_mem (h.1 ι) (h.2 ι)⟩

end CMTower

open MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n]

private def ev (f : MvPolynomial (n × n) ℤ) {R : Type} [CommRing R] (g : GL n R) : R :=
  aeval (fun ij => g.val ij.1 ij.2) f

private lemma map_ev (f : MvPolynomial (n × n) ℤ)
    {R : Type} [CommRing R] (φ : R →+* ℂ) (g : GL n R) :
    φ (ev f g) = ev f (GeneralLinearGroup.map φ g) :=
  comp_aeval_apply _ φ.toIntAlgHom _

public theorem GiantMotion.assemblyStep [ExpTheory] [WeilTheory] [Spread.BasicFacts.{0}] :
    GiantMotion := by
  rintro G K _ _ n' _ _ t f ⟨g,hg,hfg⟩
  have reg : Regular (ev f (R := ℂ)) := by
    unfold ev; fun_prop
  obtain ⟨w,⟨hw,h⟩,ne⟩ : ∃ w ∈ t.occurs, ev f w ≠ 0 := by
    by_contra! h
    exact hfg (mem_zClosure_iff_regular.mp (t.dense hg) _ reg h)
  obtain ⟨x,rfl⟩ := isRationalPoint_gl_iff_range.mp hw
  rw [← map_ev, map_ne_zero_iff _ (algebraMap qbar ℂ).injective] at ne
  refine ⟨K, inferInstance, (Subtype.val_injective.tendsto_cofinite.eventually
    (h.and (eventually_unit_of_algebraic _ ne))).mono fun p hp ι => ?_⟩
  obtain ⟨σ,hσ⟩ := hp.1 ι
  refine ⟨σ, GeneralLinearGroup.map (ZHat.proj p.val) (t.V.gal σ), rfl,
    hp.2 (ev f _) ?_⟩
  rw [map_ev]
  exact (congrArg (ev f) hσ).trans (map_ev _ _ _).symm

end OAI.NumberTheory.Transcendence.Exponential
