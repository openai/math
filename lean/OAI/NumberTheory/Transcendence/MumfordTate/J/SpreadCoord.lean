module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.Power
import Mathlib.RingTheory.Smooth.AdicCompletion

/-!
# Integral models: coordinates

When equations are correct over R (e.g., `Spread`), the coordinate
ring represents points. Indeed it gives a universal point with
prescribed entries. In particular we can use smoothness for
liftings; the reduction map is surjective.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Groups Function Arith.Local
open MvPolynomial (X aeval)

variable {n : Type} {G : Model n} {b : ℕ} {p : Nat.Primes}
variable {R S : Type} [CommRing R] [CommRing S]

local notation "GLm" => GeneralLinearGroup.map

lemma Inverted.map (h : Inverted b R) (f : R →+* S) : Inverted b S :=
  fun a ha hab => by simpa using (h a ha hab).map f

lemma Inverted.zmod (hp : b < p.val) : Inverted b (ZMod p.val) :=
  fun a ha hab => isUnit_iff_ne_zero.mpr (fun (e : (a : ZMod p.val) = 0) =>
    (hab.trans_lt hp).not_ge (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff ..).mp e)))

lemma Inverted.zp (hp : b < p.val) : Inverted b ℤ_[p] := by
  intro a ha hab
  by_contra he
  have : (a : ℤ_[p]) ∈ RingHom.ker PadicInt.toZMod := by rw [PadicInt.ker_toZMod]; exact he
  exact (Inverted.zmod hp a ha hab).ne_zero (by simpa using RingHom.mem_ker.mp this)

namespace Model

private lemma map_comp_int {σ : Type} (f : R →+* S) :
    (MvPolynomial.map (σ := σ) f).comp (MvPolynomial.map (Int.castRingHom R)) =
      MvPolynomial.map (Int.castRingHom S) := by
  apply RingHom.ext
  intro x
  rw [RingHom.comp_apply, MvPolynomial.map_map, Subsingleton.elim (f.comp _) (Int.castRingHom S)]

lemma map_ideal (f : R →+* S) :
    (G.ideal R).map (MvPolynomial.map f) = G.ideal S := by
  rw [ideal, Ideal.map_span, ← Set.image_comp, ← RingHom.coe_comp, map_comp_int]
  rfl

variable [DecidableEq n] [Fintype n]

def ClosureIdeal (G : Model n) (R : Type) [CommRing R] : Prop :=
  G.ideal R = (GLRelations ℤ (G.pts ℂ)).map (MvPolynomial.map (Int.castRingHom R))

lemma Spread.closureIdeal (h : G.Spread b) (hb : Inverted b R) :
    G.ClosureIdeal R := h.equations hb

lemma ClosureIdeal.map (h : G.ClosureIdeal R) (f : R →+* S) :
    G.ClosureIdeal S := by
  rw [ClosureIdeal, ← map_ideal f, h, Ideal.map_map, map_comp_int]

lemma closureIdeal_le :
    G.ideal R ≤ (GLRelations ℤ (G.pts ℂ)).map (MvPolynomial.map (Int.castRingHom R)) :=
  Ideal.span_le.mpr (Set.image_subset_iff.mpr fun _ hp =>
    Ideal.mem_map_of_mem _ (show _ ∈ GLRelations ℤ (G.pts ℂ) from fun _ hx => hx _ hp))

omit [DecidableEq n] [Fintype n] in
lemma ideal_le_ker [Algebra R S] (x : Bool × n × n → S) :
    G.ideal R ≤ RingHom.ker (aeval x) ↔
      ∀ p ∈ G.eqns, aeval x p = 0 := by
  rw [ideal, Ideal.span_le, Set.image_subset_iff]
  change (∀ ⦃p⦄, p ∈ G.eqns → aeval x (MvPolynomial.map (algebraMap ℤ R) p) = 0) ↔ _
  simp only [MvPolynomial.aeval_map_algebraMap]

lemma ClosureIdeal.iff [Algebra R S] (h : G.ClosureIdeal R) (x : Bool × n × n → S) :
    (∀ p ∈ G.eqns, aeval x p = 0) ↔
      ∀ p ∈ GLRelations ℤ (G.pts ℂ), aeval x p = 0 := by
  rw [← ideal_le_ker (R := R), h, Ideal.map_le_iff_le_comap]
  change (∀ ⦃p⦄, _ → aeval x (MvPolynomial.map (algebraMap ℤ R) p) = 0) ↔ _
  simp only [MvPolynomial.aeval_map_algebraMap]

lemma ClosureIdeal.mem (h : G.ClosureIdeal R) {x} :
    x ∈ G.pts R ↔ IsModelPoint (G.pts ℂ) x :=
  h.iff _

section
omit [DecidableEq n] [Fintype n]

lemma aeval_coord :
    aeval (G.coord R) = Ideal.Quotient.mkₐ R (G.ideal R) := by
  ext
  rw [MvPolynomial.aeval_X]
  rfl

lemma coord_eqns :
    ∀ p ∈ G.eqns, aeval (G.coord R) p = 0 := by
  refine (ideal_le_ker (R := R) (G := G) _).mp ?_
  rw [aeval_coord]
  exact fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h

lemma coord_ext [Algebra R S] {f g : G.Coord R →ₐ[R] S}
    (h : ∀ i, f (G.coord R i) = g (G.coord R i)) : f = g := by
  apply Ideal.Quotient.algHom_ext
  ext
  exact h _

end

variable (R) in
def evalPoint [Algebra R S] {x} (hx : x ∈ G.pts S) : G.Coord R →ₐ[R] S :=
  Ideal.Quotient.liftₐ _ (aeval (glEntries x)) ((ideal_le_ker _).mpr hx)

lemma evalPoint_coord [Algebra R S] {x} (hx : x ∈ G.pts S) (i) :
    evalPoint R hx (G.coord R i) = glEntries x i :=
  MvPolynomial.aeval_X _ _

namespace ClosureIdeal

variable (h : G.ClosureIdeal R)

include h

lemma exists_gl [Algebra R S] {w : Bool × n × n → S}
    (hw : ∀ p ∈ G.eqns, aeval w p = 0) :
    ∃ x : GL n S, glEntries x = w := by
  let y (b : Bool) := of fun i j => w (b,i,j)
  have eq (b) : y b * y (!b) = 1 := by
    ext i j
    have := (h.iff _).mp hw _ (glVars_mul_mem_GLRelations ℤ _ b i j)
    simpa [y, mul_apply, glVars, one_apply, sub_eq_zero] using this
  refine ⟨⟨y false,y true,eq _,eq _⟩,?_⟩
  funext ⟨b,i,j⟩
  cases b <;> rfl

lemma universal_exists : ∃ x : GL n (G.Coord R), glEntries x = G.coord R :=
  h.exists_gl coord_eqns

def universal : GL n (G.Coord R) := h.universal_exists.choose

lemma entries_universal : glEntries h.universal = G.coord R :=
  h.universal_exists.choose_spec

lemma universal_mem : h.universal ∈ G.pts (G.Coord R) := by
  rw [G.mem_pts,h.entries_universal]
  exact coord_eqns

variable [Algebra R S]

lemma eval_universal {x} (hx : x ∈ G.pts S) :
    GLm (evalPoint R hx).toRingHom h.universal = x :=
  inj_glEntries (by rw [glEntries_map,h.entries_universal]; exact funext (evalPoint_coord hx))

lemma hom_ext {f g : G.Coord R →ₐ[R] S}
    (e : GLm f.toRingHom h.universal = GLm g.toRingHom h.universal) :
    f = g := by
  have := congrArg glEntries e
  rw [glEntries_map,glEntries_map,h.entries_universal] at this
  exact coord_ext (congrFun this)

def equiv : G.pts S ≃ (G.Coord R →ₐ[R] S) where
  toFun x := evalPoint R x.prop
  invFun f := ⟨_,G.map_mem f.toRingHom h.universal_mem⟩
  left_inv _ := Subtype.ext (h.eval_universal _)
  right_inv _ := h.hom_ext (h.eval_universal _)

variable {T : Type} [CommRing T] [Algebra R T]

lemma exists_lift_iff (φ : T →ₐ[R] S) {x} (hx : x ∈ G.pts S) :
    (∃ y ∈ G.pts T, GLm φ.toRingHom y = x) ↔
      ∃ g, φ.comp g = evalPoint R hx := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨evalPoint R hy,h.hom_ext ?_⟩
    rw [h.eval_universal]
    exact congrArg (GLm φ.toRingHom) (h.eval_universal hy)
  · rintro ⟨g,hg⟩
    refine ⟨_,G.map_mem g.toRingHom h.universal_mem, ?_⟩
    change GLm (φ.comp g).toRingHom h.universal = _
    rw [hg,h.eval_universal]

variable [Algebra.FormallySmooth R (G.Coord R)]

lemma lift (φ : T →ₐ[R] S) (hs : Surjective φ) (hn : IsNilpotent (RingHom.ker φ))
    {x} (hx : x ∈ G.pts S) :
    ∃ y ∈ G.pts T, GLm φ.toRingHom y = x :=
  (h.exists_lift_iff φ hx).mpr ⟨_, AlgHom.ext
    (Algebra.FormallySmooth.liftOfSurjective_apply _ φ hs hn)⟩

omit [Algebra R S] in
lemma lift_complete (φ : T →+* S) (hs : Surjective φ)
    [IsAdicComplete (RingHom.ker φ) T] {x} (hx : x ∈ G.pts S) :
    ∃ y ∈ G.pts T, GLm φ y = x := by
  let e := RingHom.quotientKerEquivOfSurjective hs
  obtain ⟨y,hy,ey⟩ := (h.exists_lift_iff (Ideal.Quotient.mkₐ _ _)
    (G.map_mem e.symm.toRingHom hx)).mpr
      (Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete _)
  refine ⟨y,hy,?_⟩
  apply inj_glEntries
  have := congrArg glEntries ey
  rw [glEntries_map,glEntries_map] at this
  rw [glEntries_map]
  exact funext fun i => (congrArg e (congrFun this i)).trans (e.apply_symm_apply _)

end ClosureIdeal

theorem Spread.lift (h : G.Spread b) (hp : b < p.val) {x}
    (hx : x ∈ G.pts (ZMod p.val)) :
    ∃ y ∈ G.pts ℤ_[p], GLm PadicInt.toZMod y = x := by
  have := h.smooth (Inverted.zp hp)
  have : IsAdicComplete (RingHom.ker (PadicInt.toZMod (p := p))) ℤ_[p] := by
    rw [PadicInt.ker_toZMod]
    infer_instance
  exact (h.closureIdeal (Inverted.zp hp)).lift_complete _ (ZMod.ringHom_surjective _) hx

end Model
end OAI.NumberTheory.Transcendence.MumfordTate.J
