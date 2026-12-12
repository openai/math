module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.SpreadSmooth
import OAI.NumberTheory.Transcendence.Groups.Group.Model
import OAI.NumberTheory.Transcendence.Groups.Group.Localization

/-!
# Transfer identities to integral models

Evaluate polynomial identities from ℂ by covering points (and pairs)
on the schematic closure. Extend the covering homomorphism and
its power quasisection, and transfer monic relations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Groups Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {G : Model n} {c : Cover G}
variable {A R : Type} [CommRing A] [CommRing R]

local notation "GLm" => GeneralLinearGroup.map

theorem Model.ClosureIdeal.group (h : G.ClosureIdeal R) (hg : G.IsGroup ℂ) :
    G.IsGroup R := by
  apply G.isGroup_of_eq (hg.definedOver.intModelSubgroup R)
  rw [DefinedOver.intModelSubgroup_coe, hg.coe]
  exact Set.ext fun _ => h.mem

namespace Cover

variable (h : c.IsHom ℂ) (hs : c.H.ClosureIdeal R)

include h hs in
lemma IsHom.extendClosure (ht : G.ClosureIdeal R) :
    c.IsHom R := by
  have aux {x y} (hx : x ∈ c.H.pts R) (hy : y ∈ c.H.pts R) :
      c.MapsTo x (c.q x) ∧ c.q x ∈ G.pts R ∧ c.q (x * y) = c.q x * c.q y := by
    obtain ⟨P, _, _, u, v, f, g, ex, ey, eu, ev, sep⟩ :=
      c.H.definedOver.exists_pair_cover (R := ℤ) (t := c.H.pts ℂ)
        ⟨x,hs.mem.mp hx⟩ ⟨y,hs.mem.mp hy⟩
    have sep' : JointTest (fun z => (g z).toRingHom) := @sep
    have hu : u.val ∈ c.H.pts P := sep'.mem.mpr fun z => by
      rw [show GLm _ _ = z.1.val from congrArg Subtype.val (eu z)]
      exact z.1.prop
    have hv : v.val ∈ c.H.pts P := sep'.mem.mpr fun z => by
      rw [show GLm _ _ = z.2.val from congrArg Subtype.val (ev z)]
      exact z.2.prop
    have hP := sep'.isHom fun _ => h
    rw [← show GLm f.toRingHom u.val = x from congrArg Subtype.val ex,
      ← show GLm f.toRingHom v.val = y from congrArg Subtype.val ey, ← map_mul,
      hP.q_map _ hu, hP.q_map _ hv, hP.q_map _ (hP.source.mul_mem hu hv), hP.q_mul hu hv,
      map_mul]
    exact ⟨(hP.mapsTo hu).map _, G.map_mem _ (hP.q_mem hu), rfl⟩
  exact ⟨hs.group h.source, ht.group h.target, fun _ hx => (aux hx hx).1,
    fun _ hx => (aux hx hx).2.1, fun _ _ hx hy => (aux hx hy).2.2⟩

end Cover

variable [Algebra A ℂ] [Algebra A R]

lemma Model.ClosureIdeal.testLift (M : Submonoid ℤ) [IsLocalization M A]
    (h : G.ClosureIdeal R) {x} (hx : x ∈ G.pts R) :
    ∃ (P : Type) (_ : CommRing P) (_ : Algebra A P) (u : GL n P)
      (f : P →ₐ[A] R) (g : G.pts ℂ → P →ₐ[A] ℂ),
      u ∈ G.pts P ∧ GLm f.toRingHom u = x ∧ JointTest (fun z => (g z).toRingHom) := by
  have hm : x ∈ modelPoints A (G.pts ℂ) R := by
    change GLRelations A (G.pts ℂ) ≤ RingHom.ker (MvPolynomial.aeval (glEntries x))
    rw [← map_GLRelations_localization M, Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap, RingHom.mem_ker, MvPolynomial.aeval_map_algebraMap]
    exact h.mem.mp hx p hp
  obtain ⟨P, _, _, u, f, g, ex, eu, sep⟩ :=
    modelPoints.exists_cover (⟨x,hm⟩ : modelPoints A (G.pts ℂ) R)
  have sep' : JointTest (fun z => (g z).toRingHom) := @sep
  refine ⟨P, _, _, u.val, f, g, sep'.mem.mpr fun z => ?_, congrArg Subtype.val ex, sep'⟩
  rw [show GLm _ _ = z.val from congrArg Subtype.val (eu z)]
  exact z.prop

namespace Cover

lemma PowerCert.spread (M : Submonoid ℤ) [IsLocalization M A]
    {N : ℕ} {a : c.PowerPoly A} (ha : c.PowerCert N a)
    (hc : c.Isogeny ℂ) (hs : c.H.ClosureIdeal R) (ht : G.ClosureIdeal R) :
    c.PowerSpec R N a where
  hom := hc.toIsHom.extendClosure hs ht
  pq y hy j := by
    obtain ⟨P, _, _, v, f, g, hv, rfl, sep⟩ := hs.testLift (A := A) M hy
    have p := PowerSpec.descend g sep fun _ => ha.spec hc
    rw [p.hom.q_map _ hv, aeval_glEntries_map f, p.pq v hv, ← map_pow, glEntries_map]
    rfl
  qp := by
    intro x hx
    obtain ⟨P, _, _, u, f, g, hu, rfl, sep⟩ := ht.testLift (A := A) M hx
    have p := PowerSpec.descend g sep fun _ => ha.spec hc
    obtain ⟨v,hv,e,he⟩ := p.qp hu
    exact ⟨_, c.H.map_mem f.toRingHom hv, by rw [p.hom.q_map _ hv, e, map_pow], fun j => by
      rw [aeval_glEntries_map f, ← he, glEntries_map]; rfl⟩

open MvPolynomial

variable (R) in
def monicExpr (c : Cover G) (j : Bool × Fin c.m × Fin c.m)
    {d : ℕ} (a : Fin d → MvPolynomial (Bool × n × n) A) (y : GL (Fin c.m) R) :=
  glEntries y j ^ d +
    ∑ i, aeval (glEntries (c.q y)) (a i) * glEntries y j ^ (i : ℕ)

variable {j : Bool × Fin c.m × Fin c.m}
    {d : ℕ} {a : Fin d → MvPolynomial (Bool × n × n) A}

omit [Algebra A ℂ] in
lemma monicExpr_map {S : Type} [CommRing S] [Algebra A S] (f : R →ₐ[A] S)
    (h : c.IsHom R) {y} (hy : y ∈ c.H.pts R) :
    monicExpr S c j a (GLm f.toRingHom y) = f (monicExpr R c j a y) := by
  unfold monicExpr
  rw [h.q_map _ hy]
  simp_rw [aeval_glEntries_map f, glEntries_map, map_add, map_sum, map_mul, map_pow]
  rfl

lemma monicExpr_spread (M : Submonoid ℤ) [IsLocalization M A]
    (hc : c.IsHom ℂ) (hs : c.H.ClosureIdeal R)
    (ha : ∀ y ∈ c.H.pts ℂ, monicExpr ℂ c j a y = 0) {y} (hy : y ∈ c.H.pts R) :
    monicExpr R c j a y = 0 := by
  obtain ⟨P, _, _, v, f, g, hv, rfl, sep⟩ := hs.testLift (A := A) M hy
  have h := sep.isHom fun _ => hc
  have hz : monicExpr P c j a v = 0 := sep fun z => by
    change g z _ = g z _
    rw [← monicExpr_map _ h hv, ha _ (c.H.map_mem _ hv), map_zero]
  rw [monicExpr_map _ h hv, hz, map_zero]

end Cover

section coord
namespace Cover

omit [Algebra A ℂ] [Algebra A R]

lemma fp_algHom {S T : Type} [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    [Algebra.FinitePresentation R S] [Algebra.FinitePresentation R T] (φ : S →ₐ[R] T) :
    φ.toRingHom.FinitePresentation ∧ φ.toRingHom.FiniteType := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower R S T := .of_algebraMap_eq fun x => (φ.commutes x).symm
  have := Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R S T
  exact ⟨this,inferInstanceAs (Algebra.FiniteType S T)⟩

omit [DecidableEq n] in
lemma fp_coordMap (φ : G.Coord R →ₐ[R] c.H.Coord R) :
    φ.toRingHom.FinitePresentation ∧ φ.toRingHom.FiniteType := by
  have := G.coord_fp R
  have := c.H.coord_fp R
  exact fp_algHom φ

omit [DecidableEq n] in
lemma finite_coordMap (φ : G.Coord R →ₐ[R] c.H.Coord R)
    (h : ∀ j, φ.toRingHom.IsIntegralElem (c.H.coord R j)) :
    φ.toRingHom.Finite := by
  refine RingHom.IsIntegral.to_finite ?_ (fp_coordMap φ).2
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C r =>
    change φ.toRingHom.IsIntegralElem (algebraMap R _ r)
    rw [← φ.commutes]
    exact φ.toRingHom.isIntegralElem_map
  | add _ _ h₁ h₂ => rw [map_add]; exact h₁.add _ h₂
  | mul_X _ i ih => rw [map_mul]; exact ih.mul _ (h i)

variable (hs : c.H.ClosureIdeal R) (hu : c.IsHom (c.H.Coord R))

def coordMap : G.Coord R →ₐ[R] c.H.Coord R :=
  Model.evalPoint R (hu.q_mem hs.universal_mem)

lemma coordMap_coord (i) :
    coordMap hs hu (G.coord R i) = c.H.coord R (c.locIdx i) := by
  unfold coordMap
  rw [Model.evalPoint_coord, mapsTo_iff_entries.mp (hu.mapsTo hs.universal_mem),
    hs.entries_universal]
  rfl

lemma coordMap_universal (ht : G.ClosureIdeal R) :
    GLm (coordMap hs hu).toRingHom ht.universal = c.q hs.universal :=
  ht.eval_universal _

open Polynomial in
private lemma int_of_sum {S : Type} [CommRing S] (φ : R →+* S) (x : S) {d : ℕ} (a : Fin d → R)
    (h : x ^ d + ∑ i, φ (a i) * x ^ (i : ℕ) = 0) :
    φ.IsIntegralElem x := by
  refine ⟨_, monic_X_pow_add (degree_sum_fin_lt a), ?_⟩
  simp only [eval₂_add, eval₂_finsetSum, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C]
  exact h


end Cover
end coord

namespace Cover

lemma coordMap_isIntegral
    (hs : c.H.ClosureIdeal R) (hu : c.IsHom (c.H.Coord R)) (ht : G.ClosureIdeal R)
    (M : Submonoid ℤ) [IsLocalization M A] (hc : c.IsHom ℂ) (j)
    {d : ℕ} (a : Fin d → MvPolynomial (Bool × n × n) A)
    (ha : ∀ y ∈ c.H.pts ℂ, monicExpr ℂ c j a y = 0) :
    (coordMap hs hu).toRingHom.IsIntegralElem (c.H.coord R j) := by
  have e := monicExpr_spread M hc (hs.map (algebraMap R (c.H.Coord R))) ha hs.universal_mem
  let φ := (coordMap hs hu).restrictScalars A
  refine int_of_sum _ _ (fun i => MvPolynomial.aeval (glEntries ht.universal) (a i)) ?_
  have he (i) : (coordMap hs hu).toRingHom
      (MvPolynomial.aeval (glEntries ht.universal) (a i)) =
      MvPolynomial.aeval (glEntries (c.q hs.universal)) (a i) := by
    rw [← coordMap_universal hs hu ht]
    exact (aeval_glEntries_map φ _ _).symm
  simp only [he]
  rw [← hs.entries_universal]
  exact e

end Cover
end OAI.NumberTheory.Transcendence.MumfordTate.J
