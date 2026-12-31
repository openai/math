module

public import OAI.NumberTheory.Langlands.RootsBase
public import OAI.NumberTheory.Langlands.FRep.ScalarBasic
import OAI.NumberTheory.Langlands.FieldSubmodule
import OAI.NumberTheory.Langlands.IsBCBasis
import OAI.NumberTheory.Langlands.FRep.RootsMap

/-!
# Linear polynomial tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Exact

open _root_.Polynomial

variable {k l : Type} [Field k] [Field l]
  {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module k V] [Module l W]
  [FiniteDimensional k V] [FiniteDimensional l W]
  (T : Module.End k V) (S : Module.End l W) (f : k →+* l)

def tests (T : Module.End k V) (p : k[X]) : ℕ × ℕ :=
  (Module.finrank k (LinearMap.ker (aeval T p)), Module.finrank k (LinearMap.range (aeval T p)))

structure Compare : Prop where
  tests_eq (p) : tests S (p.map f) = tests T p
  charpoly : S.charpoly = T.charpoly.map f
  minpoly : minpoly l S = (minpoly k T).map f


private theorem test_zero (p : k[X]) :
    minpoly k T ∣ p ↔ (tests T p).2 = 0 := by
  simp only [tests, Submodule.finrank_eq_zero, LinearMap.range_eq_bot, minpoly.dvd_iff]

omit [FiniteDimensional l W] in
private theorem bc_dim {f : k →+* l} {u : V →ₛₗ[f] W} (hu : IsBC u) :
    Module.finrank l W = Module.finrank k V :=
  (Module.finrank_eq_card_basis (hu.basis (Module.finBasis k V))).trans (Fintype.card_fin _)

omit [FiniteDimensional l W] in
private theorem test_map (u : V →ₛₗ[f] W) (hu : IsBC u) (h : ∀ x, S (u x) = u (T x))
    (p : k[X]) : tests S (p.map f) = tests T p := by
  have H : ∀ x, aeval S (p.map f) (u x) = u (aeval T p x) := by
    induction p using Polynomial.induction_on with
    | C => intro x; simp
    | add p q ih ih' => intro x; simp [ih,ih']
    | monomial n a ih =>
      intro x
      rw [pow_succ, ← mul_assoc, Polynomial.map_mul, map_X, _root_.map_mul,
        _root_.map_mul, aeval_X, aeval_X, Module.End.mul_apply, Module.End.mul_apply, h, ih]
  exact Prod.ext (bc_dim (hu.restrict_field (hu.spanMap_ker_field hu H)))
    (bc_dim (hu.restrict_field (hu.spanMap_range H)))


private theorem min_map [IsAlgClosed k] (h : ∀ p, tests S (p.map f) = tests T p) :
    minpoly l S = (minpoly k T).map f := by
  have hm := (minpoly.monic (IsIntegral.of_finite k T)).map f
  have hn := minpoly.monic (IsIntegral.of_finite l S)
  have d (p : k[X]) : minpoly l S ∣ p.map f ↔ minpoly k T ∣ p := by
    rw [test_zero, test_zero, h]
  have d₁ := (d _).mpr (dvd_refl _)
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le hn hm d₁
  have hs := IsAlgClosed.splits (minpoly k T)
  have hs' := (hs.map f).of_dvd hm.ne_zero d₁
  obtain ⟨p,hp⟩ : minpoly l S ∈ lifts f := by
    refine hs'.mem_lift_of_roots_mem_range hn f ?_
    intro x hx
    have := Multiset.mem_of_le (Polynomial.roots.le_of_dvd hm.ne_zero d₁) hx
    rw [hs.roots_map] at this
    obtain ⟨y,_,rfl⟩ := Multiset.mem_map.mp this
    exact ⟨y,rfl⟩
  apply natDegree_le_of_dvd _ hn.ne_zero
  rw [← hp]
  exact Polynomial.map_dvd f ((d p).mp (dvd_of_eq hp.symm))


theorem compare [IsAlgClosed k] {G : Type*} [Group G] {X : FRep k G} {Y : FRep l G}
    (h : (X.map f).Iso Y) (g) : Compare (X.ρ g) (Y.ρ g) f := by
  have t : ∀ p, tests (Y.ρ g) (p.map f) = tests (X.ρ g) p := by
    obtain ⟨e⟩ := h
    apply test_map _ _ _ _ ((IsBC.equiv e.toLinearEquiv).comp (X.isBC_toMap f))
    intro x
    simp only [LinearMap.comp_apply, ← X.ρ_toMap]
    exact (e.isIntertwining _ _ g _).symm
  exact ⟨t, (congrFun h.charpoly.symm g).trans (X.charpoly_map f g), min_map _ _ _ t⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Exact
