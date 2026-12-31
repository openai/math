module

public import OAI.NumberTheory.Langlands.LatticeModifications.FiniteGauge
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Hom.Present
public import OAI.NumberTheory.Langlands.LatticeModifications.ScoreInj
public import OAI.NumberTheory.Langlands.LatticeModifications.TagsResidue

/-!
# Rational strings are defined over finitely many scalars
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.OAI.NumberTheory.Langlands.Witt AG Filter

section

variable {n p : ℕ} [Fact p.Prime] {E : Type}
  {K : Type} [CommRing K] [ZeroCast K p] [PerfectRing K p]

local notation "L" => Laurent p K
local notation "W" => WittVector p K

lemma Coset.eq_of_fil {x y : Gauge n E L}
    (h : MatFamily.Fil (Gauge.matrix (x⁻¹ * y) - 1) 1) :
    mk W y = mk W x := by
  obtain ⟨g,hg⟩ := MatFamily.near_one_laurent h
  exact (mk_eq_mk.mpr ⟨g,mul_eq_of_eq_inv_mul (Gauge.matrix_injective hg)⟩).symm

lemma Coset.eq_diag_of_fil (s : Step n E) {x y : Gauge n E L}
    (h : MatFamily.Fil (Gauge.matrix (x⁻¹ * y) - 1) 3) :
    mk W (y * s.diag (Laurent.pu p K)) = mk W (x * s.diag (Laurent.pu p K)) := by
  apply eq_of_fil
  set d := s.diag (Laurent.pu p K)
  obtain ⟨hd,hdi⟩ : d.Bounded 1 := s.bounded_diag_p
  have t := (hdi.mul h).mul hd
  rw [mul_sub,mul_one,sub_mul,Gauge.matrix_inv_mul_matrix,← map_mul,← map_mul] at t
  rw [mul_inv_rev,← mul_assoc,mul_assoc d⁻¹]
  exact t

namespace Tags.String

lemma spread [Finite E] {P : Profile n E} {π : E ≃ E}
    (x : (Tags.rational p P π K).String) :
    ∀ᶠ U : Finset K in atTop,
      ∀ {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
      (f : k →+* K), Function.Injective f → (U : Set K) ⊆ Set.range f →
      ∃ y, map (rationalHom _ _ _ f) y = x := by
  obtain ⟨c,hc⟩ := Coset.mk_surjective (x.lat (Fin.last _))
  choose t ht using x.modifies
  have (i : P.Panel) : Finite (P.Factors i) := by cases i <;> unfold Profile.Factors <;> dsimp <;> infer_instance
  filter_upwards [c.approx_finite 1,eventually_all.mpr fun i => (t i).approx_finite 3] with _ hc' ht'
  intro k _ _ _ f hf hu
  obtain ⟨c',hc'⟩ := hc' f hf hu
  choose t' ht' using fun i => ht' i f hf hu
  obtain ⟨y,hy,-⟩ := (rationalHom p P π f).present (fun e => Coset.rational_map_injective hf e)
    x c' ((Coset.eq_of_fil hc').trans hc) t' (fun i => by
      refine ⟨(Coset.eq_of_fil ((ht' i).weaken (by decide))).trans (ht i).1,?_⟩
      rw [← (ht i).2,rational_z]
      exact Coset.eq_diag_of_fil _ (ht' i))
  exact ⟨_,hy⟩

end Tags.String
end

namespace Wall.Shape.RatStrings

lemma spread {R : Roster} {S : Shape R}
    {K : Type} [CommRing K] [ZeroCast K R.p] [PerfectRing K R.p]
    (x : S.RatStrings K) :
    ∃ U : Set K, U.Finite ∧
      ∀ {k : Type} [CommRing k] [ZeroCast k R.p] [PerfectRing k R.p]
      (f : k →+* K), Function.Injective f → U ⊆ Set.range f →
      ∃ y, map f y = x := by
  obtain ⟨U,h⟩ := (eventually_all.mpr fun i => (x i).spread).exists
  refine ⟨_,U.finite_toSet,?_⟩
  intro k _ _ _ f hf hu
  choose y hy using fun i => h i f hf hu
  exact ⟨y,funext hy⟩

end Wall.Shape.RatStrings
end OAI.NumberTheory.Langlands.LatticeModifications
