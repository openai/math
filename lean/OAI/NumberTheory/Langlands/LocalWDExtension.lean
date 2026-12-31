module

import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import OAI.NumberTheory.Langlands.LocalWDAPI

/-!
# Unramified criterion for away-from-p extensions of the unit by V

As used e.g. in Paper 9. Instead of using tame inertia directly,
we use local WD exactness (same method: the possible map from tame inertia
is recorded by N).
-/

public section

namespace OAI.NumberTheory.Langlands

open Function WeilDegree LocalWeil

private theorem WD.N_eq_zero_of_ses_one
    {k W : Type} [Field k] [CharZero k] [Group W] [TopologicalSpace W] [WeilDegree W]
    {A B C : WD k W} (he : SES A B C) (hA : A.N = 0) (hC : C.Iso 1)
    (w : W) (hw : (q W : k) ^ deg w ∉ A.r.roots w) : B.N = 0 := by
  obtain ⟨e⟩ := hC
  obtain ⟨i, j, h⟩ := he
  apply LinearMap.ext
  intro b
  change B.N b = 0
  by_contra hn
  obtain ⟨a, ha⟩ := (h.exact (B.N b)).mp (by
    apply e.injective
    rw [j.map_N, e.map_N, map_zero]; rfl)
  have ha' : a ≠ 0 := fun h0 => hn (by rw [← ha, h0, map_zero])
  have hb : B.N (B.r.ρ w b) = B.N b := by
    obtain ⟨a', ha''⟩ := (h.exact (B.r.ρ w b - b)).mp (by
      rw [map_sub, j.intertwine, sub_eq_zero]
      exact e.injective (e.intertwine w _))
    rw [← sub_eq_zero, ← map_sub, ← ha'', ← i.map_N, hA, LinearMap.zero_apply, map_zero]
  have hv : A.r.ρ w a = (q W : k) ^ deg w • a := by
    apply h.injective
    rw [i.intertwine, map_smul, ha, B.relation, hb]
  have hae : Module.End.HasEigenvector (A.r.ρ w) ((q W : k) ^ deg w) a :=
    ⟨Module.End.mem_eigenspace_iff.mpr hv, ha'⟩
  apply hw
  exact (Polynomial.mem_roots (A.r.ρ w).charpoly_monic.ne_zero).mpr
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly ..).mp (Module.End.hasEigenvalue_of_hasEigenvector hae))

namespace FRep

private theorem trivial_of_ses_finite
    {k G : Type} [Field k] [CharZero k] [Group G]
    {X Y : FRep k G} (he : SES X Y 1) (I : Subgroup G)
    (hf : (Y.ρ '' (I : Set G)).Finite) (g : G) (hg : g ∈ I) (h : X.ρ g = 1) :
    Y.ρ g = 1 := by
  obtain ⟨i, j, he⟩ := he
  apply LinearMap.ext
  intro y
  change Y.ρ g y = y
  rw [← sub_eq_zero]
  by_contra hn
  obtain ⟨x, hx⟩ := (he.exact (Y.ρ g y - y)).mp (by
    rw [map_sub, j.isIntertwining, sub_eq_zero]
    rfl)
  have hn' : x ≠ 0 := fun h0 => hn (by rw [← hx, h0, map_zero])
  have hp (n : ℕ) : Y.ρ (g ^ n) y = y + i ((n : k) • x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih, map_add,
        ← i.isIntertwining, h, Module.End.one_apply, Nat.cast_succ, add_smul,
        map_add, one_smul, hx]
      abel
  have hin : Injective (fun n : ℕ => Y.ρ (g ^ n)) := by
    intro m n hmn
    change Y.ρ (g ^ m) = _ at hmn
    have hh := hp m
    rw [hmn, hp] at hh
    exact_mod_cast (smul_left_injective k hn') (he.injective (add_left_cancel hh.symm))
  exact Set.infinite_range_of_injective hin (hf.subset (by
    rintro _ ⟨n, rfl⟩; exact ⟨_, I.pow_mem hg n, rfl⟩))

variable [PeriodRings] [LocalWDData]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime] [LocalWDAt K p]
  {X Y : FRep (QpBar p) (AbsGal K)}

theorem SES.unramified_of_not_mem_roots (he : SES X Y 1)
    (hX : X.IsContinuous) (hY : Y.IsContinuous)
    (hp : (resChar K).val ≠ p) (hu : X.Unramified)
    (w : LocalWeil K)
    (hw : (q (LocalWeil K) : QpBar p) ^ deg w ∉ X.roots (toGalois K w)) :
    Y.Unramified := by
  have hx : X.LocalGeometric := ⟨hX, fun h => (hp h).elim⟩
  have hy : Y.LocalGeometric := ⟨hY, fun h => (hp h).elim⟩
  have hz : (1 : FRep (QpBar p) (AbsGal K)).LocalGeometric :=
    ⟨fun x f => continuous_const (y := f x), fun h => (hp h).elim⟩
  have hN := WD.N_eq_zero_of_ses_one (hx.localWD_SES hy hz he)
    ((hx.localWD_unramified_iff hp).mpr hu).1 localWD_one w (by rw [hx.localWD_roots hp]; exact hw)
  exact fun g hg => trivial_of_ses_finite he (AbsGal.inertia K)
    ((hy.localWD_N_eq_zero_iff hp).mp hN) g hg (hu g hg)

end FRep
end OAI.NumberTheory.Langlands
