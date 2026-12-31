module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SitesReg
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.AffOpen

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

open PrimeSpectrum TopologicalSpace

variable {R : Type} [CommRing R] {U V : SpecOpen R}

/-- Basic opens contained in `U`, indexed by defining equations. -/
abbrev Basics (U : SpecOpen R) := {a : R // basicOpen a ≤ U}

theorem basics_cover (U : SpecOpen R) :
    U ≤ ⨆ a : Basics U, basicOpen a.val := by
  intro x hx
  obtain ⟨_, ⟨a, rfl⟩, ha, h⟩ := Opens.isBasis_iff_nbhd.mp isBasis_basic_opens hx
  exact Opens.mem_iSup.mpr ⟨⟨a, h⟩, ha⟩

theorem affD_cover (I : Ideal R) :
    affD I ≤ ⨆ a : I, basicOpen a.val := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := Set.not_subset.mp ((mem_affD _ _).mp hx)
  exact Opens.mem_iSup.mpr ⟨⟨a, ha⟩, hx⟩

namespace Reg

theorem basic_ext {x y : Reg U}
    (h : ∀ (a : R) (ha : basicOpen a ≤ U), res ha x = res ha y) : x = y :=
  cover_ext _ (fun a : Basics U => a.2) (basics_cover U) (fun _ => h _ _)

theorem isUnit_algebraMap_iff {a : R} :
    IsUnit (algebraMap R (Reg U) a) ↔ U ≤ basicOpen a := by
  constructor
  · intro h
    apply (basics_cover U).trans
    refine iSup_le (fun b => basicOpen_le_basicOpen_iff_algebraMap_isUnit
      (S := Reg (basicOpen b.val)) |>.mpr ?_)
    simpa using h.map (res b.2)
  · intro h
    simpa using (IsLocalization.Away.algebraMap_isUnit
      (S := Reg (basicOpen a)) a).map (res h)

theorem regular_algebraMap {d : R} (hd : IsRegular d) :
    IsRegular (algebraMap R (Reg U) d) := by
  rw [← isLeftRegular_iff_isRegular]
  intro x y h
  apply basic_ext
  intro a ha
  have hd' : IsLeftRegular (algebraMap R (Reg (basicOpen a)) d) :=
    IsSMulRegular.of_isLocalization _ (Submonoid.powers a) hd.left
  apply hd'
  simpa using congrArg (res ha) h

theorem res_injective_mul {d a : R} (hd : IsRegular d)
    (h : basicOpen (d * a) ≤ basicOpen a) :
    Function.Injective (res h) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  obtain ⟨n, b, e⟩ := IsLocalization.Away.surj a x
  have hb : algebraMap R (Reg (basicOpen (d * a))) b =
      algebraMap R (Reg (basicOpen (d * a))) 0 := by
    simpa [hx] using congrArg (res h) e.symm
  obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (d * a) hb
  rw [mul_pow, mul_assoc, mul_assoc] at hm
  have hm' := congrArg (algebraMap R (Reg (basicOpen a))) ((hd.pow m).left hm)
  have ha : IsUnit (algebraMap R (Reg (basicOpen a)) a) := isUnit_algebraMap_iff.mpr le_rfl
  rw [map_mul, map_mul, map_pow] at hm'
  have hm'' := (ha.pow m).mul_right_inj.mp hm'
  apply (ha.pow n).mul_left_inj.mp
  rw [e, hm'', map_zero, zero_mul]

theorem res_injective_dense {d : R} (hd : IsRegular d)
    (h : V ≤ U) (h' : basicOpen d ⊓ U ≤ V) :
    Function.Injective (res h) := by
  intro x y e
  apply basic_ext
  intro a ha
  have h₁ : basicOpen (d * a) ≤ basicOpen a := by rw [basicOpen_mul]; exact inf_le_right
  have h₂ : basicOpen (d * a) ≤ V := by
    rw [basicOpen_mul]; exact (inf_le_inf_left _ ha).trans h'
  apply res_injective_mul hd h₁
  simpa only [res_res] using congrArg (res h₂) e

theorem res_injective_basic {d : R} (hd : IsRegular d) (h : basicOpen d ≤ U) :
    Function.Injective (res h) :=
  res_injective_dense hd h inf_le_left

theorem algebraMap_injective {d : R} (hd : IsRegular d) (h : basicOpen d ≤ U) :
    Function.Injective (algebraMap R (Reg U)) := by
  intro a b e
  have e' : algebraMap R (Reg (basicOpen d)) a = algebraMap R (Reg (basicOpen d)) b := by
    simpa using congrArg (res h) e
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq d e'
  exact (hd.pow n).left hn

theorem dvd_of_cover {ι : Type*} (V : ι → SpecOpen R) (h : ∀ i, V i ≤ U)
    (hc : U ≤ ⨆ i, V i) {d : R} (hd : IsRegular d) {x : Reg U}
    (hx : ∀ i, algebraMap R (Reg (V i)) d ∣ res (h i) x) :
    algebraMap R (Reg U) d ∣ x := by
  choose y hy using hx
  have pull (i : ι) {W : SpecOpen R} (hw : W ≤ V i) :
      algebraMap R (Reg W) d * res hw (y i) = res (hw.trans (h i)) x := by
    rw [← res_res (h i) hw x, hy, map_mul, AlgHom.commutes]
  have matchOn (i j : ι) :
      res (show V i ⊓ V j ≤ _ from inf_le_left) (y i) = res inf_le_right (y j) :=
    (regular_algebraMap hd).left ((pull _ _).trans (pull _ _).symm)
  obtain ⟨z, hz, _⟩ := glue V h hc y matchOn
  exact ⟨z, cover_ext V h hc (fun i => by rw [hy, map_mul, AlgHom.commutes, hz])⟩

/-- A regular section prescribed by a fraction, by dividing locally. -/
theorem dvd_of_mul {d x : R} (hd : IsRegular d) (J : Ideal R)
    (hx : ∀ a ∈ J, d ∣ x * a) (h : U ≤ affD J) :
    algebraMap R (Reg U) d ∣ algebraMap R (Reg U) x := by
  have hav : algebraMap R (Reg (affD J)) d ∣ algebraMap R (Reg (affD J)) x := by
    apply dvd_of_cover _ (fun a : J => basicOpen_le_affD a.2) (affD_cover J) hd
    intro a
    rw [AlgHom.commutes]
    have hu : IsUnit (algebraMap R (Reg (basicOpen a.val)) a.val) :=
      isUnit_algebraMap_iff.mpr le_rfl
    rw [← hu.dvd_mul_right, ← map_mul]
    exact map_dvd _ (hx a.val a.2)
  simpa using map_dvd (res h) hav

end Reg
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
