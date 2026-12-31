module

public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.NumberMap

/-! # Shifting adjacent quotients -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
    {k : Type} [CommRing k] [ZeroCast k p] {X : Space k}
    {G : GD X} {s : GhostSystem p G n}
    {A : CommAlgCat.{0} k} [PerfectRing A p]

lemma shrink_cl (L : s.Lat) (d : ℕ) (x : X A) (v) :
    p^d • v ∈ ((L.shrink d).atPt x).sub ↔ v ∈ (L.atPt x).sub := by
  rw [← Nat.cast_smul_eq_nsmul (WittVector p A), Nat.cast_pow, ← Lat.scale_nat]
  refine (Lat.mem_shrink ..).trans ?_
  rw [ Lat.scale_neg,LinearEquiv.symm_apply_apply]

lemma shrink_number (L : s.Lat) (d : ℕ) : Number L (p^d) (L.shrink d) :=
  fun _ _ _ _ hv => (shrink_cl ..).mpr hv

lemma shrink_number_surj (L : s.Lat) (d : ℕ) (x : X A) :
    Function.Surjective ((L.shrink_number d).app x) := by
  rintro ⟨v,hv⟩
  exact ⟨⟨Lat.scale (-(d:ℤ)) v,(Lat.mem_shrink ..).mp hv⟩,Subtype.ext (by
    change p^d • Lat.scale _ v = v
    rw [← Nat.cast_smul_eq_nsmul (WittVector p A), Nat.cast_pow, ← Lat.scale_nat,
      Lat.scale_neg,LinearEquiv.apply_symm_apply])⟩

variable [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr]
    {L M : s.Lat} {r r' : ℕ}

lemma shrink_iso (d : ℕ) (h : Down r L M)
    (h' : Down r' (L.shrink d) (M.shrink d)) :
    IsIso (numberMap h.le h'.le (L.shrink_number d) (M.shrink_number d)).hom := by
  apply QC.isIso_of_perfect p
  intro A _ x
  constructor
  · refine (injective_iff_map_eq_zero
      ((numberMap h.le h'.le _ _).hom.appL x)).mpr ?_
    intro z
    obtain ⟨v,rfl⟩ := L.surj_proj _ _ x z
    rw [QC.Hom.appL_apply, numberMap_proj, h'.proj_eq_zero,h.proj_eq_zero]
    exact (shrink_cl ..).mp
  · intro z
    obtain ⟨v,rfl⟩ := (L.shrink _).surj_proj _ _ x z
    obtain ⟨v,rfl⟩ := shrink_number_surj L d x v
    exact ⟨_,numberMap_proj ..⟩

end OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat
