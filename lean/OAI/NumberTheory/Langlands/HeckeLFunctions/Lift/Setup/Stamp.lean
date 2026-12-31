module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Seal
import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# Brackets

Paper 3 §25. Allow local representatives, giving exactly the
same frames locally as single sequences. b=true means reduced.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open CategoryTheory FundamentalCurve Sites Forms Filter Topology

variable {k : Type} [Field k] {D : Display k} {P : Type}
  (U : Setup D P) [AddCommGroup P] [Module ℝ P] [Lattice P] [U.Good]


variable [Points k]

/-- Logarithmic symbol of a bracket (also verifies reducedness if b=true). -/
structure Stamp (b : Bool) (X : D.Test) (p : P) (x : (U.N X)ˣ) (d : VAt U.ds X) : Prop where
  seals : Locally X (fun Y f => U.Seal Y p (U.npu f x) (resm U.ds f d))
  reduced : b = true → U.red.Lifted 0 p d

/-- Brackets for profile p. -/
def Bracket (b : Bool) (X : D.Test) (p : P) (x : (U.N X)ˣ) : Prop :=
  ∃ d, U.Stamp b X p x d

variable {U} {b : Bool} {X Y : D.Test} {p q : P} {x y : (U.N X)ˣ} {d e : VAt U.ds X}

namespace Stamp

lemma basic (h : U.Stamp b X p x d) : U.Stamp false X p x d :=
  ⟨h.seals, by simp⟩

lemma pull (h : U.Stamp b X p x d) (f : Y ⟶ X) :
    U.Stamp b Y p (U.npu f x) (resm U.ds f d) where
  seals := (h.seals.pull f).mono fun _ _ j => by rwa [npu_comp, ← resm_comp_apply]
  reduced t := by simpa only [map_zero] using! (h.reduced t).res f

lemma lifted [HaveOmega k] (h : U.Stamp b X p x d) : U.ext.Lifted 0 p d :=
  h.seals.mono fun _ _ j => by rw [map_zero]; exact j.presented


lemma descend (h : Locally X (fun Y f => U.Stamp b Y p (U.npu f x) (resm U.ds f d))) :
    U.Stamp b X p x d where
  seals := h.bind fun _ _ j => j.seals.mono fun _ _ z => by rwa [← npu_comp, resm_comp_apply]
  reduced t := .locality (h.mono fun _ _ j => by rw [map_zero]; exact j.reduced t)

end Stamp

variable [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]

lemma Seal.stamp (h : U.Seal X p x d) (r : b = true → U.red.Lifted 0 p d) :
    U.Stamp b X p x d :=
  ⟨.all (fun _ => h.pull), r⟩

namespace Stamp

lemma one : U.Stamp b X 0 1 0 := Seal.one.stamp fun _ => .zero ..

lemma inv (h : U.Stamp b X p x d) : U.Stamp b X (-p) x⁻¹ (-d) where
  seals := h.seals.mono fun _ _ j => by rw [map_inv,map_neg]; exact j.inv
  reduced t := by simpa only [neg_zero] using! (h.reduced t).neg

lemma mul (h : U.Stamp b X p x d) (j : U.Stamp b X q y e) :
    U.Stamp b X (p+q) (x*y) (d+e) where
  seals := (h.seals.and j.seals).mono fun _ _ k => by rw [map_mul,map_add]; exact k.1.mul k.2
  reduced t := by simpa only [add_zero] using! (h.reduced t).add (j.reduced t)

variable [IsSite D]

omit [Points k] [IsOrderedAddMonoid P] [IsOrderedModule ℝ P] in
private lemma ds : Presheaf.IsSheaf D.J (U.ds ⋙ forget _) :=
  (Presheaf.isSheaf_iff_isSheaf_comp _ _ _).mp (ds_sheaf U)


lemma unique (h : U.Stamp b X p x d) (j : U.Stamp b X q x e) : d = e :=
  Locally.eq ds ((h.seals.and j.seals).mono fun _ _ hy => hy.1.unique hy.2)

lemma of_local (h : Locally X (fun Y f => U.Bracket b Y p (U.npu f x))) :
    U.Bracket b X p x := by
  obtain ⟨d,hd,-⟩ := existsUnique_glue ds (fun Y f => U.Stamp b Y p (U.npu f x)) h
    (fun _ _ _ j _ g => by rw [← npu_comp]; exact j.pull g)
    (fun _ _ _ _ h j => h.unique j)
  exact ⟨d,descend (h.mono fun _ f ⟨_,j⟩ => (show resm U.ds f d = _ from hd f _ j).symm ▸ j)⟩

end Stamp

variable {D' : Display k} {P' : Type} [AddCommGroup P'] [Module ℝ P'] [Lattice P']
    [IsOrderedAddMonoid P'] [IsOrderedModule ℝ P']
    {V : Setup D' P'} [V.Good]
    {F : DisplayMap D' D} {φ : P →ₗ[ℝ] P'} {X' : D'.Test}

omit [IsOrderedAddMonoid P] [IsOrderedModule ℝ P] in
lemma Stamp.map [HaveOmega k] [IsSite D] [IsSite D'] {x d}
    (h : U.Stamp b (F.obj X') p x d) (a : U.Compare V F φ) :
    V.Stamp b X' (φ p) (a.ncmpu X' x) (a.d.app X' d) where
  reduced t := by simpa only [map_zero] using! a.redcmp.lifted (h.reduced t)
  seals := by
    refine (Locally.comap F h.seals).mono fun Y f j => ?_
    have e : a.ncmpu Y (U.npu (F.map f) x) = V.npu f (a.ncmpu X' x) :=
      Units.ext (a.ncmp_natural f _)
    rw [← e, a.d.natural]
    exact j.map a


namespace Bracket

section
omit [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]

lemma basic (h : U.Bracket b X p x) : U.Bracket false X p x :=
  h.elim fun _ g => ⟨_,g.basic⟩

lemma pull (h : U.Bracket b X p x) (f : Y ⟶ X) : U.Bracket b Y p (U.npu f x) :=
  h.elim fun _ g => ⟨_,g.pull f⟩

lemma map [HaveOmega k] [IsSite D] [IsSite D'] {x}
    (h : U.Bracket b (F.obj X') p x) (a : U.Compare V F φ) :
    V.Bracket b X' (φ p) (a.ncmpu X' x) :=
  h.elim fun _ g => ⟨_,g.map a⟩

end

lemma descend [IsSite D] (h : Locally X (fun Y f => U.Bracket b Y p (U.npu f x))) :
    U.Bracket b X p x := Stamp.of_local h

lemma one : U.Bracket b X 0 1 := ⟨_,.one⟩

lemma inv (h : U.Bracket b X p x) : U.Bracket b X (-p) x⁻¹ :=
  h.elim fun _ g => ⟨_,g.inv⟩

lemma mul (h : U.Bracket b X p x) (j : U.Bracket b X q y) :
    U.Bracket b X (p+q) (x*y) :=
  h.elim fun _ g => j.elim fun _ i => ⟨_,g.mul i⟩

end Bracket
end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
