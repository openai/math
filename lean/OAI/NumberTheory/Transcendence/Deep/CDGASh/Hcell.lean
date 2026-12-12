module

public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Cx
public import OAI.NumberTheory.Transcendence.Geo.Topos.CellH

/-!
# Cell cohomology with CDGA coefficients

Convenience API for functoriality under arrows, and constants:
`c.hcell` takes cohomology with constant coefficients into
cohomology with the CDGA coefficients; `c.act` is scalar action
written without a local Scalar instance.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence

variable {I J : Type*} [Category* I] [Category* J]
variable {S : Sites J} {T : Sites J} {U : Sites J} {V : Sites J}
variable {W W' : Cell J} {i : ℤ}

namespace Sites.Map

variable {A : Type*} [AddCommGroup A]

lemma restrict_smul (f : T.Map S) {R : Type*} [Ring R] [Module R A]
    (r : R) (x : S.H W A i) :
    f.restrict W A i (r • x) = r • f.restrict W A i x :=
  (Coeffs.Arrow.linear_const (X := Cx.single 0 A) f Cx.Hom.linear_id).hcell_smul W i r x

lemma hpull_restrict (f : T.Map S) (g : W ⟶ W') (x : S.H W' A i) :
    (T.constants A).hpull g i (f.restrict W' A i x) =
      f.restrict W A i ((S.constants A).hpull g i x) :=
  Coeffs.Arrow.hcell_naturality (.const f (.id _)) g i x

lemma hpre_restrict (f : T.Map S) (F : I ⥤ J) (X : Cell I)
    (x : S.H (X.map F) A i) :
    (T.constants A).hpre F X i (f.restrict (X.map F) A i x) =
      (f.pre F).restrict X A i ((S.constants A).hpre F X i x) :=
  Coeffs.Arrow.hcell_pre (.const f (.id _)) F X i x

end Sites.Map

namespace CDGACoeffs

variable {A : CDGACoeffs S} {B : CDGACoeffs T} {C : CDGACoeffs U} {D : CDGACoeffs V}
variable {f : T.Map S} {g : U.Map T}

abbrev hcell (A : CDGACoeffs S) (W : Cell J) (i : ℤ) := A.cx.hcell W i

namespace Arrow

abbrev hcell (u : A.Arrow B) (W : Cell J) (i : ℤ) :
    A.hcell W i →+ B.hcell W i :=
  u.cx.hcell W i

lemma hcell_id (A : CDGACoeffs S) (W : Cell J) (i : ℤ) :
    (id A).hcell W i = AddMonoidHom.id _ :=
  Coeffs.Arrow.hcell_id (M := A.cx) W i

lemma hcell_comp (v : B.Arrow C) (u : A.Arrow B) (W : Cell J) (i : ℤ) :
    (v.comp u).hcell W i = (v.hcell W i).comp (u.hcell W i) :=
  Coeffs.Arrow.hcell_comp v.cx u.cx W i

lemma hcell_comp_apply (v : B.Arrow C) (u : A.Arrow B) (x : A.hcell W i) :
    (v.comp u).hcell W i x = v.hcell W i (u.hcell W i x) := by
  rw [hcell_comp]; rfl

lemma hcell_square {u : A.Arrow B} {v : B.Arrow C} {s : A.Arrow D} {t : D.Arrow C}
    (h : v.comp u = t.comp s) (x : A.hcell W i) :
    v.hcell W i (u.hcell W i x) = t.hcell W i (s.hcell W i x) := by
  rw [← hcell_comp_apply, h, hcell_comp_apply]

end Arrow
namespace Map

abbrev hcell (u : Map f A B) (W : Cell J) (i : ℤ) :
    A.hcell W i →+ B.hcell W i :=
  u.cx.hcell W i

lemma arrow_hcell (u : Map f A B) (W : Cell J) (i : ℤ) :
    u.arrow.hcell W i = u.hcell W i := rfl

lemma hcell_congr {u : Map f A B} {f' : T.Map S} {v : Map f' A B} (h : u.arrow = v.arrow)
    (W : Cell J) (i : ℤ) :
    u.hcell W i = v.hcell W i :=
  congrArg (fun t => t.hcell W i) h

lemma hcell_id (A : CDGACoeffs S) (W : Cell J) (i : ℤ) :
    (id A).hcell W i = AddMonoidHom.id _ :=
  Arrow.hcell_id A W i

lemma hcell_comp (v : Map g B C) (u : Map f A B) (W : Cell J) (i : ℤ) :
    (v.comp u).hcell W i = (v.hcell W i).comp (u.hcell W i) :=
  Arrow.hcell_comp v.arrow u.arrow W i

lemma hcell_comp_apply (v : Map g B C) (u : Map f A B) (x : A.hcell W i) :
    (v.comp u).hcell W i x = v.hcell W i (u.hcell W i x) := by
  rw [hcell_comp]; rfl

lemma hcell_square {u : Map f A B} {v : Map g B C}
    {f' : V.Map S} {g' : U.Map V} {s : Map f' A D} {t : Map g' D C}
    (h : (v.comp u).arrow = (t.comp s).arrow) (x : A.hcell W i) :
    v.hcell W i (u.hcell W i x) = t.hcell W i (s.hcell W i x) := by
  rw [← hcell_comp_apply, hcell_congr h, hcell_comp_apply]

variable {A' : CDGACoeffs S} {B' : CDGACoeffs T}

lemma hcell_pre (u : Map f A B) (s : A'.Hom A) (x : A'.hcell W i) :
    (u.pre s).hcell W i x = u.hcell W i (s.hcell W i x) := by
  rw [← arrow_hcell, pre_arrow, Arrow.hcell_comp_apply]; rfl

lemma hcell_post (u : Map f A B) (t : B.Hom B') (x : A.hcell W i) :
    (u.post t).hcell W i x = t.hcell W i (u.hcell W i x) := by
  rw [← arrow_hcell, post_arrow, Arrow.hcell_comp_apply]; rfl

lemma hcell_pre_post {u : Map f A B} {t : B.Hom B'}
    {s : A.Hom A'} {v : Map f A' B'} (h : u.post t = v.pre s)
    (x : A.hcell W i) :
    t.hcell W i (u.hcell W i x) = v.hcell W i (s.hcell W i x) := by
  rw [← hcell_post, h, hcell_pre]

end Map

lemma Map.hcell_cxHom {A' : CDGACoeffs S} (u : A.Hom A') (W : Cell J) (i : ℤ) :
    u.hcell W i = u.cxHom.hcell W i :=
  Coeffs.Hom.hcell_arrow u.cxHom W i

namespace ConstMap

variable {R R' : Type*} [CommRing R] [CommRing R'] (c : A.ConstMap R)

def hcell (W : Cell J) (i : ℤ) : S.H W R i →+ A.hcell W i :=
  c.single.hcell W i

lemma hpull_hcell (g : W ⟶ W') (x : S.H W' R i) :
    A.cx.hpull g i (c.hcell W' i x) =
      c.hcell W i ((S.constants R).hpull g i x) :=
  Coeffs.Hom.hcell_naturality c.single g i x

lemma hpre_hcell (F : I ⥤ J) (X : Cell I) (x : S.H (X.map F) R i) :
    A.cx.hpre F X i (c.hcell _ i x) =
      (c.reindex F).hcell X i ((S.constants R).hpre F X i x) :=
  Coeffs.Hom.hcell_pre c.single F X i x

variable {c} in
lemma Maps.hcell {d : B.ConstMap R'} {σ : R →+* R'} {u : A.Arrow B}
    (h : c.Maps d σ u) (x : S.H W R i) :
    u.hcell W i (c.hcell W i x) =
      d.hcell W i (u.base.contra W i σ.toAddMonoidHom x) := by
  rw [ConstMap.hcell, ConstMap.hcell, ← Coeffs.Hom.hcell_arrow, ← Coeffs.Hom.hcell_arrow]
  exact Coeffs.Arrow.hcell_square h.single W i x

variable {c} in
lemma Maps.hcell_map {d : B.ConstMap R'} {σ : R →+* R'} {u : Map f A B}
    (h : c.Maps d σ u.arrow) (x : S.H W R i) :
    u.hcell W i (c.hcell W i x) =
      d.hcell W i (f.contra W i σ.toAddMonoidHom x) :=
  h.hcell x

lemma hcell_post (u : A.Arrow B) (x : S.H W R i) :
    u.hcell W i (c.hcell W i x) =
      (c.post u).hcell W i (u.base.restrict W R i x) := by
  rw [Sites.Map.restrict_eq]
  exact (c.maps_post u).hcell x

lemma hcell_pre (σ : R' →+* R) (x : S.H W R' i) :
    (c.pre σ).hcell W i x =
      c.hcell W i ((Sites.Map.id S).contra W i σ.toAddMonoidHom x) := by
  have h := (c.maps_pre σ).hcell x
  rwa [Arrow.hcell_id] at h

/-! ## Scalar action -/

/-- Scalar action in cell cohomology. -/
def act (r : R) (x : A.hcell W i) : A.hcell W i :=
  letI := c.scalar
  r • x

lemma act_eq (r : R) (x : A.hcell W i) :
    letI := c.scalar
    c.act r x = r • x := rfl

lemma hcell_smul (r : R) (x : S.H W R i) :
    c.hcell W i (r • x) = c.act r (c.hcell W i x) :=
  letI := c.scalar
  c.single_linear.hcell_smul W i r x

variable {c} in
lemma Maps.hcell_act {d : B.ConstMap R'} {σ : R →+* R'} {u : A.Arrow B}
    (h : c.Maps d σ u) (r) (x : A.hcell W i) :
    u.hcell W i (c.act r x) = d.act (σ r) (u.hcell W i x) :=
  letI := c.scalar
  letI := d.scalar
  h.semilinear.hcell_smul W i r x

variable {c} in
lemma Maps.hcell_act_map {d : B.ConstMap R'} {σ : R →+* R'} {u : Map f A B}
    (h : c.Maps d σ u.arrow) (r) (x : A.hcell W i) :
    u.hcell W i (c.act r x) = d.act (σ r) (u.hcell W i x) :=
  h.hcell_act r x

lemma pre_act (σ : R' →+* R) (r) (x : A.hcell W i) :
    (c.pre σ).act r x = c.act (σ r) x := by
  have h := (c.maps_pre σ).hcell_act r x
  rwa [Arrow.hcell_id] at h

lemma hpull_act (g : W ⟶ W') (r) (x : A.hcell W' i) :
    A.cx.hpull g i (c.act r x) = c.act r (A.cx.hpull g i x) :=
  letI := c.scalar
  A.cx.hpull_smul g i r x

lemma hpre_act (F : I ⥤ J) (X : Cell I) (r) (x : A.hcell (X.map F) i) :
    A.cx.hpre F X i (c.act r x) = (c.reindex F).act r (A.cx.hpre F X i x) :=
  letI := c.scalar
  A.cx.hpre_smul F X i r x

section
variable (r s : R) (x y : A.hcell W i)

@[simp] lemma act_zero : c.act r (0 : A.hcell W i) = 0 := by
  let := c.scalar
  exact smul_zero _

@[simp] lemma zero_act : c.act 0 x = 0 := by
  let := c.scalar
  exact zero_smul R _

@[simp] lemma one_act : c.act 1 x = x := by
  let := c.scalar
  exact one_smul R _

lemma act_add : c.act r (x + y) = c.act r x + c.act r y := by
  let := c.scalar
  exact smul_add r x y

lemma add_act : c.act (r + s) x = c.act r x + c.act s x := by
  let := c.scalar
  exact add_smul r s x

lemma mul_act : c.act (r * s) x = c.act r (c.act s x) := by
  let := c.scalar
  exact mul_smul r s x

lemma natCast_act (n : ℕ) : c.act n x = n • x := by
  let := c.scalar
  exact Nat.cast_smul_eq_nsmul R n x

lemma intCast_act (n : ℤ) : c.act n x = n • x := by
  let := c.scalar
  exact Int.cast_smul_eq_zsmul R n x

end

end ConstMap
end CDGACoeffs
end OAI.NumberTheory.Transcendence
