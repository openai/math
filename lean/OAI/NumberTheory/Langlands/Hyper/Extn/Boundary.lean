module

public import OAI.NumberTheory.Langlands.Hyper.Two
public import OAI.NumberTheory.Langlands.Hyper.ExtOne

/-!
# Boundary class of a locally exact sequence

P3 §22 col:conventions. Represented by the map out of a two-term complex resolving
the quotient. In our signless convention the map is positive projection; this is
**negative** projection in Koszul dg Hom (conversion from signless multiplies by -1
on degree -1 since the map has degree 1).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L : Sys k C}
  {D : Type 1} [SmallCategory D] {K : GrothendieckTopology D} {F : D ⥤ C}

structure Extn (J : GrothendieckTopology C) (A E B : Sys k C) where
  i : A.Hom E
  p : E.Hom B
  inj (X : C) : Function.Injective (i.app X)
  zero (X) (x) : p.app X (i.app X x) = 0
  exact (X) (x) : p.app X x = 0 → ∃ y, i.app X y = x
  surj {X} (x : B.obj X) : Loc J fun Y f => ∃ y, p.app Y y = B.res f x

namespace Extn

variable {A E B A' E' B' : Sys k C} (e : Extn J A E B)

abbrev pull (h : Lifts F K J) : Extn K (A.pull F) (E.pull F) (B.pull F) where
  i := e.i.pull F
  p := e.p.pull F
  inj _ := e.inj _
  zero _ := e.zero _
  exact _ := e.exact _
  surj x := (e.surj x).restrict h

abbrev cone := two (-1) e.i

lemma cone_scale (X : C) (t : kˣ) (x) :
    (e.cone.dg X).scale t x = ((t:k)^(-1:ℤ) • x.1, x.2) := by
  rw [two.scale, neg_add_cancel, zpow_zero, one_smul]


def aug : Cycle e.cone (B.single 0) 0 :=
  .mk (fun X => e.p.app X ∘ₗ LinearMap.snd ..) (fun u x => e.p.natural u x.2)
    (fun _ => Grade.degree_zero_iff.mpr fun t x => by
      rw [cone_scale, B.homog_single _ _ t, zpow_zero, one_smul]
      rfl)
    (fun X x => by
      rw [two.d]
      exact (e.zero X x.1).symm)

def proj : Cycle e.cone (A.single 0) 1 :=
  .mk (fun _ => LinearMap.fst ..) (fun _ _ => rfl)
    (fun _ t x => by
      rw [cone_scale, A.homog_single _ _ t]
      change (t:k)^(0:ℤ) • x.1 = (t:k)^(1:ℤ) • ((t:k)^(-1:ℤ) • x.1)
      rw [← mul_smul, ← zpow_add₀ t.ne_zero]
      rfl)
    (fun _ _ => rfl)

abbrev resolution : Res J B where
  toCoeff := e.cone
  ε := e.aug
  surj x := (e.surj x).mono (by
    rintro _ _ ⟨y,hy⟩
    exact ⟨(0,y), by rw [two.d]; exact Prod.ext rfl (map_zero _), hy⟩)
  acyclic {X} x hx hex := by
    obtain ⟨y,hy⟩ := e.exact X x.2 hex
    have h : (e.cone.dg X).d (y,0) = x := by
      rw [two.d] at hx ⊢
      exact Prod.ext ((e.inj X) ((map_zero _).trans (congrArg Prod.snd hx).symm)) hy
    exact .all fun _ f => ⟨e.cone.res f (y,0), by rw [e.cone.d_res, h]⟩

def classOne : ExtOne J B A :=
  ⟨H.roof e.resolution e.proj, H.homog_roof e.resolution e.proj⟩

lemma restrict_classOne (h : Lifts F K J) :
    ExtOne.restrict h e.classOne = (e.pull h).classOne :=
  Subtype.ext (H.pull_roof h e.resolution e.proj)

variable [CharZero k]

/-- Boundary of an input map into B. -/
def boundary : L.Hom B →ₗ[k] ExtOne J L A where
  toFun f := ExtOne.pre f e.classOne
  map_add' f g := Subtype.ext (H.pre_add f g _)
  map_smul' r f := Subtype.ext (H.pre_smul r f _)

lemma boundary_val (f : L.Hom B) :
    (e.boundary f).val = H.pre f (H.roof e.resolution e.proj) := rfl

lemma restrict_boundary (h : Lifts F K J) (f : L.Hom B) :
    ExtOne.restrict h (e.boundary f) = (e.pull h).boundary (L := L.pull F) (f.pull F) := by
  apply Subtype.ext
  rw [ExtOne.val_restrict, boundary_val, H.pull_pre, H.pull_roof]
  rfl

lemma pre_boundary {M : Sys k C} (g : L.Hom M) (f : M.Hom B) :
    ExtOne.pre g (e.boundary f) = e.boundary (f.pre g) :=
  Subtype.ext (H.pre_pre g f _)

lemma natural (e' : Extn J A' E' B')
    (a : A.Hom A') (r : E.Hom E') (b : B.Hom B')
    (hi : ∀ X x, r.app X (e.i.app X x) = e'.i.app X (a.app X x))
    (hp : ∀ X x, e'.p.app X (r.app X x) = b.app X (e.p.app X x))
    (f : L.Hom B) :
    ExtOne.post a (e.boundary f) = e'.boundary (b.pre f) := by
  have h : Over b e.resolution e'.resolution (two.map _ _ _ _ _ hi) := fun X x => hp X x.2
  apply Subtype.ext
  rw [ExtOne.val_post, boundary_val, boundary_val, ← H.pre_post, ← H.pre_pre, H.pre_roof h,
    H.post_roof]
  rfl

lemma boundary_zero (f : L.Hom B) (l : L.Hom E)
    (hl : ∀ X x, e.p.app X (l.app X x) = f.app X x) : e.boundary f = 0 := by
  let a : Cycle (L.single 0) e.cone 0 :=
    .mk (fun X => LinearMap.prod 0 (l.app X))
      (fun u x => Prod.ext (map_zero (A.res u)) (l.natural u x))
      (fun _ => Grade.degree_zero_iff.mpr fun t x => by
        rw [cone_scale, L.homog_single _ x t, zpow_zero, one_smul]
        exact Prod.ext (smul_zero _) rfl)
      (fun X _ => by
        rw [two.d]
        exact Prod.ext rfl ((map_zero (e.i.app X)).trans (map_zero (l.app X)).symm))
  have h : Over f (.trivial J L) e.resolution a := hl
  apply Subtype.ext
  rw [boundary_val, H.pre_roof h, show e.proj.pre a = 0 from Cycle.ext fun _ _ => rfl, map_zero]
  rfl

end Extn

end OAI.NumberTheory.Langlands.Hyper
