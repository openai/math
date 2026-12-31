module

public import OAI.NumberTheory.Langlands.Hyper.Fibers
public import OAI.LinearAlgebra.Langlands.Complexif.ComplexificationBasic

/-!
# Complexification of trials
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open LinearAlgebra.Langlands

open CategoryTheory

variable {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
  {L : Type} [AddCommGroup L] [Module ℝ L]

namespace Sys

abbrev complex (A : Sys ℝ C) : Sys ℂ C where
  obj X := Complexif (A.obj X)
  res u := Complexif.map (A.res u)
  res_id X := by rw [A.res_id]; rfl
  res_comp _ _ _ := Complexif.ext (A.res_comp ..) (A.res_comp ..)

def complexMap {A B : Sys ℝ C} (f : A.Hom B) : A.complex.Hom B.complex :=
  Hom.mk (fun X => Complexif.map (f.app X))
    (fun u _ => Complexif.ext (f.natural u _) (f.natural u _))

end Sys

namespace Perp

variable {D : Columns J} {M : Sys ℝ C} (P : Perp D M)

/-- Relation on complex versus real vectors. -/
def both (i) (x : Complexif (M.obj (D.X i))) (y) :=
  P.rel i x.re y ∧ P.rel i x.im y

lemma both_add {i x x' y} (h : P.both i x y) (h' : P.both i x' y) : P.both i (x+x') y :=
  ⟨P.add h.1 h'.1,P.add h.2 h'.2⟩

lemma both_smul {i x y} (c : ℂ) (h : P.both i x y) : P.both i (c • x) y := by
  rw [both,Complexif.smul_re,Complexif.smul_im,sub_eq_add_neg,← neg_smul]
  exact ⟨P.add (P.smul _ h.1) (P.smul _ h.2), P.add (P.smul _ h.2) (P.smul _ h.1)⟩

def complex : Perp D M.complex where
  rel i x y := P.both i x y.re ∧ P.both i x y.im
  zero _ _ := ⟨⟨P.zero ..,P.zero ..⟩,P.zero ..,P.zero ..⟩
  symm h := ⟨⟨P.symm h.1.1,P.symm h.2.1⟩,P.symm h.1.2,P.symm h.2.2⟩
  add h h' := ⟨P.both_add h.1 h'.1,P.both_add h.2 h'.2⟩
  smul c h := ⟨P.both_smul c h.1,P.both_smul c h.2⟩
  refine h _ _ := and_congr (and_congr (P.refine h _ _) (P.refine h _ _))
    (and_congr (P.refine h _ _) (P.refine h _ _))
  disjoint a b h _ _ :=
    ⟨⟨P.disjoint a b h _ _,P.disjoint a b h _ _⟩,P.disjoint a b h _ _,P.disjoint a b h _ _⟩

end Perp

namespace Trial

abbrev complex (T : Trial ℝ C L) : Trial ℂ C (Complexif L) where
  A := T.A.complex
  M := T.M.complex
  i := Sys.complexMap T.i
  p X := Complexif.map (T.p X)
  natural u _ := Complexif.ext (T.natural u _) (T.natural u _)
  zero X _ := Complexif.ext (T.zero X _) (T.zero X _)

variable {T : Trial ℝ C L}

lemma Abundant.complex (h : T.Abundant J) : T.complex.Abundant J := by
  intro X
  exact (h X).mono fun Y _ h z =>
    let ⟨x,hx⟩ := h z.re
    let ⟨y,hy⟩ := h z.im
    ⟨⟨x,y⟩,Complexif.ext hx hy⟩

lemma Good.complex (h : T.Good J) : T.complex.Good J where
  inj X _ _ e := Complexif.ext (h.inj X (congrArg Complexif.re e)) (h.inj X (congrArg Complexif.im e))
  exact hz :=
    let ⟨x,hx⟩ := h.exact (congrArg Complexif.re hz)
    let ⟨y,hy⟩ := h.exact (congrArg Complexif.im hz)
    ⟨⟨x,y⟩,Complexif.ext hx hy⟩
  surj X z := ((h.surj X z.re).and (h.surj X z.im)).mono fun _ _ ⟨⟨x,hx⟩,⟨y,hy⟩⟩ =>
    ⟨⟨x,y⟩,Complexif.ext hx hy⟩

lemma Fibers.complex (h : T.Fibers J) : T.complex.Fibers J where
  glue l _ S hs y over comp := by
    obtain ⟨x,hx,ux⟩ := h.glue l.re S hs (fun _ u g => (y u g).re)
      (fun _ u g => congrArg Complexif.re (over u g))
      (fun _ _ u g v => congrArg Complexif.re (comp u g v))
    obtain ⟨z,hz,uz⟩ := h.glue l.im S hs (fun _ u g => (y u g).im)
      (fun _ u g => congrArg Complexif.im (over u g))
      (fun _ _ u g v => congrArg Complexif.im (comp u g v))
    exact ⟨⟨x,z⟩, ⟨Complexif.ext hx.1 hz.1,fun _ u g => Complexif.ext (hx.2 u g) (hz.2 u g)⟩,
      fun _ hv => Complexif.ext
        (ux _ ⟨congrArg Complexif.re hv.1, fun _ u g => congrArg Complexif.re (hv.2 u g)⟩)
        (uz _ ⟨congrArg Complexif.im hv.1, fun _ u g => congrArg Complexif.im (hv.2 u g)⟩)⟩

/-- Weight-zero labels, complexified. -/
def complexSub (W : Submodule ℝ L) : Submodule ℂ (Complexif L) where
  carrier := {z | z.re ∈ W ∧ z.im ∈ W}
  zero_mem' := ⟨W.zero_mem,W.zero_mem⟩
  add_mem' h k := ⟨W.add_mem h.1 k.1,W.add_mem h.2 k.2⟩
  smul_mem' _ _ h := ⟨W.sub_mem (W.smul_mem _ h.1) (W.smul_mem _ h.2),
    W.add_mem (W.smul_mem _ h.2) (W.smul_mem _ h.1)⟩

def toComplex (W : Submodule ℝ L) : complexSub W →ₗ[ℂ] Complexif W where
  toFun z := ⟨⟨_,z.prop.1⟩,⟨_,z.prop.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {W : Submodule ℝ L}

def Solve.complex (s : T.Solve W) : T.complex.Solve (complexSub W) where
  y X := (Complexif.map (s.y X)).comp (toComplex W)
  natural u _ := Complexif.ext (s.natural u _) (s.natural u _)
  over X _ := Complexif.ext (s.over X _) (s.over X _)

lemma Detected.complex (h : T.Detected J W) : T.complex.Detected J (complexSub W) :=
  let ⟨D,P,h⟩ := h
  ⟨D,P.complex,fun i _ h' => ⟨h i _ h'.1.1,h i _ h'.2.2⟩⟩

end Trial
end OAI.NumberTheory.Langlands.Hyper
