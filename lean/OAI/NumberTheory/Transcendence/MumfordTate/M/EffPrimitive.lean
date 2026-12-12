module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.EffSearch
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.ProjectiveTest
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiCross
public import OAI.NumberTheory.Transcendence.Eff.Vector

/-!
# Testing primitive presentations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Algorithm

open AlgebraicGeometry CategoryTheory Matrix
open Effective Deep Groups Measurement Cell Trellis
local notation "cc" => algebraMap ℚ ℂ

open scoped GeoSpace KZScope
open ProjectiveTest

local notation "pt" => Sp.pt (R := ℚ) cc

/-! ## Projective spaces -/

local instance (s : Shape) : ERep s.I := .via s.enum

abbrev indices (s : Shape) : EFI := by
  classical
  letI := Fintype.ofFinite s.I
  exact .of s.I

attribute [local effect] shapeN shapes

@[local effect] lemma indices_data : Can (INPUT s, getE (indices s)) := by
  eff_intro s
  eff_change finData s.I
  eff_apply can_finData_transfer _ _ s.enum.symm
  · eff_split
    · eff_intro i
      eff_change getE (s.enum (s.enum.symm i))
      rw [Equiv.apply_symm_apply]
      eff
    · eff_intro (i,h)
      eff_apply h
  · eff


local instance (s : Shape) : AGFrame (PSpace.rel s.I (Sp ℚ)) :=
  ProjectiveTest.frame s (SFT.base (Sp ℚ))

@[local effect] lemma ambient [SchAPI] :
    Can (INPUT s : Shape, schemeData (PSpace.rel s.I (Sp ℚ))) := by
  eff_intro s
  eff_apply targetData ℚ (SFT.base (Sp ℚ)) s <;> eff

/-! ## Cup kernel -/

def testMap {A : SchFT ℚ} {ι m : Type} [Finite ι] [DecidableEq m] [Fintype m]
    (e : A ⟶ PSpace.rel ι (Sp ℚ)) (d : ℕ) (r : (Cell.single A).Frames cc d m) :
    (m → ℚ) →ₗ[ℚ] Betti.cohom ℚ ((PSpace.rel ι (Sp ℚ)).pt pt) 2 →ₗ[ℚ]
      Betti.cohom ℚ (A.pt pt) (2 + d) :=
  ((Betti.cupH rfl).comp (Betti.pullH ℚ (e.an pt) 2)).flip.comp
    ((singleB pt ℚ d A).toLinearMap.comp r.b.equivFun.symm.toLinearMap)

lemma mem_test {A : SchFT ℚ} {ι m : Type} [Finite ι] [DecidableEq m] [Fintype m]
    (e : A ⟶ PSpace.rel ι (Sp ℚ)) (d : ℕ) (r : (Cell.single A).Frames cc d m) (y) :
    y ∈ LinearMap.ker (testMap e d r) ↔
      Primitive e (singleB pt ℚ d A (r.b.equivFun.symm y)) := by
  rw [LinearMap.mem_ker, LinearMap.ext_iff]
  rfl

attribute [local effect] embeds_rat GeneratorInput.rat

/-! ## Search candidates -/

abbrev PrimitiveWitness (n : Type) :=
  Σ (A : DSch ℚ) (s : Shape) (d : ℕ) (m : SEFI),
    (A.obj ⟶ PSpace.rel s.I (Sp ℚ)) × (Cell.single A.obj).Frames cc d m ×
      ℤ × Matrix m n ℚ

section
variable (pp : PP) {n : Type} [DecidableEq n] [Fintype n]

def Certifies (X : Sys ⊥ n) (w : PrimitiveWitness n) : Prop :=
  SmoothDim w.1.obj.π w.2.2.1 ∧
  IsClosedImmersion w.2.2.2.2.1.hom ∧
  PrimitiveMap pp X w.2.2.2.2.1 w.2.2.1 w.2.2.2.2.2.1 w.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2

lemma cert_iff (X : Sys ⊥ n) :
    TwistedPrimitive pp X ↔ ∃ w, Certifies pp X w := by
  constructor
  · rintro ⟨A,ι,e,d,a,b,c,m,r,t,f,p⟩
    obtain ⟨A,rfl⟩ := DSch.surj A
    refine ⟨⟨A,⟨ι,_,Fintype.equivFin _⟩,d,.on m,e,r,t,f⟩,⟨a,c⟩,b,p⟩
  · rintro ⟨⟨A,s,d,m,e,r,t,f⟩,⟨a,c⟩,b,p⟩
    exact ⟨A.obj,(indices s).toFI,e,d,a,b,c,m.toFI,r,t,f,p⟩

end

/-! ## Algorithm -/

variable (pp : PP) [SysKit pp] [GeoSpaceTools]
variable [AnSA] [BettiCompute] [CellAPI] [SchAPI] [FullMapAPI]

open scoped BettiEff in
@[local effect] lemma semi_map : Can (SINDEX n m, ESCH ℚ A,
    INPUT (x : GeoSpace pp ⊥ n) (s : Shape) (e : A ⟶ PSpace.rel s.I (Sp ℚ))
      (d : ℕ) (r : (Cell.single A).Frames cc d m),
    INPUT t f, semi (PrimitiveMap pp x.val e d r t f)) := by
  eff_intro' n m A x s e d r t f
  eff_semi_via x.val.IsHom ((GeoSpace.cell pp ⊥ r).twist t).val (f.map cc) ∧
    Function.Injective (f.map cc).mulVec ∧
    LinearMap.range f.mulVecLin = LinearMap.ker (testMap e d r)
  · eff_have : getE f.mulVecLin
    · eff_change getE f.mulVec
      eff
    eff_have : getE (e.an pt)
    · eff_change esa (fun x : A.pt pt => e.pt x)
      eff
    unfold testMap
    eff
  · rw [Submodule.ext_iff]
    simp only [mem_test]
    rfl

variable [GeomAPI] [SubAPI]

@[local effect] lemma semi_cert : Can (SINDEX n,
    INPUT (x : GeoSpace pp ⊥ n) (w : PrimitiveWitness n),
    semi (Certifies pp x.val w)) := by
  unfold Certifies
  eff

section
attribute [local irreducible] frameData
attribute [local effect] FramesEff.write

theorem primitiveSearch [BettiBasisAPI] : PrimitiveSearch pp where
  semi_test := by
    simp only [cert_iff]
    eff
  present := by
    eff_intro' n x h
    eff_obtain w hw : FIND w, Certifies pp x.val w
    · eff_search
      · exact (cert_iff ..).mp h
      · eff
      · eff
    eff_use w.1
    eff_use indices w.2.1
    eff_use (inferInstance : AGFrame (PSpace.rel w.2.1.I (Sp ℚ)))
    eff_use w.2.2.2.2.1
    eff_use w.2.2.1
    eff_use w.2.2.2.1.toEFI
    eff_use w.2.2.2.2.2.1
    eff_use w.2.2.2.2.2.2.1
    eff_use w.2.2.2.2.2.2.2
    eff_split
    · eff
    · exact ⟨hw.1.1,hw.2.1,hw.1.2,hw.2.2⟩

end
end OAI.NumberTheory.Transcendence.MumfordTate.M.Algorithm
