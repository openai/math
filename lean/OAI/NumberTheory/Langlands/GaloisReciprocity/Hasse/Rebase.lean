module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Constant
import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Identify
import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Test
import OAI.NumberTheory.Langlands.FRep.Basic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Spread

/-!
# Re-presentations and good reduction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse

open AlgebraicGeometry.Langlands.EtaleTheory AG Space _root_.NumberField _root_.CategoryTheory

variable {F E K : Type} [Field F] [Field E] [Field K]
  {G H : Type} [Group G] [Group H]

namespace TorsorCover

variable {X Y : Space ℤ} {T : TorsorCover G X} {S : TorsorCover H X}
  {T' : TorsorCover G Y} {S' : TorsorCover H Y}
  {U : FRep E G} {V : FRep E H}

lemma Identify.map (z : T.Identify S U V) (σ : E →+* K) :
    T.Identify S (U.map σ) (V.map σ) := by
  let := σ.toAlgebra
  obtain ⟨e, a, b⟩ := z
  refine ⟨LinearEquiv.baseChange E K U V ∘ e, a.comp _, ?_⟩
  intro g y
  have r := congrArg (LinearMap.baseChange K) (show
    (e y).toLinearMap ∘ₗ U.ρ g.1 =
      V.ρ g.2 ∘ₗ (e (ptMap (T.pairRight S g) y)).toLinearMap
      from LinearMap.ext (b g y))
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at r
  exact LinearMap.congr_fun r

private lemma Identify.pull {u} (z : T.Identify S U V)
    (t : TMap T' T u) (s : TMap S' S u) :
    T'.Identify S' U V := by
  obtain ⟨p, pp, pg⟩ := t
  obtain ⟨q, qq, qg⟩ := s
  let f : T'.pairSpace S' ⟶ T.pairSpace S := pb.lift
    (pb.fst .. ≫ p) (pb.snd .. ≫ q) (by
      rw [Category.assoc, Category.assoc, pp, qq, ← Category.assoc,
        pb.condition, Category.assoc])
  have h (g) : T'.pairRight S' g ≫ f = f ≫ T.pairRight S g := pb.hom_ext
    (congrArg (pb.fst .. ≫ ·) (pg _)) (congrArg (pb.snd .. ≫ ·) (qg _))
  obtain ⟨e, a, b⟩ := z
  refine ⟨e ∘ ptMap f, a.comp_continuous (continuous_ptMap _), ?_⟩
  intro g y x
  simp only [Function.comp_apply]
  rw [b, ← ptMap_comp, ← h, ptMap_comp]

private lemma pulled {u} (t : TMap T' T u) {A B : Space ℤ} {p : B ⟶ A}
    {l : A ⟶ X} {l' : B ⟶ Y} (h : l' ≫ u = p ≫ l) :
    TMap (T'.pull l') (T.pull l) p := by
  obtain ⟨f, a, b⟩ := (pullMap _ _).trans t
  exact ⟨pb.lift f ((T'.pull l').π ≫ p) (by rw [a, h, Category.assoc]), rfl,
    fun g => pb.hom_ext (b g) (congrArg (· ≫ p) ((T'.pull l').over g))⟩

end TorsorCover

namespace CoeffSystem

def Identification.map {L M : CoeffSystem F E} (z : L.Identification M) (σ : E →+* K) :
    (L.map σ).Identification (M.map σ) :=
  ⟨z.mask, z.W, z.l, z.r, z.left, z.right, fun _ _ _ => (z.compare ..).map _⟩

section
variable [NumberField F]

/-- A good model with the original coefficient field. -/
structure Extension (L : CoeffSystem F E) (v : FinPlace F) where
  data : CoeffSystem (integers v.Comp) E
  identification :
    Identification (L.change (algebraMap F v.Comp))
      (data.change (algebraMap (integers v.Comp) v.Comp))

def Extension.good {L : CoeffSystem F E} {v} (M : L.Extension v)
    (σ : E →+* ℂ) : L.GoodModel σ v :=
  ⟨M.data.map σ, M.identification.map σ⟩

end
end CoeffSystem

namespace Constant

variable {R : Type} [CommRing R]

def constant (X : Var R) (U : FRep E Unit) : CoeffSystem R E :=
  Datum.single ⟨X, Unit, cover _, U⟩

private lemma square {X Y : Var F} {X' Y' : Var K} {f : F →+* K}
    (a : X.BaseOver f X') (b : Y.BaseOver f Y') (l : X.obj ⟶ Y.obj) :
    ∃ l' : X'.obj ⟶ Y'.obj, IsPullback a.top l'.left l.left b.top := by
  have h : (a.top ≫ l.left) ≫ Y.obj.hom = X'.obj.hom ≫ sp f := by
    rw [Category.assoc, Over.w, a.sq.w]
  let g : X'.obj ⟶ Y'.obj := Over.homMk _ (b.sq.lift_snd _ _ h)
  refine ⟨g, .of_bot ?_ (b.sq.lift_fst _ _ h).symm b.sq⟩
  rw [Over.w, Over.w]
  exact a.sq

open TorsorCover CoeffSystem

set_option backward.isDefEq.respectTransparency.types false in
private lemma across {L : CoeffSystem F E} {X : Var F} {U : FRep E Unit}
    (z : L.Identification (constant X U))
    (f : F →+* K) (Y : Var R) (g : R →+* K)
    (b : X.BaseOver f (Y.change g)) :
    Nonempty ((L.change f).Identification ((constant Y U).change g)) := by
  let a i := (L.obj i).X.changeOver f
  let c i j u := (z.W i j u).changeOver f
  choose l hl using fun i j u => square (c i j u) (a i) (z.l i j u)
  choose r hr using fun i j u => square (c i j u) b (z.r i j u)
  refine ⟨⟨z.mask, (fun i j u => (z.W i j u).change f), l, r, ?_, ?_, ?_⟩⟩
  · intro i
    exact pieces_base (z.left i) (a i).top (fun j => (c i _ j.2).top) (fun j => hl i _ j.2)
  · intro j
    exact pieces_base (z.right j) b.top (fun i => (c _ j i.2).top) (fun i => hr _ j i.2)
  · intro i j u
    apply (z.compare i j u).pull
      (pulled (pullMap _ _) (hl i j u).w.symm)
      (pulled _ (hr i j u).w.symm)
    let S := (((constant Y U).change g).obj j).T
    refine ⟨S.π ≫ b.top, ?_, ?_⟩
    · exact Category.comp_id _
    · intro h
      rw [← Category.assoc, S.over]
      exact (Category.comp_id _).symm

variable [NumberField F] (v : FinPlace F)
  {X : Var F} {Y : Var (𝓞 F)}

private lemma localSquare (b : Y.BaseOver (algebraMap (𝓞 F) F) X) :
    Nonempty (X.BaseOver (algebraMap F v.Comp)
      ((localModel Y v).change (algebraMap _ v.Comp))) := by
  let f := algebraMap (𝓞 F) F
  let g := algebraMap F v.Comp
  let Z := (localModel Y v).change (algebraMap _ v.Comp)
  let c : Y.BaseOver (g.comp f) Z :=
    (Y.changeOver (toCompleted v)).trans ((localModel Y v).changeOver (algebraMap _ v.Comp))
  have h : c.top ≫ Y.obj.hom = (Z.obj.hom ≫ sp g) ≫ sp f := by
    rw [c.sq.w, Category.assoc, sp_comp]
  refine ⟨⟨b.sq.lift _ _ h, .of_right ?_ (b.sq.lift_snd ..) b.sq⟩⟩
  rw [b.sq.lift_fst, ← sp_comp]
  exact c.sq

theorem integral_extension {U : FRep E Unit} {L : CoeffSystem F E}
    (z : L.Identification (constant X U))
    (b : Y.BaseOver (algebraMap (𝓞 F) F) X) :
    Nonempty (L.Extension v) := by
  obtain ⟨t⟩ := localSquare v b
  obtain ⟨s⟩ := across z _ _ _ t
  exact ⟨⟨_, s⟩⟩

end Constant

namespace CoeffSystem
open Constant

variable (L : CoeffSystem F E) (σ : E →+* ℂ)

/-- Identification (over ℂ) with a constant coefficient presentation. -/
def TrivialCoeff (X : Var F) : Prop :=
  Nonempty ((L.map σ).Identification ((coeff X).map inc))

variable {L σ} {X : Var F}

theorem TrivialCoeff.good [NumberField F] (h : L.TrivialCoeff σ X)
    {Y : Var (𝓞 F)} (b : Y.BaseOver (algebraMap (𝓞 F) F) X) (v : FinPlace F) :
    Nonempty (L.GoodModel σ v) := by
  have z : Nonempty ((L.map σ).Identification
      (constant X ((1 : FRep ℚ Unit).map inc))) := h
  obtain ⟨t⟩ := z
  obtain ⟨M⟩ := Constant.integral_extension v t b
  exact ⟨⟨M.data, M.identification⟩⟩

private lemma retarget {X : Space ℤ} {T : TorsorCover G X} {S : TorsorCover Unit X}
    {A : FRep E G} {U V : FRep E Unit}
    (z : T.Identify S A U) (d : U.dim = V.dim) :
    T.Identify S A V := by
  let p := LinearEquiv.ofFinrankEq U V d
  obtain ⟨e, a, b⟩ := z
  refine ⟨(·.trans p) ∘ e, a.comp _, ?_⟩
  rintro ⟨g, ⟨⟩⟩ y u
  simpa only [Function.comp_apply, LinearEquiv.trans_apply, show () = (1 : Unit) from rfl,
    map_one, Module.End.one_apply] using congrArg p (b (g, 1) y u)

theorem TrivialCoeff.of_identification {U : FRep ℂ Unit} (d : U.dim = 1)
    (z : (L.map σ).Identification (constant X U)) :
    L.TrivialCoeff σ X := by
  refine ⟨⟨z.mask, z.W, z.l, z.r, z.left, z.right, ?_⟩⟩
  intro i j u
  refine retarget (z.compare i j u) ?_
  change U.dim = ((1 : FRep ℚ Unit).map inc).dim
  simp [d]

variable (σ) in
theorem TrivialCoeff.of_original (z : L.Identification (constant X 1)) :
    L.TrivialCoeff σ X :=
  .of_identification (U := (1 : FRep E Unit).map σ) (by simp) (z.map σ)

variable (X) in
/-- In particular the trivial-coefficient presentation over E works. -/
theorem identify_constant (U : FRep E Unit) :
    Nonempty ((constant X U).Identification (constant X U)) := by
  apply aligned_family
  intro i
  refine ⟨𝟙 _, inferInstanceAs (IsIso (𝟙 _)), ?_⟩
  refine ⟨(fun _ => LinearEquiv.refl _ _), IsLocallyConstant.const _, ?_⟩
  rintro ⟨⟨⟩, ⟨⟩⟩
  intros
  rfl

end CoeffSystem
end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
