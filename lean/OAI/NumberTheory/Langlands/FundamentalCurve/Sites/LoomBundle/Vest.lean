module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle.Vector

/-!
# Modules over [ℂ]; finite locally free
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle

open CategoryTheory

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}

variable {ι j n : Type}

open scoped Matrix
open Pre


/-- A presheaf of [ℂ]-modules. -/
structure Vest (D : Display k) where
  obj : D.Test → Type 1
  [add (X : D.Test) : AddCommGroup (obj X)]
  [mod (X : D.Test) : Module (Scalar X) (obj X)]
  res {X Y : D.Test} : (X ⟶ Y) → obj Y → obj X
  res_id {X : D.Test} (p) : res (𝟙 X) p = p
  res_comp {X Y Z : D.Test} (f : X ⟶ Y) (g : Y ⟶ Z) (p) :
    res (f ≫ g) p = res f (res g p)
  res_add {X Y : D.Test} (f : X ⟶ Y) (s t) :
    res f (s + t) = res f s + res f t
  res_smul {X Y : D.Test} (f : X ⟶ Y) (c : Scalar Y) (s) :
    res f (c • s) = c.comp (locMap f) • res f s

attribute [instance] Vest.add Vest.mod

attribute [simp] Vest.res_id Vest.res_comp Vest.res_add Vest.res_smul

namespace Vest

variable {M N L : Vest D}

def pre (M : Vest D) : Pre D := ⟨M.obj,M.res,M.res_id,M.res_comp⟩

@[ext] structure Hom (M N : Vest D) where
  app (X : D.Test) : M.obj X →ₗ[Scalar X] N.obj X
  natural {X Y : D.Test} (f : X ⟶ Y) s : N.res f (app _ s) = app _ (M.res f s)


def Hom.id (M : Vest D) : Hom M M :=
  ⟨fun _ => .id, fun _ _ => rfl⟩

def Hom.comp (b : Hom N L) (a : Hom M N) : Hom M L :=
  ⟨fun _ => (b.app _).comp (a.app _), fun _ _ => by
    rw [LinearMap.comp_apply,b.natural,a.natural]; rfl⟩

structure Iso (M N : Vest D) where
  app (X : D.Test) : M.obj X ≃ₗ[Scalar X] N.obj X
  natural {X Y : D.Test} (f : X ⟶ Y) s : N.res f (app _ s) = app _ (M.res f s)

def Iso.symm (e : Iso M N) : Iso N M :=
  ⟨fun X => (e.app X).symm, fun f s => by
    apply (e.app _).injective
    rw [← e.natural]
    simp⟩

def Iso.hom (e : Iso M N) : Hom M N :=
  ⟨fun X => (e.app X).toLinearMap, e.natural⟩

/-- A frame on X. -/
@[ext] structure Rail (M : Vest D) (ι : Type) (X : D.Test) where
  run {Y : D.Test} (f : Y ⟶ X) : Vector Y ι ≃ₗ[Scalar Y] M.obj Y
  natural {Y Z : D.Test} (g : Z ⟶ Y) (f : Y ⟶ X) (v) :
    M.res g (run f v) = run (g ≫ f) (Vector.pull g v)

/-- A finite locally free module. -/
def FLF (M : Vest D) : Prop :=
  M.pre.Sheafy ∧ ∀ X, Locally X (fun Y _ => ∃ n, Nonempty (M.Rail (Fin n) Y))

def Rank (M : Vest D) (ι : Type) : Prop :=
  M.pre.Sheafy ∧ ∀ X, Locally X (fun Y _ => Nonempty (M.Rail ι Y))


def Rail.relabel (p : M.Rail ι X) (e : ι ≃ j) : M.Rail j X where
  run f := (Vector.relabel e).trans (p.run f)
  natural g f v := p.natural g f (Vector.relabel e v)

theorem Rank.flf [Finite ι] (h : M.Rank ι) : M.FLF := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨h.1,fun X => (h.2 X).mono fun _ _ ⟨p⟩ => ⟨n,⟨p.relabel e⟩⟩⟩

def rails (M : Vest D) (ι : Type) : Pre D where
  obj := M.Rail ι
  res f p := ⟨fun g => p.run (g ≫ f), fun _ _ _ => by rw [p.natural,Category.assoc]⟩
  res_id _ := Rail.ext (by simp)
  res_comp _ _ _ := Rail.ext (by simp)

theorem FLF.uniform [IsSite D] (c : MonoColor D) (h : M.FLF) :
    ∃ n, M.Rank (Fin n) := by
  obtain ⟨n,hn⟩ := rank_constant c _ (by
    rintro _ _ f _ ⟨p⟩
    exact ⟨(M.rails _).res f p⟩) (by
      rintro X _ _ ⟨p⟩ ⟨q⟩ x
      simpa using Vector.rank ((p.run (𝟙 X)).trans (q.run (𝟙 X)).symm) x) h.2
  exact ⟨n,h.1,hn⟩

abbrev vectorPre (D : Display k) (ι : Type) : Pre D :=
  (bare D (ι → ℂ)).up


def Rail.bare (p : M.Rail ι X) : IsoUnder (vectorPre D ι) M.pre X :=
  ⟨fun f => (p.run f).toEquiv, p.natural⟩

theorem rails_sheafy [IsSite D] (h : M.pre.Sheafy) : (M.rails ι).Sheafy := by
  have v : (vectorPre D ι).Sheafy := up_sheafy _ |>.mpr bare_sheafy
  refine inside (iso_sheafy v h) star_sheafy (fun _ p => Rail.bare p) (fun _ _ => ())
    (fun _ _ => rfl) (fun _ _ => rfl) ?_ ?_
  · intro X p q e _
    apply Rail.ext
    funext Y f
    exact LinearEquiv.ext fun v => congrArg (fun p => p.run f v) e
  rintro X (e : IsoUnder (vectorPre D ι) M.pre X) _ loc
  let r {Y} (f : Y ⟶ X) : Vector Y ι ≃ M.obj Y := e.run f
  have nat {Y Z} (f : Y ⟶ X) (g : Z ⟶ Y) (v) :
      M.res g (r f v) = r (g ≫ f) (Vector.pull g v) :=
    e.natural g f v
  have loc' : Locally X (fun Y f => ∃ p : M.Rail ι Y, r f = (p.run (𝟙 _)).toEquiv) :=
    loc.mono fun Y f ⟨p,hp,_⟩ => ⟨p, by
      rw [← Category.id_comp f]
      exact congrArg (fun a => IsoUnder.run a (𝟙 Y)) hp⟩

  have add {Y} (f : Y ⟶ X) (v w) : r f (v+w) = r f v + r f w := by
    refine h.ext ((loc'.pull f).mono ?_)
    rintro Z g ⟨p,hp⟩
    change M.res g _ = M.res g _
    rw [nat,M.res_add,nat,nat,hp]
    exact map_add (p.run (𝟙 _)) (Vector.pull g v) (Vector.pull g w)
  have smul {Y} (f : Y ⟶ X) (c : Scalar Y) (v) : r f (c • v) = c • r f v := by
    refine h.ext ((loc'.pull f).mono ?_)
    rintro Z g ⟨p,hp⟩
    change M.res g _ = M.res g _
    rw [nat,M.res_smul,nat,hp]
    exact map_smul (p.run (𝟙 _)) (c.comp (locMap g)) (Vector.pull g v)
  let p : M.Rail ι X := {
    run f := { toEquiv := r f, map_add' := add f, map_smul' := smul f }
    natural g f v := nat f g v
  }
  exact ⟨p,rfl,rfl⟩

variable [Fintype ι] [DecidableEq ι]

def Rail.act (p : M.Rail ι X) (a : C(X.base.space,FrameGL ι)) : M.Rail ι X where
  run f := (Vector.shift (a.comp (locMap f))).trans (p.run f)
  natural g f v := by
    simp only [LinearEquiv.trans_apply,p.natural,locMap_comp]
    rfl

theorem Rail.regular (p : M.Rail ι X) : Function.Bijective p.act := by
  constructor
  · intro a b h
    apply Vector.shift_ext
    intro v
    have e : Vector.shift (a.comp (locMap (𝟙 X))) v =
        Vector.shift (b.comp (locMap (𝟙 X))) v :=
      (p.run _).injective (congrArg (fun q => q.run (𝟙 X) v) h)
    rw [locMap_id] at e
    exact e
  intro q
  let d {Y} (f : Y ⟶ X) := (q.run f).trans (p.run f).symm
  have hd {Y} (f : Y ⟶ X) v : p.run f (d f v) = q.run f v :=
    (p.run f).apply_symm_apply _
  refine ⟨Vector.gl (d (𝟙 X)),Rail.ext ?_⟩
  funext Y f
  apply LinearEquiv.ext
  intro v
  change p.run f (Vector.shift _ v) = _
  rw [Vector.shift_eq _ f (d f) _, hd]
  intro w
  apply (p.run f).injective
  have hp := p.natural f (𝟙 X) (d (𝟙 X) w)
  rw [Category.comp_id,hd,q.natural,Category.comp_id] at hp
  rw [← hp, hd]


/-- The frame torsor. -/
def Rank.torsor [IsSite D] (h : M.Rank ι) : Torsor D (FrameGL ι) where
  presheaf := (M.rails ι).psh
  isSheaf := rails_sheafy h.1
  act := Rail.act
  act_one {X} (p : M.Rail ι X) := by
    apply Rail.ext
    funext Y f
    exact LinearEquiv.ext fun _ => congrArg (p.run f)
      (Vector.ext fun _ => Matrix.one_mulVec _)
  act_mul {X} (p : M.Rail ι X) a b := by
    apply Rail.ext
    funext Y f
    exact LinearEquiv.ext fun _ => congrArg (p.run f)
      (Vector.ext fun _ => (Matrix.mulVec_mulVec ..).symm)
  natural {X Y} f (p : M.Rail ι Y) a := by
    apply Rail.ext
    funext Z g
    change (Vector.shift (a.comp (locMap (g ≫ f)))).trans _ = _
    rw [locMap_comp]
    rfl
  regular p := Rail.regular p
  inhabit := h.2

end Vest
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle
