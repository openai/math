import OAI.RepresentationTheory.Algebraic.ReductiveProducts
import OAI.RepresentationTheory.Graded.SemidirectProduct

/-!
Products and projections for semidirect products with compatible dilations.
-/

/-! Products of split groups. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

variable {G G' N N' P P' : Type}
    [Group G] [Group G'] [Group N] [Group N'] [Group P] [Group P']
    {O : CoordinateRing G} {O' : CoordinateRing G'}
    {R : DilationGroup N} {R' : DilationGroup N'} {S : DilationGroup P} {S' : DilationGroup P'}

variable {ι : Type} {K L M : ι → Type}
    [∀ i, Group (K i)] [∀ i, Group (L i)] [∀ i, Group (M i)]
    {Q : ∀ i, CoordinateRing (K i)} {T : ∀ i, DilationGroup (L i)} {U : ∀ i, DilationGroup (M i)}

namespace DilationGroup

def unit : DilationGroup Unit := constantDilation (RegularGroup.unique ⊤)

def prod (R : DilationGroup N) (R' : DilationGroup N') : DilationGroup (N × N') where
  O := R.O.prod R'.O
  regular := R.regular.prod R'.regular
  dilate t := (R.dilate t).prodMap (R'.dilate t)
  dilate_one := by simp
  dilate_mul := by simp [dilate_mul]
  reg_dilate :=
    (R.reg_dilate.comp (IsRegular.fst.pair (IsRegular.fst.comp IsRegular.snd))).pair
      (R'.reg_dilate.comp (IsRegular.fst.pair (IsRegular.snd.comp IsRegular.snd)))

def pi (T : ∀ i, DilationGroup (L i)) : DilationGroup (∀ i, L i) where
  O := CoordinateRing.pi fun i => (T i).O
  regular := RegularGroup.pi fun i => (T i).regular
  dilate t := .pi fun i => ((T i).dilate t).comp (Pi.evalMonoidHom _ i)
  dilate_one _ := funext fun i => (T i).dilate_one _
  dilate_mul _ _ _ := funext fun i => (T i).dilate_mul ..
  reg_dilate := IsRegular.pi fun i =>
    (T i).reg_dilate.comp (IsRegular.fst.pair ((IsRegular.eval _ i).comp IsRegular.snd))

theorem Positive.prod (h : R.Positive) (h' : R'.Positive) :
    (R.prod R').Positive :=
  fun _ => Prod.ext (h _) (h' _)

theorem Positive.pi (h : ∀ i, (T i).Positive) : (pi T).Positive :=
  fun _ => funext fun i => h i _

theorem DilationMap.one (R : DilationGroup N) (R' : DilationGroup N') : R.DilationMap R' 1 :=
  ⟨IsRegular.const _, fun _ _ => (map_one _).symm⟩

theorem DilationMap.fst (R : DilationGroup N) (R' : DilationGroup N') :
    (R.prod R').DilationMap R (.fst _ _) :=
  ⟨IsRegular.fst, fun _ _ => rfl⟩

theorem DilationMap.snd (R : DilationGroup N) (R' : DilationGroup N') :
    (R.prod R').DilationMap R' (.snd _ _) :=
  ⟨IsRegular.snd, fun _ _ => rfl⟩

theorem DilationMap.eval (T : ∀ i, DilationGroup (L i)) (i : ι) :
    (pi T).DilationMap (T i) (Pi.evalMonoidHom _ i) :=
  ⟨IsRegular.eval _ i, fun _ _ => rfl⟩

theorem DilationMap.pair {p : P →* N} {q : P →* N'} (hp : S.DilationMap R p)
    (hq : S.DilationMap R' q) :
    S.DilationMap (R.prod R') (p.prod q) :=
  ⟨hp.reg.pair hq.reg, fun t x => Prod.ext (hp.dilate t x) (hq.dilate t x)⟩

theorem DilationMap.prodMap {p : N →* P} {q : N' →* P'} (hp : R.DilationMap S p)
    (hq : R'.DilationMap S' q) :
    (R.prod R').DilationMap (S.prod S') (p.prodMap q) :=
  (hp.comp (.fst _ _)).pair (hq.comp (.snd _ _))

theorem DilationMap.pi {p : ∀ i, P →* L i} (hp : ∀ i, S.DilationMap (T i) (p i)) :
    S.DilationMap (pi T) (.pi p) :=
  ⟨IsRegular.pi (fun i => (hp i).reg), fun t x => funext fun i => (hp i).dilate t x⟩

end DilationGroup

namespace ReductiveAction

def prod (J : ReductiveAction R O) (J' : ReductiveAction R' O') :
    ReductiveAction (R.prod R') (O.prod O') where
  positive := J.positive.prod J'.positive
  reductive := J.reductive.prod J'.reductive
  ad g := (J.ad g.1).prodMap (J'.ad g.2)
  reg_ad :=
    (J.reg_ad.comp ((IsRegular.fst.comp IsRegular.fst).pair (IsRegular.fst.comp IsRegular.snd))).pair
      (J'.reg_ad.comp ((IsRegular.snd.comp IsRegular.fst).pair (IsRegular.snd.comp IsRegular.snd)))
  ad_one _ := Prod.ext (J.ad_one _) (J'.ad_one _)
  ad_mul _ _ _ := Prod.ext (J.ad_mul ..) (J'.ad_mul ..)
  ad_dilate _ _ _ := Prod.ext (J.ad_dilate ..) (J'.ad_dilate ..)

def pi (J : ∀ i, ReductiveAction (T i) (Q i)) : ReductiveAction (.pi T) (CoordinateRing.pi Q) where
  positive := .pi (fun i => (J i).positive)
  reductive := .pi (fun i => (J i).reductive)
  ad g := .pi fun i => ((J i).ad (g i)).comp (Pi.evalMonoidHom _ i)
  reg_ad := IsRegular.pi fun i =>
    (J i).reg_ad.comp (((IsRegular.eval _ i).comp IsRegular.fst).pair ((IsRegular.eval _ i).comp IsRegular.snd))
  ad_one _ := funext fun i => (J i).ad_one _
  ad_mul _ _ _ := funext fun i => (J i).ad_mul ..
  ad_dilate _ _ _ := funext fun i => (J i).ad_dilate ..

theorem Maps.eval (J : ∀ i, ReductiveAction (T i) (Q i)) (i : ι) :
    (pi J).Maps (J i) (Pi.evalMonoidHom _ i) (Pi.evalMonoidHom _ i) :=
  ⟨.eval _ _, IsRegular.eval _ _, fun _ _ => rfl⟩

end ReductiveAction

namespace SemidirectProduct

def constantSplit (r : Reductive O) :
    SemidirectProduct (.constantDilation r.toRegularGroup) .unit O where
  positive _ := rfl
  reductive := r
  inc := 1
  con := .id _
  base := .id _
  tail _ := ()
  arrow := .one _ _
  reg_con := IsRegular.id
  dilate_con _ _ := rfl
  reg_base := IsRegular.id
  reg_tail := IsRegular.const _
  base_con _ := rfl
  base_inc _ := rfl
  tail_inc _ := rfl
  combine x := mul_one x

def unit : SemidirectProduct .unit .unit (⊤ : CoordinateRing Unit) := constantSplit (.unique _)

variable (B : SemidirectProduct S R O) (B' : SemidirectProduct S' R' O')
    (D : ∀ i, SemidirectProduct (U i) (T i) (Q i))

def prod : SemidirectProduct (S.prod S') (R.prod R') (O.prod O') where
  positive := B.positive.prod B'.positive
  reductive := B.reductive.prod B'.reductive
  inc := B.inc.prodMap B'.inc
  con := B.con.prodMap B'.con
  base := B.base.prodMap B'.base
  tail x := (B.tail x.1, B'.tail x.2)
  arrow := B.arrow.prodMap B'.arrow
  reg_con := (B.reg_con.comp IsRegular.fst).pair (B'.reg_con.comp IsRegular.snd)
  dilate_con _ _ := Prod.ext (B.dilate_con ..) (B'.dilate_con ..)
  reg_base := (B.reg_base.comp IsRegular.fst).pair (B'.reg_base.comp IsRegular.snd)
  reg_tail := (B.reg_tail.comp IsRegular.fst).pair (B'.reg_tail.comp IsRegular.snd)
  base_con _ := Prod.ext (B.base_con _) (B'.base_con _)
  base_inc _ := Prod.ext (B.base_inc _) (B'.base_inc _)
  tail_inc _ := Prod.ext (B.tail_inc _) (B'.tail_inc _)
  combine _ := Prod.ext (B.combine _) (B'.combine _)

def pi : SemidirectProduct (.pi U) (.pi T) (CoordinateRing.pi Q) where
  positive := .pi fun i => (D i).positive
  reductive := .pi fun i => (D i).reductive
  inc := .pi fun i => (D i).inc.comp (Pi.evalMonoidHom _ i)
  con := .pi fun i => (D i).con.comp (Pi.evalMonoidHom _ i)
  base := .pi fun i => (D i).base.comp (Pi.evalMonoidHom _ i)
  tail x i := (D i).tail (x i)
  arrow := .pi fun i => (D i).arrow.comp (.eval _ i)
  reg_con := IsRegular.pi fun i => (D i).reg_con.comp (IsRegular.eval _ i)
  dilate_con _ _ := funext fun i => (D i).dilate_con ..
  reg_base := IsRegular.pi fun i => (D i).reg_base.comp (IsRegular.eval _ i)
  reg_tail := IsRegular.pi fun i => (D i).reg_tail.comp (IsRegular.eval _ i)
  base_con _ := funext fun i => (D i).base_con _
  base_inc _ := funext fun i => (D i).base_inc _
  tail_inc _ := funext fun i => (D i).tail_inc _
  combine _ := funext fun i => (D i).combine _

namespace Map

def one : B.Map B' :=
  ⟨1, 1, 1, .one _ _, by simp, by simp⟩

def fst : (B.prod B').Map B :=
  ⟨.fst _ _, .fst _ _, .fst _ _, .fst _ _, fun _ => rfl, fun _ => rfl⟩

def snd : (B.prod B').Map B' :=
  ⟨.snd _ _, .snd _ _, .snd _ _, .snd _ _, fun _ => rfl, fun _ => rfl⟩

def eval (i : ι) : (SemidirectProduct.pi D).Map (D i) :=
  ⟨Pi.evalMonoidHom _ i, Pi.evalMonoidHom _ i, Pi.evalMonoidHom _ i,
   .eval _ i, fun _ => rfl, fun _ => rfl⟩

variable {B B' D}

def pair {X Y Z : Type} [Group X] [Group Y] [Group Z]
    {F : DilationGroup X} {E : DilationGroup Y} {A : CoordinateRing Z} {C : SemidirectProduct F E A}
    (u : C.Map B) (v : C.Map B') : C.Map (B.prod B') :=
  ⟨u.p.prod v.p, u.n.prod v.n, u.g.prod v.g, u.arrow.pair v.arrow,
   fun y => Prod.ext (u.inc y) (v.inc y), fun h => Prod.ext (u.con h) (v.con h)⟩

def pi (u : ∀ i, B.Map (D i)) : B.Map (SemidirectProduct.pi D) :=
  ⟨.pi (fun i => (u i).p), .pi (fun i => (u i).n), .pi (fun i => (u i).g),
   .pi (fun i => (u i).arrow),
   fun y => funext fun i => (u i).inc y, fun h => funext fun i => (u i).con h⟩

variable (B B')

def diag : B.Map (B.prod B) := (id B).pair (id B)

end Map

end SemidirectProduct

end

end OAI.RepresentationTheory.Graded
