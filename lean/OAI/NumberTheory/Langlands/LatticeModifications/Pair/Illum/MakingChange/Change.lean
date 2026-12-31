module
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Coin
public import OAI.NumberTheory.Langlands.BUP.Gather
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Flip.FlipBook
import all OAI.NumberTheory.Langlands.Reassemble

/-! Calibration of change-making -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG

namespace MakingChange

variable {I : Type} (U : UFrame I) [U.CI] [Serre.Available.{0}] [Db.Law] [BUP.Law]
variable (A : I → Heart) (a : ∀ i, (A i).coin.Tails)
local notation "S" => fun i => Heart.C (A i)
local notation "Z" => Heart.stepCoin U A
local notation "K" => Db.step U S
local notation "R" => U.ranked S
local notation "b" => Db.stepBend U S

abbrev Reading := (K).Gather R (fun i => (A i).coin.H0)

variable (g : Reading U A)

/-- Spell out the row settlement identification, on a family of heart objects. -/
def row (x : (R).cat) :
    IsoA (g.raw ((b).lift x)) x :=
  (R).iso _ _ fun i => (a i).settle.app _

def payout (x : (R).cat) : IsoA (g.get ((Z).rise x)) x :=
  (g.app ((b).lift x)).trans (row U A a g x)

/-- The reading is normalized to agree on families of heart objects. -/
def Calibrated (e : g.get = (Z).H0) : Prop :=
  payout U A a g =
    (e.symm ▸ (Heart.stepTails U A).settle.app :
      ∀ x : (R).cat, IsoA (g.get ((Z).rise x)) x)

private def balance : AI ((Z).rise.seq g.get) (AF.id _) where
  app := payout U A a g
  natural {x y} := (R).natural ((Z).rise.seq g.get) (AF.id _) (fun z => (payout U A a g z).hom) (by
    intro x y f
    have h := g.natural ((b).liftMap x y f)
    erw [← (b).bridge_map] at h
    refine Flip.next (x := g.app ((b).lift x)) (y := g.app ((b).lift y))
      (x' := row U A a g x) (y' := row U A a g y) (r := (R).map x y f) h ?_
    unfold Flip row
    erw [← (R).map_seq,← (R).map_seq]
    apply congrArg
    funext i
    erw [(b).eval_liftMap]
    exact (a i).settle.natural (f i))

private def twist (t : AI (AF.id (R).cat) (AF.id _)) : Reading U A where
  get := g.get
  ok := g.ok
  app x := (g.app x).trans (t.app _)
  natural f := Flip.next (x := g.app _) (y := g.app _) (g.natural f) (t.natural _)

private lemma payout_twist (t : AI (AF.id (R).cat) (AF.id _)) (x) :
    payout U A a (twist U A g t) x = ((balance U A a g).app x).trans (t.app x) := by
  let r := row U A a g x
  let j := g.app ((b).lift x)
  change (j.trans (t.app _)).trans r = (j.trans r).trans (t.app x)
  rw [IsoA.trans_assoc,IsoA.trans_assoc]
  exact congrArg _ (IsoA.ext (t.natural r.hom).symm)

lemma calibrated : ∃ (g : Reading U A) (e : g.get = (Z).H0), Calibrated U A a g e := by
  obtain ⟨⟨q,k,j,h⟩,e⟩ := PlayData.reassemble U A a
  change q = _ at e
  subst q
  let g : Reading U A := ⟨_,k,j,h⟩
  let s := balance U A a g
  let r := (Heart.stepTails U A).settle
  refine ⟨twist U A g (s.symm.trans r),rfl,?_⟩
  unfold Calibrated
  funext x
  refine (payout_twist U A a g _ x).trans ?_
  change (s.app x).trans ((s.app x).symm.trans (r.app x)) = r.app x
  erw [← IsoA.trans_assoc,IsoA.self_trans_symm,IsoA.refl_trans]

omit [Serre.Available] [Db.Law] [BUP.Law] in
private lemma transition {C : Ac.{0}} {x y x' y' : C} (a c : IsoA x x') (d e : IsoA y y')
    {f : Mor x y} {h : Mor x' y'} (s : Flip a d f h) (t : Flip c e f h) (i : f.IsIso) :
    a.hom = c.hom ↔ d.hom = e.hom := by
  have k := i.seq d.hom_isIso
  rw [s] at k
  rw [← (k.of_seq_right a.hom_isIso).cancel_right,← s,← t,i.cancel_left]

open PlayData

lemma unique (v : Reading U A) (e : g.get = (Z).H0) (p : v.get = (Z).H0)
    (s : Calibrated U A a g e) (t : Calibrated U A a v p) : g = v := by
  rcases g with ⟨q,k,j,h⟩
  rcases v with ⟨q',k',j',h'⟩
  change q = _ at e
  change q' = _ at p
  subst q q'
  let g : Reading U A := ⟨_,k,j,h⟩
  let eq (x) := (j x).hom = (j' x).hom
  have step {x y} {f : x ⟶ y} (i : (play U A f).IsIso) : eq x ↔ eq y :=
    transition _ _ _ _ (h f) (h' f) i
  have anchor (x) : eq ((b).lift x) :=
    (row U A a g x).hom_isIso.cancel_right.mp
      (congrArg IsoA.hom (congrFun (s.trans t.symm) x))
  have same : j = j' := funext fun x => IsoA.ext
    ((step (inc_play U A x)).mp ((step (strike_iso U A a x)).mpr (anchor _)))
  subst j'
  rfl

end MakingChange

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
