module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Revue
public import OAI.NumberTheory.Langlands.DG.Graph.Carriage
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Spectator choreography: the action criterion -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open _root_.CategoryTheory DG Filter Orch Active
open scoped Ac

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {ι : Type} {L : Lab ι} {A : Scene L} {m : Seal.Mode}
  {D : DGCat.{0}} [Stable D] {B C : Ac.{0}} [Tensor B]
  (i : (A.sec m).C ⟶ D)
  {t : Concert D B}
  {F : AF B C} {M : Type}
  {T : Orch C B} {s : T.Sound}
  (c : Camera t.data T M)
  {z : (ActionA.regular B).ModData (T.action s) F}
  {R : Store.{0}}
  {N : Ac.{0}} (r : A.seed.Carriage N) (j : AF N B)

/-- The wire picture need only exist on live observations. -/
structure Pas where
  live : A.seed.Obj → M → Prop
  W : ∀ x n, live x n → B
  row (x n l) : Mor (c.obs n (acFunctor i.rep.h ((A.gen m).seat x))) (F (W x n l))
  /-- Inserting a spectator on a wire. -/
  step (x a n l k) : IsoA (W x n l ⊗ₒ j a) (W (r.sit x a) n k)

namespace Pas

-- F implicit cannot infer? type parameter
variable {i c r j}
  (p : Pas (F := F) i c r j)

/-- Ambient data on edges (including tests). -/
structure Script where
  edge {x y} (e : A.seed.edge x y) (n l k) : Mor (F (p.W x n l)) (F (p.W y n k))
  test (x) {m n} (u : c.test m n) (l k) : Mor (F (p.W x m l)) (F (p.W x n k))

variable (V : z.active.Vault R) (ρ : R.Region)

/-- Laws on an ambient script: support, edge compatibility and static columns. -/
structure Choreography (v : p.Script) : Prop where
  bank : R.Bank ρ
  live (x a n) : p.live x n ↔ p.live (r.sit x a) n
  edge {x y} (e : A.seed.edge x y) :
    ∃ t, R.Tiny t ∧ ∀ n l k, V.holds (t ⊔ ρᶜ) (v.edge e n l k)
  test (x) {m n} (u : c.test m n) (l k) :
    V.holds ρᶜ (v.test x u l k)
  spectate {x y} (e : A.seed.edge x y) (a n l k h g) :
    z.active.wr (v.edge e n l k) (j a) ≫ₐ F.map (p.step y a n k g).hom =
      F.map (p.step x a n l h).hom ≫ₐ v.edge (r.edge e a) n h g
  natural (x a) {m n} (u : c.test m n) (l k h g) :
    z.active.wr (v.test x u l k) (j a) ≫ₐ F.map (p.step x a n k g).hom =
      F.map (p.step x a m l h).hom ≫ₐ v.test _ u h g
  push (x) {a b} (f : Mor a b) (n l h g) :
    z.active.wl _ (F.map (j.map f)) ≫ₐ F.map (p.step x b n l g).hom =
      F.map (p.step x a n l h).hom ≫ₐ v.edge (r.push x f) n h g
  out (x a) (f : Out F (j a)) : V.holds ρ f →
    ∃ e : A.seed.edge (r.sit x a) x, ∀ n h l,
      v.edge e n h l = F.map (p.step x a n l h).inv ≫ₐ z.active.headOut _ f
  enter (x a) (f : In F (j a)) : V.holds ρ f →
    ∃ e : A.seed.edge x (r.sit x a), ∀ n l h,
      v.edge e n l h = z.active.headIn _ f ≫ₐ F.map (p.step x a n l h).hom

/-- Camera agrees with the script. -/
structure Tracks (v : p.Script) : Prop where
  clear : c.Clear
  high (x) : ∀ᶠ n in c.high, p.live x n
  good (x n) : p.live x n → c.ok n (acFunctor i.rep.h ((A.gen m).seat x))
  header (x n l) : ∃ g, p.row x n l ≫ₐ g = aid _ ∧ V.holds ⊤ (g ≫ₐ p.row x n l)
  test (x) {a b} (u : c.test a b) (l k) :
    (c.ray u).app (acFunctor i.rep.h ((A.gen m).seat x)) ≫ₐ p.row x b k =
      p.row x a l ≫ₐ v.test x u l k
  edge {x y} (e : A.seed.edge x y) (n l k) :
    (c.obs n).map ((acFunctor i.rep.h).map ((A.gen m).speak e)) ≫ₐ p.row y n k =
      p.row x n l ≫ₐ v.edge e n l k

variable (rank : B → ℝ)

/-- The resulting action and its properties. -/
structure Dance where
  play : Performance (A.sec m).C B
  inner (a) : A.Inner m (play.actor a)
  pair : play.data.Bridge t.data (acFunctor i.rep.h)
  uniform {a b} (e : rank a = rank b) :
    ∀ [DirectedStore R], R.stageMist.Like (play.actor a) (play.actor b)
  maps {a b} (f g : Mor a b) : F.map f = F.map g → play.data.map f = play.data.map g
  shift (x) {a b} (f : Mor (F a) (F b)) (h : V.holds ρ f) :
    ∃ g : Mor (play.data.obj a ((A.gen m).seat x)) (play.data.obj b ((A.gen m).seat x)),
      ∀ n l,
        (c.obs n).map ((acFunctor i.rep.h).map g) ≫ₐ
            (pair.seq (c.bridge n)).grow z (p.row x n l) b =
          (pair.seq (c.bridge n)).grow z (p.row x n l) a ≫ₐ z.active.wl _ f
  sit (x a) : IsoA (play.data.obj (j a) ((A.gen m).seat x)) ((A.gen m).seat (r.sit x a))
  realize (x a n l h) :
    (c.obs n).map ((acFunctor i.rep.h).map (sit x a).hom) ≫ₐ p.row _ n h =
      (pair.seq (c.bridge n)).grow z (p.row x n l) (j a) ≫ₐ F.map (p.step x a n l h).hom

private def pad (p : Prop) {X : Type} [Zero X] (f : p → X) : X :=
  open Classical in if h : p then f h else 0

private lemma yes {p : Prop} {X : Type} [Zero X] (h : p) (f : p → X) : pad p f = f h :=
  dite_eq_left h

variable {p V ρ rank}
  (deep : V.Deep rank) (span : ∀ a, ∃ b, rank a = rank (j b))
  {q : Lab.Prices ι D} {k : ℝ}
  (ac : A.Acoustic m) (hq : L.Clear m q) (hi : A.Runs m q k i)
  (access : ∀ a, L.Access q q (t.actor a))

section total
variable
  {live : A.seed.Obj → M → Prop}
  (W : A.seed.Obj → M → B)
  (row : ∀ x n, Mor (c.obs n (acFunctor i.rep.h ((A.gen m).seat x))) (F (W x n)))
  (step : ∀ x a n, live x n → live (r.sit x a) n → IsoA (W x n ⊗ₒ j a) (W (r.sit x a) n))

abbrev full : Pas (F := F) i c r j :=
  ⟨live,fun x n _ => W x n,fun x n _ => row x n,step⟩

variable (v : (full W row step).Script)

private abbrev dress : Dresser c F (A.gen m).seat (acFunctor i.rep.h) where
  live := live
  wire := W
  row := row
  ray x _ _ u := pad _ (fun l => pad _ (v.test x u l))

variable (ch : (full W row step).Choreography V ρ v)
  (tr : (full W row step).Tracks V v)
include ch tr

private def badge (x a) : (dress W row step v).Badge (V.bank ρ) x (j a) (r.sit x a) where
  live := ch.live _ _
  hom n := pad _ fun l => F.map (step x a n l ((ch.live ..).mp l)).hom
  inv n := pad _ fun l => F.map (step x a n l ((ch.live ..).mp l)).inv
  hom_inv n l := by
    rw [yes l,yes l,← AF.map_seq,IsoA.hom_inv,AF.map_aid]
  inv_hom n l := by
    rw [yes l,yes l,← AF.map_seq,IsoA.inv_hom,AF.map_aid]
  out_ f h := by
    obtain ⟨e,g⟩ := ch.out x a f h
    refine ⟨(A.gen m).speak e, fun n k l => ?_⟩
    have y := tr.edge e n k l
    rw [g] at y
    beta_reduce
    rw [yes l]
    exact y
  in_ f h := by
    obtain ⟨e,g⟩ := ch.enter x a f h
    refine ⟨(A.gen m).speak e, fun n l k => ?_⟩
    have y := tr.edge e n l k
    rw [g] at y
    beta_reduce
    rw [yes l]
    exact y
  natural u l k := by
    have p := (ch.live x a _).mp l
    have b := (ch.live x a _).mp k
    dsimp only [dress] at *
    rw [yes l,yes k,yes k,yes l,yes p,yes b]
    exact ch.natural _ _ u l k p b

include deep span

private lemma troupe : (dress W row step v).Troupe V ρ rank where
  clear := tr.clear
  high := tr.high
  good := tr.good
  natural x _ _ u l k := by
    dsimp only [dress]
    rw [yes l,yes k]
    exact tr.test _ u l k
  clean x n l := by
    obtain ⟨g,e,h⟩ := tr.header x n l
    exact deep.clean ch.bank _ _ e h
  deep := deep
  bank := ch.bank
  rays x _ _ u l k := by
    dsimp only [dress]
    rw [yes l,yes k]
    exact ch.test _ u l k
  badges x a := by
    obtain ⟨b,k⟩ := span a
    refine ⟨_,_,badge W row step v ch tr x b,k,fun n l => ?_⟩
    dsimp only [badge]
    rw [yes l]
    exact (V.bank _).map _
  edges e := by
    obtain ⟨t,ht,h⟩ := ch.edge e
    refine ⟨fun n => pad _ fun l => pad _ (v.edge e n l), ?_, t,ht,?_⟩
    · intro n l k
      beta_reduce
      rw [yes l,yes k]
      exact tr.edge e n l k
    · rintro n ⟨l,k⟩
      beta_reduce
      rw [yes l,yes k]
      exact h n l k

include ac hq hi access

private lemma total [SealLaw] [DirectedStore R] :
    Nonempty ((full W row step).Dance V ρ rank) := by
  obtain ⟨e⟩ := ac.revue hq hi (troupe deep span W row step v ch tr) access
  choose sit h using fun x a => e.lifts (badge W row step v ch tr x a)
  refine ⟨⟨e.play,e.inner,e.pair,fun g _ => e.uniform g,e.maps,e.shift,sit,?_⟩⟩
  intro x a n l _
  have u := h x a n l
  dsimp only [badge] at u
  rw [yes l] at u
  exact u

end total

include ac hq hi access deep span

theorem dance [SealLaw] [DirectedStore R] {v : p.Script}
    (ch : p.Choreography V ρ v) (tr : p.Tracks V v) :
    Nonempty (p.Dance V ρ rank) := by
  obtain ⟨live,w,f,s⟩ := p
  obtain ⟨W,rfl⟩ : ∃ W : A.seed.Obj → M → B, w = fun x n _ => W x n := by
    refine ⟨fun x n => pad _ (w x n),?_⟩
    funext x n l
    exact (yes l _).symm
  obtain ⟨row,rfl⟩ : ∃ row : ∀ x n, Mor (c.obs n (acFunctor i.rep.h ((A.gen m).seat x))) (F (W x n)), f = fun x n _ => row x n := by
    refine ⟨fun x n => pad _ (f x n),?_⟩
    funext x n l
    exact (yes l _).symm
  exact total deep span ac hq hi access W row s v ch tr

end OAI.NumberTheory.Langlands.LatticeModifications.Scene.Pas
