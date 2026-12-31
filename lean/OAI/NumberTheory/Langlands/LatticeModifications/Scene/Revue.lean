module

public import OAI.NumberTheory.Langlands.Troupe
public import OAI.NumberTheory.Langlands.PerformanceReprise
import OAI.NumberTheory.Langlands.Price.Display.DisplayReflect

/-!
# Action construction from dressed certificates
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open _root_.CategoryTheory DG Orch
open scoped Ac

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {ι : Type} {L : Lab ι} {A : Scene L} {m : Seal.Mode}
  {D : DGCat.{0}} [Stable D] {B : Ac.{0}} [Tensor B]
  {q : Lab.Prices ι D} {r : ℝ} {i : (A.sec m).C ⟶ D}
  {t : Concert D B}
  {C : Ac.{0}} {F : AF B C} {M : Type}
  {T : Orch C B} {s : T.Sound}
  {c : Camera t.data T M}
  (d : Dresser c F (A.gen m).seat (acFunctor i.rep.h))
  {z : (ActionA.regular B).ModData (T.action s) F}

-- Dresser criterion.
structure Revue (l : B → ℝ) (p : Mist) (b : z.active.Bank) where
  play : Performance (A.sec m).C B
  inner (a) : A.Inner m (play.actor a)
  pair : play.data.Bridge t.data (acFunctor i.rep.h)
  uniform {a b} : l a = l b → p.Like (play.actor a) (play.actor b)
  maps {a b} (f g : Mor a b) : F.map f = F.map g → play.data.map f = play.data.map g
  shift (x) {a u} (f : Mor (F a) (F u)) (h : b.ok f) :
    ∃ g : Mor (play.data.obj a ((A.gen m).seat x)) (play.data.obj u ((A.gen m).seat x)),
      ∀ n, d.live x n →
        (c.obs n).map ((acFunctor i.rep.h).map g) ≫ₐ
            (pair.seq (c.bridge n)).grow z (d.row x n) u =
          (pair.seq (c.bridge n)).grow z (d.row x n) a ≫ₐ z.active.wl _ f
  lifts {x y a} (H : d.Badge b x a y) :
    ∃ g : IsoA (play.data.obj a ((A.gen m).seat x)) ((A.gen m).seat y),
      ∀ n, d.live x n →
        (c.obs n).map ((acFunctor i.rep.h).map g.hom) ≫ₐ d.row y n =
          (pair.seq (c.bridge n)).grow z (d.row x n) a ≫ₐ H.hom n

namespace Acoustic
variable {d} (ac : A.Acoustic m) (hq : L.Clear m q) (hi : A.Runs m q r i)

include ac hi

lemma inj_seed {x y} :
    Function.Injective (@(acFunctor i.rep.h).map ((A.gen m).seat x) ((A.gen m).seat y)) := by
  obtain ⟨_,hz,_,a,b⟩ := ac.narrow x y
  change Function.Injective (@i.h.map ((A.gen m).obj x) ((A.gen m).obj y))
  intro u v h
  rw [← sub_eq_zero]
  exact (hi hz).display'.short_zero a b (by rw [Functor.map_sub,h,sub_self])

lemma tails {b : z.active.Bank} (w : d.Well b) {x y}
    (f g : Mor ((A.gen m).seat x) ((A.gen m).seat y)) :
    (∀ᶠ n in c.high, (c.obs n).map ((acFunctor i.rep.h).map f) =
      (c.obs n).map ((acFunctor i.rep.h).map g)) → f = g :=
  fun h => ac.inj_seed hi (w.clear.sharp _ _ (w.lit x) (w.lit y) h)

include hq
variable [SealLaw]

lemma maps {b : z.active.Bank} (w : d.Ready b) {v} (S : Spotlight (i := i) t v)
    {a u} (f g : Mor a u) (h : F.map f = F.map g) : S.play.data.map f = S.play.data.map g := by
  have booth := ac.booth hq hi
  have pa : A.Inner m (S.play.perform.obj a).enh := S.inner a
  have pu : A.Inner m (S.play.perform.obj u).enh := S.inner u
  apply booth.inner.promoted_ext pa pu (S.play.perform.arrow f) (S.play.perform.arrow g)
  intro x
  have k : (t.data.map f).app (acFunctor i.rep.h ((A.gen m).seat x)) =
      (t.data.map g).app (acFunctor i.rep.h ((A.gen m).seat x)) := by
    have l := w.toWell.lit x
    apply w.clear.sharp _ _ (w.clear.lit l a) (w.clear.lit l u)
    refine (w.high x).mono fun n p => (w.piece x n p u).cancel ?_
    rw [Bridge.grow_cross,Bridge.grow_cross,h]
  suffices (acFunctor i.rep.h).map ((S.play.data.map f).app ((A.gen m).seat x)) =
      (acFunctor i.rep.h).map ((S.play.data.map g).app ((A.gen m).seat x)) from
    booth.sharp (.inl (Eq.refl x)) pa pu this
  apply ((S.pair.go u ((A.gen m).seat x)).hom_isIso.cancel_right).mp
  rw [Bridge.go_map,Bridge.go_map,k]

lemma revue {R : Store.{0}} [DirectedStore R] {V : z.active.Vault R}
    {r' l} (e : d.Troupe V r' l)
    (access : ∀ a, L.Access q q (t.actor a)) :
    Nonempty (Revue d l R.stageMist (V.bank r')) := by
  have w := e.ready
  obtain ⟨v,h⟩ := w.exists_records
  obtain ⟨S⟩ := ac.spotlight hq hi access (w.halo h) w.laws
  refine ⟨⟨S.play, S.inner, S.pair, fun eq => S.cloudy ac hq hi (e.gleam h eq),
    ac.maps hq hi w S, ?_, ?_⟩⟩
  · intro x a u f hf
    obtain ⟨k,j,t⟩ := w.shift h f hf x
    obtain ⟨g,p⟩ := t.near (S.near ..) (S.near ..)
    let X := (A.gen m).seat x
    have p' : (acFunctor i.rep.h).map g ≫ₐ (S.pair.go u X).hom = (S.pair.go a X).hom ≫ₐ k := by
      change k ≫ₐ (S.pair.go u X).inv = (S.pair.go a X).inv ≫ₐ _ at p
      apply ((S.pair.go a X).inv_isIso.cancel_left).mp
      rw [← raₐ% p, IsoA.inv_hom, Mor.seq_aid, raₐ% IsoA.inv_hom]
    refine ⟨g,fun n l => ?_⟩
    have q := j n l
    simp only [Bridge.grow_eq,Bridge.seq_go,Mor.seq_assoc] at *
    rw [← raₐ% AF.map_seq,p',raₐ% AF.map_seq,q]

  intro x y a H
  obtain ⟨f,k⟩ := e.toWell.realize H
  obtain ⟨g,t⟩ := (S.near x a).trans (w.near h (ac.booth hq hi).iso k)
  change (S.pair.go a _).inv ≫ₐ _ = _ at t
  have u : (acFunctor i.rep.h).map g.hom = (S.pair.go a _).hom ≫ₐ f.hom := by
    rw [← t,raₐ% IsoA.hom_inv]
  exact ⟨g,fun n p => by
    rw [u,AF.map_seq,Mor.seq_assoc,k n p,Bridge.grow_eq,Bridge.grow_eq,Bridge.seq_go]
    simp only [Mor.seq_assoc]⟩

end Acoustic
end OAI.NumberTheory.Langlands.LatticeModifications.Scene
