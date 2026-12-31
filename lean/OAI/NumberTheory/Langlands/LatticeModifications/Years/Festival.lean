module

public import OAI.NumberTheory.Langlands.LatticeModifications.Years.SaleAPI.Sale
import OAI.NumberTheory.Langlands.LatticeModifications.Years.Purse
import OAI.NumberTheory.Langlands.LatticeModifications.Years.Contract

/-!
# Licensing the counter
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Years

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter Crystal Glass
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  [U.CI]
variable {X : Role U r} {b : Audio f C P v} {N : Stand r.v Z}

open Lucent

variable {E : Era r.v Z J} {V : UFrame J} {ω : ℝ} {T : BoxTent S} {t : Tuning}

namespace Funded

variable (D : Funded T b r)

include D

private lemma score [PriceAPI.{u}] (x : Trip T X P E V ω) :
    Nonempty (X.Scorecard b E V ω) := by
  have m := D.money x
  obtain ⟨chart,clear,binds⟩ := PriceAPI.era x.frame.dirs (fun _ => (X.factor_pos _).le) m
  exact ⟨⟨x.good.mono fun _ h c => (h c).2.1,
    m.admits.mono fun _ h c => (h c).tidy,chart,clear,binds⟩⟩

omit D [U.CI] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  [∀ i, StarTensor (C i)] in
private lemma echo {A} {ha : r.Valid U A}
    (x : (Role.plain ha).Scorecard b E V ω) (z) :
    x.estate.Matches z ((b.counter r).rectangles E z A (b.valid r ha)) :=
  Eventually.of_forall fun j c t _ h =>
    (b.rectangles r ha E z j c t h).trans (by rw [mul_smul]; rfl)

private lemma couple {A B G} {a : r.Valid U A} {c : r.Valid U B} {g : r.Valid U G}
    (x : (Role.plain a).Scorecard b E V ω) (y : (Role.plain c).Scorecard b E V ω)
    (w : (Role.plain g).Scorecard b E V ω)
    (ef : E.Framed V ω) (h : CatWords A B G) :
    x.estate.Couple y.estate w.estate ((b.counter r).split h) := by
  filter_upwards [x.stalls,y.stalls,w.stalls,ef.common] with j x y w e c z hz u v

  have gz : E.R j • z ∈ wing ((E.batch j).stand c).cone := by
    rw [e c]
    exact ef.dirs.wing_smul (E.R_pos j) hz
  exact b.accord r h (D.mint (x c)).rich (D.mint (y c)).rich (D.mint (w c)).rich gz 0 u v

private lemma license [PriceAPI.{u}] [LampAPI.{u}] (frame : FrameVow r b t) :
    (b.counter r).License P T t where
  valid := b.valid r
  upper h _ _ good staff :=
    have s : (Role.plain h).Stall _ := ⟨fun e => (e rfl).elim,good,staff⟩
    (D.opened s).upper (D.mint s).toReady
  sells {Z J} E {B n V ω z} shelter ef tend hz := by
    let score (A) (e : E.Eligible r U V B P A) : (Role.plain e.valid).Scorecard b E V ω :=
      (D.score ⟨B,n,shelter,ef,e,rfl⟩).some
    obtain ⟨Q,bank⟩ := frame E ef tend hz
    obtain ⟨L⟩ : Nonempty (Lamp C V E.depot v E.cone Tint z Q) :=
      LampAPI.openLamp ef.dirs hz
    exact ⟨{
      window := fun A a => L.window (score A a).estate
      density := fun A a => L.density (score A a).estate
      welcome := fun A a _ => L.welcome (echo (score A a) z)
      pair := fun a b c h =>
        L.pair (D.couple (score _ a) (score _ b) (score _ c) ef h)
      bank := fun a b c h f s t ht =>
        L.bank (fun i => D.couple (score _ (a i)) (score _ (b i)) (score _ c) ef (h i))

          (bank (fun i => score _ (a i)) (fun i => score _ (b i)) (score _ c) h f (.inl s) t ht)
      light := L.light
      photos := fun A a => L.photos (score A a).estate
      snap := fun a b c h f =>
        L.snap (D.couple (score _ a) (score _ b) (score _ c) ef h)
          (bank (fun _ : Unit => score _ a) (fun _ => score _ b) (score _ c)
            (fun _ => h) (fun _ => f) (.inr inferInstance))
    }⟩

end Funded

private lemma grant [PriceAPI.{u}] (opal : Fleet.Opal.{u} f l) (rights : Rights T b l)
    (thick : v.Thick) (m : Forecast r b) (ear : Ear r b) (cal : Calibrator r b) :
    Nonempty (Funded T b r) := by
  obtain ⟨G⟩ := Backbeat.nonempty thick
  have q : Contract r b G :=
    ⟨m, cal, fun s d k e => beat m G s d k e opal fun t => ear t k⟩
  exact ⟨⟨⟨m,q.opened,rights,thick⟩,G,q.admits⟩⟩

omit [GenericKit] [VelocityKit] [Serre.Available] in
public lemma sale [PriceAPI.{u}] [LampAPI.{u}] : SaleAPI.{u} where
  sells o g h m e c := (grant o g h m e c).some.license

end OAI.NumberTheory.Langlands.LatticeModifications.Years
