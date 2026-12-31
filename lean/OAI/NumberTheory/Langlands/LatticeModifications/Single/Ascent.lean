module

public import OAI.NumberTheory.Langlands.LatticeModifications.Single.RecordChange
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GallerySwim
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GalleryWash
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Rally
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Surf
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.PairWide

/-!
# Enlarge palettes or records

Adapted to single chambers from this project's `../../ArithmeticShtukas/Windrose/Air/Broker/Tumble`:
obtain aligned eye changes in each slot via traversing the crossing,
then use asynchronous kernel comparisons on pairs. No rectangular
credit is needed yet.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Single

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open PIT Supply Emission Pair Pair.Illum DG Exchange.Borealis _root_.CategoryTheory
open Cuisine Tide Stereo Filter
open scoped Ac

variable {I : Type} [Serre.Available.{0}]
  {f : Starlight} {U : UFrame I} {Z : Type} [GeneralizedBooleanAlgebra Z]
variable [Db.Law] {e : Spool f U} {S : Stall f U Z}

section
variable {c : Seal.Mode} {F G : Face} {m n : f.records I}
  {σ : Bay F} {τ : Bay G}
  (x : Bare e F m c σ.Wide) (X : Bare e G n c τ.Wide)

lemma present_of_day {s} (d : Daytime f U G n c s) (w : ∀ q, σ.Wide q → τ.Wide q) :
    Present x X := by
  intro i
  have h := w _ i.ok.sel
  obtain ⟨k,a,-⟩ := (d.movie X.finder).wide (a := X.scope) (c := 0) ⟨h.1,h⟩
  exact ⟨k,a.symm⟩

/-- Traverse property, forgetting the chosen crossing's administrative data. -/
private def Over (i : x.Eye) (k : X.Eye) (δ : EyeChange x X i k) :=
  ∃ l : x.O.all.Eye, l.w = i.w ∧
    ∃ α β,
      Slate.Skates F False i.w (x.finder.foot i) (x.finder.foot l) α ∧
      Slate.UpTo G False i.w (x.finder.foot l) (X.finder.foot k) β ∧
      δ = α.trans β

private lemma up_exists [CoreLaw] [Pair.Illum.PanLaw] {p : (f.years I).Buttons} {s}
    (inert : f.W.Inert) (old : Primed U p s F m) (newer : Primed U p s G n)
    (w : ∀ q, σ.Wide q → τ.Wide q)
    (aug : Theme.Records.Augment U F m G n 1)
    (adm : ((f.years I).stage U).Admits c F G n) :
    ∃ r : EyeLift x X ((f.years I).next U c F m G n),
      ∀ {i k δ}, r.keeps i k δ → Over x X i k δ := by
  obtain ⟨_,a⟩ := old.age
  obtain ⟨_,b⟩ := newer.age
  obtain ⟨p,g⟩ := Pair.Illum.PanLaw.entry
    ⟨F,m,G,n,_,_,c,_,_,a,b,aug,adm⟩
  refine ⟨{
    present := present_of_day _ _ (CoreLaw.day inert b c) w
    flick := p.flick
    keeps i k δ := i.w = k.w ∧ Over x X i k δ ∧ p.Wires x.finder X.finder i k δ
    lift := ?_
    width h := h.1
    glow h := Crossing.Handle.glows h.2.2
    enhancement := ⟨p.atRoot,p.sounds,fun h => h.2.2⟩
  }, fun h => h.2.1⟩
  intro i k eq
  obtain ⟨δ,t,h⟩ := g x.finder X.finder i k _ rfl eq.symm
  exact ⟨δ,eq,t,h⟩

end

namespace Stall.Window

variable (h : S.Window)
include h

omit [Db.Law] in
private lemma pool {w} (u : ∀ q, w q → S.σ.Wide q) :
    Tidepool S.t S.r w False :=
  ⟨Switch.mono h.high u id (fun _ _ => id),False.elim⟩

private lemma lap (x : S.X e) (y : S.Y e)
    {a : x.O.Scope} {b : y.O.Scope} (i : a.Eye) (j : b.Eye)
    {w} (eq : i.w+j.w = w) :
    (x.finder.foot i).Pulses (y.finder.foot j) S.t.face w := by
  subst w
  exact ⟨_,_,_,x.focus.mul_wave y.focus h.ready.estate i j i.ok.live j.ok.live⟩

private lemma wash (x : S.X e) (y : S.Y e) (i : x.Eye) (j : y.Eye)
    {w} (eq : i.w+j.w = w) (ω) :
    (f.see U).sub ((S.deal x y).ker i j ω) =
      (x.finder.foot i).pairInk (y.finder.foot j) S.r w ω := by
  subst w
  exact Soak.bare x.finder y.finder h.ready (soaks e.toEcho h.inert h.good)
    i j i.ok.live j.ok.live (Sponge.pair_wide h.sound i.ok.sel j.ok.sel) ω

end Stall.Window

namespace Stall

theorem ascent [CoreLaw] [Pair.Illum.PanLaw]
    (S : Stall f U Z) (F G : Face) (m : f.records I) (r : Recipe U (f.lamp m) Z)
    (l : Petal S.σ.left F) (b : Petal S.σ.right G)
    (aug : Theme.Records.Augment U F m S.t.fx S.m 1)
    (aug' : Theme.Records.Augment U G m S.t.fy S.m 1)
    (adm : ((f.years I).stage U).Admits S.c F S.t.fx S.m)
    (adm' : ((f.years I).stage U).Admits S.c G S.t.fy S.m) :
    let T := (S.cut F G).change m r
    T.Window → S.Window → T.Moves S.m S.r →
    ∀ (x : T.X e) (y : T.Y e) (X : S.X e) (Y : S.Y e),
      Footprint x y X Y
        ((f.years I).next U S.c F m S.t.fx S.m)
        ((f.years I).next U S.c G m S.t.fy S.m)
        (T.deal x y) (S.deal X Y) := by
  intro T h k cross x y X Y
  obtain ⟨p,px⟩ := up_exists x X h.inert h.ready.l k.ready.l l.wide aug adm
  obtain ⟨q,qy⟩ := up_exists y Y h.inert h.ready.r k.ready.r b.wide aug' adm'
  refine ⟨p,q,?_⟩
  intro i v δ j w ε a c
  have eq := congrArg₂ (·+·) (p.width a) (q.width c)
  refine ⟨congrArg S.fee eq,fun ω => ?_⟩
  rw [h.wash x y i j rfl,k.wash X Y v w eq.symm]
  obtain ⟨n,wn,_,_,sx,ux,rfl⟩ := px a
  obtain ⟨o,wo,_,_,sy,uy,rfl⟩ := qy c
  have mid := h.lap x y n o (congrArg₂ (·+·) wn wo)
  have hi := Sponge.pair_wide h.sound i.ok.sel j.ok.sel
  have rise : Rise U T.t.face T.m S.t.face S.m :=
    let leaf := (wings_leaf k.sound l b).whole
    ⟨leaf.sub,leaf.slots,aug.enlarges⟩
  exact (Slate.skateSwivel e.toEcho h.ready (h.pool fun _ => id) hi sx sy
      (h.lap x y i j rfl) mid ω).trans
    (Slate.upSwivel e.toEcho h.ready k.ready rise cross
      (k.pool (wings_wide k.sound l b)) hi sx.stop sy.stop ux uy
      mid (k.lap X Y v w eq.symm) ω)

end Stall
end OAI.NumberTheory.Langlands.LatticeModifications.Single
