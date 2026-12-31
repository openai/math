module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Alto
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.CladActor
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.GermActor

/-! # Acting on a realization -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall UFrame Filter _root_.CategoryTheory
open scoped Ultra Pallet

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {I : Type} {U : UFrame I} (T : TwoStage F U)

attribute [local instance] perfAO
open Shape

variable [UltraCharted R.k] (v : Charted Y.space)
    {P : Y.Spar} {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone}
include v

lemma washes_act {z : RootPt Y.special T.AO} {x y : I → Y.space F.ring}
    (u : S.Actor O.level (PowAlg I F.ring))
    (link : ∀ᶠ i in U.f, P.Connects (x i) (y i) (Actor.map (proj _ i) u))
    (wash : T.Wash (Y.spIncl.app z.pt) x)
    {a h} (e : Actor.map (U.ult _ ≫ T.vO) u = Actor.lower le_top a) :
    T.Wash (Y.spIncl.app (z.act a h).pt) y := by
  obtain ⟨_,w₀,_⟩ := link.exists
  have : Nonempty (P.space F.ring) := ⟨w₀⟩
  obtain ⟨s,m,c⟩ := eventually_iff_exists_mem.mp link
  unfold Deck.Spar.Connects at c
  choose! w good using c
  obtain ⟨_,w',rfl,k⟩ := (P.charted.repExact U F.ball_vClosed).realize w
  let q := P.space.map (U.ult _ ≫ T.vO) w'
  have ws : T.Wash q w := ⟨_,⟨w',rfl,k⟩,(P.space.map_comp ..).symm⟩
  have src := ((ws.app P.src).congr ((eventually_mem_set.mpr m).mono fun _ i => (good _ i).1)).unique wash
    (v.repExact U F.ball_vClosed)
  have act : P.actor q = Actor.lower le_top a := by
    rw [show q = _ from rfl, P.natural,←e]
    apply actor_germ
    filter_upwards [m,k] with i mi ki
    rw [←P.natural,ki]
    exact (good _ mi).2.2
  have hy : P.Connects (Y.spIncl.app z.pt) (P.tgt.app q) (Actor.lower le_top a) :=
    ⟨q,src,rfl,act⟩
  obtain ⟨_,tgt⟩ := hy.arr
  rw [show Y.spIncl.app (z.act a h).pt = _ from tgt]
  exact (ws.app P.tgt).congr ((eventually_mem_set.mpr m).mono fun _ i => (good _ i).2.1)

lemma washes_fixed {z : RootPt Y.special T.AO} {x y : I → Y.space F.ring}
    (wash : T.Wash (Y.spIncl.app z.pt) x)
    (link : ∀ᶠ i in U.f, P.Connects (x i) (y i) 1) :
    T.Wash (Y.spIncl.app z.pt) y := by
  rw [← z.act_one]
  exact washes_act T v (P := P) 1 (by simpa) wash (by simp)

open MulOpposite

lemma Hummed.act (hw : W.Valid) (hc : W.Compatible ct P)
    {x j z} (hy : Hummed ct W ℓ T x j z)
    {a : S.Actor ⊤ T.AO} (h : a.Fits 0) :
    Hummed ct W ℓ T x j (z.act a h) := by
  obtain ⟨p,rfl⟩ := Twist.exists_twist (ct := ct) T h
  obtain ⟨f,w,clad,has,washes⟩ := hy
  choose w' has' using fun i => hw.reframe (has i) (p.act f i)
    (funext fun _ => Tags.Framed.string_act ..)
  refine ⟨_,_,p.clad T clad,has',washes_act T v (P := P)
    (Actor.lower le_top p.a) (.of_forall fun i => ?_) washes (Actor.lower_map ..).symm⟩
  rw [←Actor.lower_map]
  exact hc _ (has i) (has' i) (p.part_fit i) rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
