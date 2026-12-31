module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Crossing
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Foil.Keel
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.Pose

/-! # Anchored polar casting of a foil -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level] {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s₀ : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s₀ d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
open Shape MulOpposite Filter _root_.Topology
open scoped Ultra

variable {l : Lantern H} {t : unitBall F.K}

structure Cast (c : Foil l F) (W : World C σ X) (ct : Y.Activation r C) (b : ℝ) where
  shines : c.Shines
  valid : W.Valid
  still : StillCenter s₀
  shallow : ∀ w ∈ c.deck.Ω, ∀ i, ‖c.t‖ < Real.exp (-w i)
  dim : c.bright ≤ c.dim
  crosses : c.Crosses W ct c.deck.Ω
  arrives (d p w) : ∃! x, Y.Arrived r c.t d p w x
  δ : ℝ
  pos : 0 < δ
  deep : δ ≤ b / 2
  close : ‖ct.t - c.t‖ ≤ Real.exp (-δ)
  stable : c.Stable r c.t δ
  f : C.Framed
  anchored : c.Anchored f
  τ : F.Vec σ
  nz (i) : τ i ≠ 0
  threshold : ℝ
  lt : threshold < b
  p : World.Display C σ X
  polar : W.Polar τ threshold f p


namespace Cast

open Langlands

variable {c : Foil l F} {b q : ℝ} (a : Cast c W ct b)
    {z : World.Dial S F σ} {p' : World.Display C σ X}
    {v : Vec d F.K} {n : Node d F.K}

abbrev dial := c.dial a.τ

def seat (n) := a.p.site (a.dial n)

def nominal (z : World.Dial S F σ) (ℓ : D.Stone) : Ping Y r F :=
  ⟨_,_,_,_,_, (a.arrives ℓ (a.p.frame z).pilot (a.p.vec z)).exists.choose_spec⟩

lemma good (hn : c.deck.Has n) : World.ValidDial a.τ (a.dial n) :=
  a.shines.valid a.still a.nz hn

include a in
lemma tall (hv : InShell c.deck.Ω v) (i) : ‖c.t‖ < ‖v i‖ :=
  (a.shallow _ hv.2 i).trans_eq (exp_heights hv.1 i)

lemma badge (h : World.ValidDial a.τ z) : (a.p.frame z).pilot.badge = l.root.badge := by
  rw [a.polar.frame h,←a.anchored.1]
  obtain ⟨s,hs,_,hz⟩ := World.btn_small (z := z ∘ Sum.inl) (fun i => h.1 _) a.pos
  exact (((Scene.Tune.ofFramed a.f).button_near (.const hs) hz).aligned hs).badge.symm

structure Illuminates (z : World.Dial S F σ) (g : C.Framed) (w : F.Vec σ) : Prop where
  good : World.ValidDial a.τ z
  frame : Pilot.Aligned a.δ (a.p.frame z).pilot g.pilot
  vec (i) : ‖a.p.vec z i - w i‖ ≤ Real.exp (-a.δ)

lemma self (h : World.ValidDial a.τ z) :
    a.Illuminates z (a.p.frame z) (a.p.vec z) :=
  ⟨h,.refl _,fun i => by rw [sub_self,norm_zero]; exact (Real.exp_pos _).le⟩

lemma illum {t} (ht : b ≤ t) (pose : W.Poses a.τ a.p t p') (h : World.ValidDial a.τ z) :
    a.Illuminates z (p'.frame z) (p'.vec z) :=
  have le := a.deep.trans (by gcongr)
  ⟨h,((pose.frame h).aligned (a.pos.trans_le le)).mono le,
    fun i => (pose.vec h i).trans (Real.exp_le_exp.mpr (neg_le_neg le))⟩

variable {a} {g : C.Framed} {w : F.Vec σ}

lemma Illuminates.badge (h : a.Illuminates z g w) : g.pilot.badge = l.root.badge :=
  h.frame.badge.symm.trans (a.badge h.good)

lemma Illuminates.iff (h : a.Illuminates z g w) (hv : InShell c.deck.Ω v)
    (hq : c.bright ≤ q) :
    c.Reads ct ℓ q v g w ↔ c.Entered q (a.nominal z ℓ).x v := by
  let p : Ping Y r F := ⟨_,_,_,_,_,ct.arrived ℓ g w⟩
  have d : Ping.Duet c.t a.δ (a.nominal z ℓ) p :=
    ⟨rfl,by simpa [nominal] using (Real.exp_pos (-a.δ)).le,a.close,h.frame,h.vec⟩

  exact ⟨fun r => a.stable d.symm hq (a.tall hv) r.2,
         fun e => ⟨h.badge,a.stable d hq (a.tall hv) e⟩⟩

variable (a)

lemma hosts (h : World.ValidDial a.τ z) (event : ℓ ∈ l.root.event r)
    (x : l.lift F) :
    l.Hosts (a.nominal z ℓ).x x ↔
    l.raw.Closes x.hom ∧ x l.raw.t = c.t ∧ (∀ i, x (l.raw.w i) = c.wing i) ∧ z = l.zoom a.τ x := by
  rw [l.closes_iff,←l.mast_t,
      ←a.anchored.matches_dial z h _ (a.polar.vec h) a.nz,←a.polar.frame h]
  constructor
  · rintro ⟨hx,e⟩
    rw [e]
    have g := (a.nominal z ℓ).ok
    exact ⟨hx,g.layer.param,g.layer.data,funext g.vec⟩
  rintro ⟨hx,t,m,v⟩
  refine ⟨hx,(a.arrives ..).unique ⟨⟨t,m,?_⟩,congrFun v⟩ (a.nominal z ℓ).ok⟩
  change _ = O.spIncl.app (r.pick (a.p.frame z).pilot.badge.inspector ℓ)
  rw [← Y.map.naturality,l.mast_red x hx,Y.cart.w_app,a.badge h]
  exact congrArg _ (Eq.symm event)

end Cast
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
