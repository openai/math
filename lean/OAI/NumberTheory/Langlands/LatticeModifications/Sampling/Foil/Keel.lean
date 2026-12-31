module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Zoom
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.BadgePilot
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.ReadyDesk

/-! # Lantern-anchor frames for fixed billow wing -/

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

namespace Foil

variable (c : Foil l F)

def Anchored (f : C.Framed) : Prop :=
  f.pilot.badge = l.root.badge ∧ ∃ y : bill l.top F.ring,
    R.ray ((billReed l.top).app y) = c.wing ∧
    f.pilot.castLow O.level = y.1.1

lemma Shines.anchor (k : c.Shines) (C : Scene S F) : ∃ f : C.Framed, c.Anchored f := by
  obtain ⟨v,hv⟩ := (R.ray_bijective (A := F.ring)).surjective c.wing
  let f := billReed l.top
  let z := billStart l.top
  have e : (R.meadow _).map F.red v = f.app z := by
    rw [show f.app z = _ from squall_start l.top]
    apply R.ray_bijective.1
    funext i
    rw [R.ray_map,hv,R.ray_zero]
    exact F.residue_eq_zero.mpr (k.small i)
  have ho : OpenImm f := bill_open l.top
  have := ho.mono
  obtain ⟨y,hy⟩ := ho.exists_lift_localRing v
    ⟨point z ⊥,by rw [ptMap_point,←e,point_map,primeMap_red]⟩
  have yr : (bill l.top).map F.red y = z :=
    app_injective f (by rw [f.naturality,hy,e])
  obtain ⟨x,hx,g⟩ := Scene.posed C l.root.badge y.1.1
    (congrArg (fun y => y.val.val) yr)
  exact ⟨x,hx,y,by change R.ray (f.app y) = _; rw [hy,hv],g⟩


variable {c} {f : C.Framed}

lemma Anchored.tether {C' : Scene S F} {f' : C'.Framed}
    (h : c.Anchored f) (e : Scene.Tether f f') : c.Anchored f' := by
  rw [Anchored,← e.pilot]
  exact h

lemma Anchored.matches_dial (h : c.Anchored f) {τ : F.Vec σ}
    (z : World.Dial S F σ) (hz : World.ValidDial τ z)
    (v : F.Vec σ) (hv : ∀ i, z (.inr i) = τ i * v i) (nt : ∀ i, τ i ≠ 0)
    (x : l.lift F) :
    ((Y.map ≫ O.base).app (l.face.point x) =
      (f.button (z ∘ Sum.inl)).pilot.castLow O.level ∧
     R.ray (Y.vec.app (l.face.point x)) = v) ↔
    ((∀ i, x (l.raw.w i) = c.wing i) ∧ z = l.zoom τ x) := by
  obtain ⟨_,y,w,g⟩ := h
  obtain ⟨a,ha⟩ := (R.ray_bijective (A := F.ring)).surjective (z ∘ Sum.inl)
  rw [←l.mast_atlas,f.draft (l:=O.level) (z := z ∘ Sum.inl) (fun i => hz.1 _) ha,g]
  change ((billowAtlas l.top).app _ = (billowAtlas l.top).app (a,y) ∧ _) ↔ _
  have := (billow_open l.top).mono
  erw [(app_injective _).eq_iff]

  constructor
  · rintro ⟨e,k⟩
    refine ⟨fun i => ((l.mast_w x i).symm.trans ?_),funext ?_⟩
    · rw [e]
      exact congrFun w i
    rintro (i|i)
    · rw [l.zoom_left,e]
      exact (congrFun ha i).symm
    · rw [l.zoom_right,k,hv]
  rintro ⟨m,rfl⟩
  refine ⟨Prod.ext (R.ray_bijective.1 ?_) ?_, funext fun i => mul_left_cancel₀ (nt i)
    (((l.zoom_right ..).symm).trans (hv i))⟩
  · change _ = R.ray a
    rw [ha]
    exact funext fun i => (l.zoom_left ..).symm
  · have := (bill_open l.top).mono
    apply app_injective (billReed l.top)
    apply R.ray_bijective.1
    change _ = R.ray ((billReed l.top).app y)
    rw [w]
    exact funext fun i => (l.mast_w x i).trans (m i)

end Foil
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
