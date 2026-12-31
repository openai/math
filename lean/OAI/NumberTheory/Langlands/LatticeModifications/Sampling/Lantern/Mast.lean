module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Wick
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonDraft
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.ReadyDesk

/-! # Mast coordinates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Lantern

open Langlands

open Langlands.AG Space Wall _root_.CategoryTheory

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

variable (l : Lantern H) {t : unitBall F.K}

abbrev top := l.root.badge.low O.level

abbrev lift (F : FieldOver R.toGround) := l.face.A ⟶ F.ring

variable {A : R.Alg}

def mastAt (x : l.face.A ⟶ A) : billow l.top A :=
  (billow l.top).map x l.mast

lemma mast_atlas (x : l.face.A ⟶ A) :
    (billowAtlas l.top).app (l.mastAt x) =
      (Y.map ≫ O.base).app (l.face.point x) := by
  rw [mastAt, (billowAtlas l.top).naturality,l.align,← (Y.map ≫ O.base).naturality]
  rfl

lemma mast_site : l.mastAt l.site = billowStart l.top := by
  have := (billow_open l.top).mono
  apply app_injective (billowAtlas l.top)
  rw [mast_atlas,l.here,billow_at]
  rw [comp_app,Y.cart.w_app]
  exact l.root.low.symm


lemma mast_w (x : l.face.A ⟶ A) (i) :
    R.ray ((squall l.top).app (l.mastAt x)) i = x (l.raw.w i) := by
  rw [mastAt,(squall l.top).naturality,R.ray_map]
  rfl

lemma mast_left (x : l.face.A ⟶ A) (i) :
    R.ray (l.mastAt x).1 i = x (l.raw.z (l.e.symm (.inl i))) := by
  simp only [Stem.raw, Equiv.apply_symm_apply]
  exact R.ray_map ..

lemma mast_vec (x : l.face.A ⟶ A) (i) :
    R.ray (Y.vec.app (l.face.point x)) i = x (l.raw.z (l.e.symm (.inr i))) := by
  simp only [Stem.raw, Equiv.apply_symm_apply]
  rw [Face.point,Y.vec.naturality,R.ray_map]
  rfl

lemma mast_t (x : l.face.A ⟶ A) :
    Y.timeSec.eval (l.face.point x) = x l.raw.t :=
  (Y.timeSec.naturality x (show Y.space.map x l.face.x = _ from rfl)).symm

def Here (x : l.lift F) : Prop :=
  x ≫ F.red = l.site

open IsLocalRing in
lemma closes_iff (x : l.lift F) :
    l.raw.Closes x.hom ↔ l.Here x := by
  have e (a : F.ring) : a ∈ maximalIdeal F.ring ↔ F.red a = 0 := by
    have g : a ∈ (primeMap F.red ⊥).asIdeal ↔ F.red a = 0 := Iff.rfl
    rwa [primeMap_red] at g

  constructor
  · intro h
    apply ConcreteCategory.hom_ext
    intro a
    let f := (x ≫ F.red).hom
    let b : l.face.A := a - algebraMap _ _ (l.site a)
    have : l.site.hom b = 0 := by simp [b]
    have z : f b = 0 := (e _).mp (h b this)
    change f a = l.site a
    simpa [b,sub_eq_zero] using z
  · intro h a ha
    rw [e]
    exact (ConcreteCategory.congr_hom h a).trans ha

lemma mast_red (x : l.lift F) (h : l.Here x) :
    Y.space.map F.red (l.face.point x) = Y.spIncl.app l.root.pt := by
  rw [Face.point,← Y.space.map_comp,h]
  exact l.here

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Lantern
