module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Lantern.Mast

/-! # Dial associated to a shell node -/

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

namespace Lantern

def finger (τ : F.Vec σ) : World.Dial S F σ :=
  Sum.elim (fun _ => 1) τ

def zoom (l : Lantern H) (τ : F.Vec σ) (x : l.lift F) : World.Dial S F σ :=
  fun i => finger τ i * x (l.raw.z (l.e.symm i))

lemma zoom_pow (l : Lantern H) (x : l.raw.R ⟶ F.ring) (τ : F.Vec σ) (i) :
    l.zoom τ x i = finger τ i * (x (l.relay.z (l.e.symm i)) : unitBall F.K) ^ l.relay.q := by
  change _ * (x _ : unitBall F.K) = _
  rw [← l.works.pow_z]
  exact congrArg (finger τ i * ·) (map_pow x.hom _ _)

lemma zoom_left (τ : F.Vec σ) (x : l.lift F) (i) :
    l.zoom τ x (.inl i) = R.ray (l.mastAt x).1 i :=
  (one_mul _).trans (l.mast_left ..).symm

lemma zoom_right (τ : F.Vec σ) (x : l.lift F) (i) :
    l.zoom τ x (.inr i) = τ i * R.ray (Y.vec.app (l.face.point x)) i :=
  congrArg _ (l.mast_vec ..).symm

lemma site_z (still : StillCenter s₀) (i) : l.site (l.raw.z i) = 0 := by
  obtain ⟨i,rfl⟩ := l.e.symm.surjective i
  cases i with
  | inl i =>
    rw [← l.mast_left,l.mast_site]
    exact R.ray_zero _
  | inr i =>
    rw [← l.mast_vec,l.here,funext (still _ (H.sub _ l.endPt))]
    exact R.ray_zero _

lemma zoom_valid (still : StillCenter s₀) {τ : F.Vec σ} (hτ : ∀ i, τ i ≠ 0)
    (x : l.lift F) (h : l.Here x) :
    World.ValidDial τ (l.zoom τ x) := by

  have small (i) : ‖(x (l.raw.z i) : unitBall F.K)‖ < 1 :=
    F.residue_eq_zero.mp ((ConcreteCategory.congr_hom h _).trans (site_z still i))
  have sp i : ‖l.zoom τ x (.inr i)‖ < ‖τ i‖ :=
    (norm_mul_le ..).trans_lt
      (mul_lt_of_lt_one_right (norm_pos_iff.mpr (hτ i)) (small _))
  exact ⟨fun | .inl i => (by simpa [zoom, finger] using small _)
             | .inr i => (sp i).trans_le (τ i).property,sp⟩

end Lantern

namespace Foil

def dial (c : Foil l F) (τ : F.Vec σ) (a : Node d F.K) : World.Dial S F σ :=
  Classical.epsilon fun z => ∃ x, c.Open x ∧ l.relay.sprig x = a ∧ z = l.zoom τ x

variable {c : Foil l F}

lemma Shines.zoom (k : c.Shines) {x} (hx : c.Open x)
    (hr : c.Retains x) (τ : F.Vec σ) :
    c.dial τ (l.relay.sprig x) = l.zoom τ x := by
  obtain ⟨y,hy,e,hy'⟩ :
      ∃ y, c.Open y ∧ l.relay.sprig y = l.relay.sprig x ∧
        c.dial τ (l.relay.sprig x) = l.zoom τ y :=
    Classical.epsilon_spec
      (show ∃ z y, c.Open y ∧ l.relay.sprig y = l.relay.sprig x ∧ z = l.zoom τ y
        from ⟨_,x,hx,rfl,rfl⟩)
  rw [hy']
  have ry : c.deck.Has (l.relay.sprig y) := by rw [e];exact hr
  funext i
  obtain ⟨g,h,b⟩ := k.coord (l.e.symm i)
  rw [l.zoom_pow,l.zoom_pow]
  have q : (y (l.relay.z (l.e.symm i)) : unitBall F.K) = x (l.relay.z (l.e.symm i)) :=
    Subtype.ext (by rw [(b _ hy ry).2,e,(b _ hx hr).2])
  exact congrArg (fun z => Lantern.finger τ i * z ^ l.relay.q) q


lemma Shines.valid (k : c.Shines) (still : StillCenter s₀)
    {τ : F.Vec σ} (hτ : ∀ i, τ i ≠ 0)
    {a : Node d F.K} (ha : c.deck.Has a) : World.ValidDial τ (c.dial τ a) := by
  obtain ⟨x,hx,rfl⟩ := k.lift a ha
  rw [k.zoom hx ha]
  exact Lantern.zoom_valid still hτ x ((l.closes_iff _).mp hx.1)

open Lantern in
lemma Shines.rat (k : c.Shines) (τ : F.Vec σ) (i) :
    ∃ g h : InRoot d F.K, ∀ a, c.deck.Has a →
      h.val a ≠ 0 ∧
        (c.dial τ a i : F.K) = (finger τ i : F.K) * (g.val a / h.val a) ^ l.relay.q := by
  obtain ⟨g,h,b⟩ := k.coord (l.e.symm i)
  refine ⟨g,h,fun a ha => ?_⟩
  obtain ⟨x,hx,rfl⟩ := k.lift a ha
  rw [k.zoom hx ha,l.zoom_pow,← (b _ hx ha).2]
  exact ⟨(b _ hx ha).1,rfl⟩

end Foil
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
