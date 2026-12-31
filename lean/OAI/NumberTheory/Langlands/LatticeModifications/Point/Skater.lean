module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Panel

/-!
# Skaters

Stock for far and near banks of a raw request.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Terrain Supply Rates _root_.Filter _root_.Topology EN

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  {D : Dress} {m : Micro}

structure Client (b : Col) (D : Dress) where
  pin : D.price
  col : pin.val.col = b

lemma Client.exists (h : b ∈ D.f) : Nonempty (Client b D) := by
  rw [← D.armory.face] at h
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
  exact ⟨⟨⟨d,hd⟩,rfl⟩⟩

abbrev Dress.shelf (D : Dress) (m : Micro) := D.take.stock Badge.chip m

namespace Client

variable (c : Client b D)

abbrev badge := c.pin.val
abbrev chip := c.badge.chip

lemma width : c.chip.width = (D.W:ℝ) :=
  congrArg (fun x : ℚ => (x:ℝ)) (D.armory.rate _ c.pin.property)

def leaf (k : Fin m.trunc) (v : Bool) : (D.shelf m).Leaf :=
  ⟨c.pin, ⟨(k,v), rfl⟩⟩

def Hires (r : ℕ) (l : (D.shelf m).Leaf) : Prop :=
  l.1 = c.pin ∧ ((D.shelf m).worker l).1.val = r

end Client

/-- Far banks. -/
structure Rink (S : FieldSetup F) (D : Dress) (m : Micro) where
  N : ℕ
  tray : Rates.Tray S.clock (D.shelf m)
  layer : Fin N → Finset (Offset S.n F)
  loss : ℝ
  r : ℝ

structure Rink.Sound (r : Rink S D m) (c : Client b D) (t : Tuner)
    (K : Set (Offset S.n F)) : Prop where
  hires (z) : c.Hires 0 (r.tray.leaf z)
  recut (z) : (r.tray.row z).2.2.val ∈ Set.Icc 0 1
  fits : Rates.Tray.Fits (fun _ : Fin r.N => r.tray)
  mass : (r.N:ℝ) * r.tray.mass ≤ (D.W:ℝ)
  cover (x) : x ∈ K → ∃ y, ∃ z ∈ r.layer y, z⁻¹ * x ∈ S.chart.cube r.r
  sub (y) : (r.layer y : Set _) ⊆ K
  count (y) : ((r.layer y).card:ℝ) ≤ pot m.M 0.0001
  rings {R} (h : Hire (D.shelf m) R) (g : R.Groups) (i) :
    r.tray.Layout h g i → FrostRings h g i t (4*r.r) r.loss

/-- Near banks. -/
structure Spokes (S : FieldSetup F) (D : Dress) (m : Micro) where
  I : Type
  [fin : Fintype I]
  tray : I → Rates.Tray S.clock (D.shelf m)
  loss : I → ℝ

attribute [instance] Spokes.fin

structure Spokes.Sound (s : Spokes S D m) (c : Client b D) (L : ℝ) : Prop where
  hires (j z) : c.Hires 1 ((s.tray j).leaf z)
  fits : Rates.Tray.Fits s.tray
  count : (Fintype.card s.I:ℝ) ≤ L
  mass : ∑ j, (s.tray j).mass ≤ L

/-- A single shot choice. The case without a diagonal uses no near banks. -/
structure Skater (S : FieldSetup F) (f : Face) (D : Dress) (m : Micro) where
  face : D.f ⊆ f
  rink : Rink S D m
  spokes : Spokes S D m
  diag : Option (Offset S.n F)
  center : spokes.I → Offset S.n F
  eq_center (j) : center j ∈ diag

namespace Skater

open scoped Classical

variable (s : Skater S f D m)

abbrev Bank := Fin s.rink.N ⊕ s.spokes.I

def tray : Option s.Bank → Rates.Tray S.clock (D.shelf m)
  | none => 0
  | some (.inl _) => s.rink.tray
  | some (.inr j) => s.spokes.tray j

abbrev proj : Projector S D m := ⟨_, Rates.Tray.hire s.tray, Rates.Tray.groups s.tray⟩

def Far (z : Offset S.n F) : Prop :=
  ∀ g ∈ s.diag, z⁻¹ * g ∉ S.chart.cube (20*m.coldSide)

def panel : s.proj.Panel f where
  face := s.face
  tiles
    | .inl y => (s.rink.layer y).filter s.Far
    | .inr j => {s.center j}
  loss
    | .inl _ => s.rink.loss
    | .inr j => s.spokes.loss j

abbrev request : Request S f (D.shelf m) := .raw s.panel.shot

abbrev left (y : Fin s.rink.N) : s.proj.g.Color := Sum.inl y
abbrev right (j : s.spokes.I) : s.proj.g.Color := Sum.inr j

abbrev layout_left (y) : s.rink.tray.Layout s.proj.hire s.proj.g (some (s.left y)) :=
  Rates.Tray.layout s.tray (some (s.left y))

abbrev layout_right (j) :
    (s.spokes.tray j).Layout s.proj.hire s.proj.g (some (s.right j)) :=
  Rates.Tray.layout s.tray (some (s.right j))

lemma tiles_left (y) : s.panel.tiles (s.left y) = (s.rink.layer y).filter s.Far := rfl
lemma tiles_right (j) : s.panel.tiles (s.right j) = {s.center j} := rfl

lemma tiles_left_sub (y) : s.panel.tiles (s.left y) ⊆ s.rink.layer y := Finset.filter_subset _ _

lemma sum_bank (v : s.proj.g.Color → ℝ) :
    ∑ k, v k = ∑ y, v (s.left y) + ∑ j, v (s.right j) :=
  Fintype.sum_sum_type _

lemma sum_tray (v : Rates.Tray S.clock (D.shelf m) → ℝ) (hv : v 0 = 0) :
    ∑ k, v (s.tray k) = ∑ _ : Fin s.rink.N, v s.rink.tray + ∑ j, v (s.spokes.tray j) := by
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  rw [show v (s.tray none) = 0 from hv, zero_add]
  rfl

structure Sound (c : Client b D) (t : Tuner) (K : Set (Offset S.n F)) (L : ℝ) : Prop where
  far : s.rink.Sound c t K
  near : s.spokes.Sound c L
  diag : ∀ g ∈ s.diag, g ∈ K

private lemma usage_nil {c : Client b D} {k : ℕ} {T : Rates.Tray S.clock (D.shelf m)}
    (h : ∀ z, c.Hires k (T.leaf z)) {l} (hn : ((D.shelf m).worker l).1.val ≠ k)
    (r) : T.usage l r = 0 :=
  by
    unfold Rates.Tray.usage
    refine Finset.sum_eq_zero fun z _ => ite_eq_right fun h' => hn ?_
    rw [← h'.1]
    exact (h z).2

namespace Sound

variable {s} {c : Client b D} {K L} (h : s.Sound c t K L)
include h

lemma sub : s.panel.In K := by
  rintro (y | j) z hz
  · exact h.far.sub _ (s.tiles_left_sub y hz)
  · change z ∈ s.panel.tiles (s.right j) at hz
    rw [tiles_right, Finset.mem_singleton] at hz
    exact hz ▸ h.diag _ (s.eq_center j)

lemma tray_fits : Rates.Tray.Fits s.tray := by
  intro l r
  rw [s.sum_tray (fun t => t.usage l r) (Rates.Tray.usage_zero _ _)]
  by_cases hk : ((D.shelf m).worker l).1.val = 0
  · rw [Finset.sum_eq_zero (f := fun j => (s.spokes.tray j).usage l r) fun j _ =>
        usage_nil (h.near.hires j) (by omega) _, add_zero]
    exact h.far.fits l r
  · rw [usage_nil h.far.hires hk, Finset.sum_const_zero, zero_add]
    exact h.near.fits l r

lemma rawFits (few : (Fintype.card (D.shelf m).Leaf:ℝ) ≤ m.lg^10)
    (mass : D.W + L ≤ Rates.rawCap m) (count : s.rink.N + L ≤ Rates.rawCap m) :
    s.proj.hire.RawFits s.proj.g where
  hire := h.tray_fits.hire
  leaves := few
  total := by
    change (Rates.Tray.reel s.tray).total m ≤ _
    rw [Rates.Tray.reel_total, s.sum_tray _ Rates.Tray.mass_zero,
        Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    exact le_trans (add_le_add h.far.mass h.near.mass) mass
  colors := by
    change (Fintype.card (Fin s.rink.N ⊕ s.spokes.I):ℝ) ≤ _
    rw [Fintype.card_sum,Fintype.card_fin,Nat.cast_add]
    exact le_trans (add_le_add le_rfl h.near.count) count

lemma badge (k) (j : s.proj.g.Part (some k)) : s.proj.badge j.val = c.pin := by
  change (s.proj.hire.leaf j.val).1 = _
  cases k with
  | inl y =>
    rw [(s.layout_left y).leaf j]
    exact (h.far.hires _).1
  | inr i =>
    rw [(s.layout_right i).leaf j]
    exact (h.near.hires _ _).1

lemma col (k) (j : s.proj.g.Part (some k)) : s.proj.col j.val = b := by
  rw [Projector.col, h.badge, c.col]

end Sound
end Skater
end OAI.NumberTheory.Langlands.LatticeModifications.Point
