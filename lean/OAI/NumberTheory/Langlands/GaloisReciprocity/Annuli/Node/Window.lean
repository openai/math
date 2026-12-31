module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Tube.Diversity
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle.Cord

/-!
# The image of spanning contour lattices in a two-point jet
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands OAI.NumberTheory.Langlands FF

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Node

open Tube Spindle Pricing Index

variable [Theory] [WittData]
variable {p : ℕ} [Fact p.Prime] {R : Type} [NormedCommRing R] [Algebra (AinfC p) R]
variable [Potable p R]
variable {d : Deck} {k : ℕ} {C : ℝ}

variable (p R d k C) in
/-- The local disc as seen from a spanning annulus `d`. `C` is the total
packing cost. `X` and `Y` are the two parameters before normalization
to `Pair.x`, `Pair.y` on the disc. -/
structure Window where
  center : (1 : ℝ) ∈ d
  pair : Pair p R
  X : Bath p d
  Y : Bath p d
  read : Bath p d →ₐ[AinfC p] R
  bound : ∀ w, ‖read w‖ ≤ B.gauss 1 w
  normX : ‖X‖ ≤ 1
  left : Associated (read X) pair.x
  right : Associated (read Y) pair.y
  regular : IsLeftRegular (X ^ k * Y ^ k)
  inverse : ∀ {e} (l : e ≤ d), (1:ℝ) ∉ e →
    ∃ u, u * pour l (X ^ k) = 1 ∧ ‖u‖ ≤ pRad p (-(k:ℝ))
  reflect : ∀ w, read (X ^ k * Y ^ k) ∣ read w → X ^ k * Y ^ k ∣ w
  lift : ∀ z : R, ‖z‖ ≤ pRad p (C - 2) →
    ∃ w, ‖w‖ ≤ pRad p k ∧ pair.blank k ∣ z - read w
  cost : 0 ≤ C

namespace Window

variable (w : Window p R d k C)

def screen {e} (l : e ≤ d) (X : Plane p (Bath p e)) : Plane p (Bath p d) :=
  (X.map (twist p (pour l (w.X ^ k)))).comap (pour l).toLinearMap

lemma screen_mem {e} (l : e ≤ d) (X : Plane p (Bath p e)) (x) :
    x ∈ w.screen l X ↔ ∃ y ∈ X, pour l (w.X ^ k) * y = pour l x := Iff.rfl

lemma regular_end {e} (l : e ≤ d) (h : (1:ℝ) ∉ e) :
    IsUnit (pour l (w.X ^ k)) := by
  obtain ⟨u, hu, _⟩ := w.inverse l h
  exact ⟨⟨_, u, (mul_comm ..).trans hu, hu⟩, rfl⟩

include w in
lemma center_reg : (1:ℝ) ∈ d.region := by simpa using d.reg w.center

variable {n : ℕ} {t : Taper} {a b : Aim} {v : ℝ} {c : Shade}
variable {l : a.collar t ≤ d} {r : b.collar t ≤ d}

lemma outer {x} (h : x ∈ w.screen l (cord p n t a v c)) :
    pour l x ∈ cord p n t a v c := by
  obtain ⟨y, hy, e⟩ := (w.screen_mem ..).mp h
  rw [←e]
  exact cord.mul ((norm_pour ..).trans ((norm_pow_le ..).trans
    (pow_le_one₀ (norm_nonneg _) w.normX))) hy

lemma inner (no : (1:ℝ) ∉ a.collar t) {x y : Bath p d}
    (hx : ‖x‖ ≤ pRad p k) (hy : pour l y ∈ cord p n t a v c) :
    x * y ∈ w.screen l (cord p n t a v c) := by
  obtain ⟨u, e, hu⟩ := w.inverse l no
  have h : ‖u * pour l x‖ ≤ 1 := by
    refine (norm_mul_le ..).trans ((mul_le_mul hu ((norm_pour ..).trans hx)
      (norm_nonneg _) (pRad_nonneg ..)).trans ?_)
    rw [←pRad_add, neg_add_cancel, pRad_zero]
  rw [screen_mem]
  refine ⟨_, cord.mul h hy, ?_⟩
  rw [map_mul, ←mul_assoc, ←mul_assoc, (mul_comm _ u).trans e, one_mul]

variable (l r n v c) in
def edge : Plane p (Bath p d) :=
  w.screen l (cord p n t a v c) ⊓ w.screen r (cord p n t b 0 c)

variable {f : Shade → ℝ}

lemma upper (lev : t.Levels n a.s b.s v f) {x} (hx : x ∈ w.edge n v c l r) :
    w.read x ∈ drum p (f c - C) := by
  rw [mem_drum]
  refine (w.bound x).trans (le_trans ?_ (pRad_le_pRad.mpr (sub_le_self (f c) w.cost)))
  refine via_dense (dense_load p d)
    ((cord.isOpen.preimage (continuous_pour (p:=p) l)).inter
      (cord.isOpen.preimage (continuous_pour (p:=p) r)))
    (isClosed_le (B.continuous_gauss 1) (continuous_const (y:=pRad p (f c))))
    ?_ (show x ∈ _ from ⟨w.outer hx.1, w.outer hx.2⟩)
  rintro y ⟨hl, hr⟩
  simp only [Set.mem_preimage, pour_load, SetLike.mem_coe, load_mem_cord] at hl hr
  change B.gauss 1 (load d y) ≤ _
  rw [←inv_one (G:=ℝ), gauss_load w.center]
  intro j
  rw [one_mul]
  rcases le_max_iff.mp (sub_le_iff_le_add'.mpr (lev.lower c j)) with g | g
  · exact (hl j).trans (pRad_le_pRad.mpr g)
  · exact (hr j).trans (pRad_le_pRad.mpr (by simpa [tension] using g))

lemma lower (left : (1:ℝ) ∉ a.collar t) (right : (1:ℝ) ∉ b.collar t)
    (lev : t.Levels n a.s b.s v f)
    (l : a.collar t ≤ d) (r : b.collar t ≤ d)
    {x : R} (hx : x ∈ drum p (f c + C)) :
    ∃ y ∈ w.edge n v c l r, w.pair.blank k ∣ x - w.read y := by
  obtain ⟨j, hj⟩ := lev.upper c
  obtain ⟨q, hq, bq⟩ := exists_rat_btwn (show f c + 1 - j < f c + 2 - j by linarith)
  obtain ⟨gl, gr⟩ := max_le_iff.mp ((le_sub_iff_add_le'.mpr hj).trans hq.le)
  let s := load d (orb p j q)
  let t' := load d (orb p (-j) (-q))
  have norm : ‖w.read t'‖ ≤ pRad p (-f c - 2) := by
    refine (w.bound t').trans ?_
    rw [gauss_orb w.center_reg, Int.cast_neg, Rat.cast_neg, pRad_le_pRad]
    linarith
  obtain ⟨u, hu, e⟩ := w.lift (x * w.read t') (by
    refine (norm_mul_le ..).trans ((mul_le_mul (mem_drum.mp hx) norm
      (norm_nonneg _) (pRad_nonneg ..)).trans ?_)
    rw [←pRad_add, pRad_le_pRad]; linarith)
  refine ⟨u * s, ⟨w.inner left hu ?_, w.inner right hu ?_⟩, ?_⟩
  · rw [pour_load, load_mem_cord]
    exact Fine.orb_mem _ _ gl
  · rw [pour_load, load_mem_cord]
    exact Fine.orb_mem _ _ (by simpa [tension] using gr)
  · have eq : t' * s = 1 := by rw [mul_comm, ←map_mul, orb_cancel, map_one]
    have g := dvd_mul_of_dvd_left e (w.read s)
    rwa [sub_mul, mul_assoc, ←map_mul, eq, map_one, mul_one, ←map_mul] at g

variable {I : Type}

variable (l r n v) in
def field (c : I → Shade) := cells fun i => w.edge n v (c i) l r

lemma field_anti : Antitone (w.field n v l r (I:=I)) :=
  fun _ _ h => cells_mono fun i =>
    inf_le_inf (Submodule.comap_mono (Submodule.map_mono (cord.shade (h i))))
      (Submodule.comap_mono (Submodule.map_mono (cord.shade (h i))))

def projected (Z : Plane p (I → Bath p d)) :=
  Z.map (hub w.read) ⊔ Box p (w.pair.blank k)

lemma packed (left : (1:ℝ) ∉ a.collar t) (right : (1:ℝ) ∉ b.collar t)
    (lev : t.Levels n a.s b.s v f) (c : I → Shade) :
    Packed (w.pair.blank k) C (f ∘ c) (w.projected (w.field n v l r c)) := by
  constructor
  · refine sup_le ?_ (cells_mono (fun _ => le_sup_right))
    rintro _ ⟨x, hx, rfl⟩
    exact mem_cells.mpr fun i => Submodule.mem_sup_left
      (w.upper lev (mem_cells.mp hx i))
  · rw [show cells (fun i => filt p _ ((f ∘ c) i + C)) =
        cells (fun i => drum p (R:=R) (f (c i) + C)) ⊔ Box p (w.pair.blank k) by
        rw [Box, Case, ←cells_sup]; rfl]
    apply sup_le _ le_sup_right
    intro x hx
    choose y hy e using fun i => w.lower left right lev l r (mem_cells.mp hx i)
    exact Submodule.mem_sup.mpr ⟨_, ⟨y, mem_cells.mpr hy, rfl⟩, x - hub w.read y,
      mem_case.mpr e, add_sub_cancel ..⟩

lemma assoc_code :
    Associated (w.read (w.X ^ k * w.Y ^ k)) (w.pair.blank k) := by
  rw [map_mul, map_pow, map_pow]
  exact w.left.pow_pow.mul_mul w.right.pow_pow

end Window

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Node
