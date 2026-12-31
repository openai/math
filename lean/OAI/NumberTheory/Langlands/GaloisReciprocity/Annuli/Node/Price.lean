module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Node.Window
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Paint.Reel
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Tube.Bound

/-!
# Transfer through a two-point window
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Langlands OAI.ArithmeticGeometry.Langlands.FF Matrix

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Node

open Tube Spindle Pricing Index

variable [Theory] [WittData]
variable {p : ℕ} [Fact p.Prime] {R : Type} [NormedCommRing R] [Algebra (AinfC p) R]
variable [Potable p R]
variable {d : Deck} {k : ℕ} {C : ℝ}

open Costume Paint

variable {I : Type} [Fintype I] [DecidableEq I]

namespace Window

variable (w : Window p R d k C)

def Certified (F : Matrix I I (Bath p d)) : Prop :=
  ∃ G, F * G = (w.X ^ k * w.Y ^ k) • 1 ∧ G * F = (w.X ^ k * w.Y ^ k) • 1

def site (F : Matrix I I (Bath p d)) : Plane p (I → R) :=
  (wheel p (F.map w.read)).range

variable {F : Matrix I I (Bath p d)}

omit [Fintype I] in
lemma code (a : Bath p d) :
    (a • (1 : Matrix I I (Bath p d))).map w.read = w.read a • 1 := by
  ext i j; by_cases h : i = j <;> simp [one_apply, h]

lemma site_exact (h : w.Certified F) :
    (wheel p F).range = (w.site F).comap (hub w.read) := by
  obtain ⟨G, fg, gf⟩ := h
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_comap, wheel_apply, hub_mulVec]
    exact ⟨_, rfl⟩
  intro x hx
  rw [Submodule.mem_comap] at hx
  obtain ⟨y, hy⟩ := hx
  rw [wheel_apply] at hy
  have e : G *ᵥ x ∈ Box p (w.X ^ k * w.Y ^ k) := by
    refine mem_case.mpr fun i => w.reflect _ ?_
    rw [←hub_apply _ _ i, hub_mulVec, ←hy, mulVec_mulVec, ←Matrix.map_mul,
      gf, code, smul_mulVec, one_mulVec]
    exact ⟨_, rfl⟩
  rw [box_range] at e
  obtain ⟨z, hz⟩ := e
  rw [axle_apply] at hz
  refine ⟨z, ?_⟩
  have e' : (w.X ^ k * w.Y ^ k) • (F *ᵥ z) = (w.X ^ k * w.Y ^ k) • x := by
    rw [←mulVec_smul, hz, mulVec_mulVec, fg, smul_mulVec, one_mulVec]
  exact funext fun i => w.regular (congrFun e' i)

def Clears {e} (F : Matrix I I (Bath p d)) (l : e ≤ d) (M : Change I (Bath p e)) : Prop :=
  F.map (pour l) = pour l (w.X ^ k) • M⁻¹.val

variable {n : ℕ} {t : Taper} {a b : Aim} {v : ℝ} {c : I → Shade}
variable {l : a.collar t ≤ d} {r : b.collar t ≤ d}
variable {M : Change I (Bath p (a.collar t))} {P : Change I (Bath p (b.collar t))}

lemma edge_clear (h : w.Clears F l M) (g : (1:ℝ) ∉ a.collar t) (x) :
    (∀ i, (F *ᵥ x) i ∈ w.screen l (cord p n t a v (c i))) ↔
      hub (pour l) x ∈ turned n v c M := by
  rw [turned, mem_roll, mem_canvas]
  apply forall_congr'
  intro i
  rw [w.screen_mem, ←hub_apply _ _ i, hub_mulVec, h, smul_mulVec]
  constructor
  · rintro ⟨y, hy, e⟩
    exact (w.regular_end l g).isRegular.1 e ▸ hy
  · exact fun hx => ⟨_, hx, rfl⟩

lemma opened (u : Leap p t a b) (h : w.Clears F l M) (g : w.Clears F r P) :
    bridge l r (turned n v c M) (turned n 0 c P) =
      (w.field n v l r c).comap (wheel p F) := by
  ext x; rw [Submodule.mem_comap, wheel_apply, field, mem_cells]
  simp only [edge, Submodule.mem_inf, forall_and]
  rw [w.edge_clear h u.calm_left.2, w.edge_clear g u.calm_right.2]
  rfl

omit [Fintype I] [DecidableEq I] in
lemma hot : w.field n v l r (fun _ => 2) ≤ w.field n v l r c :=
  w.field_anti fun i => Nat.le_of_lt_succ (c i).isLt

lemma fee [Laws] (u : Leap p t a b) (h : w.Clears F l M) (g : w.Clears F r P)
    (m : Safe M) (z : Safe P) (cert : w.Certified F)
    (blank : Box p (w.pair.blank k) ≤ w.site F) :
    let X := w.field n v l r c
    let Y := w.field n v l r (fun _ : I => 2)
    spanFee n v c M P l r =
      toll (w.projected X) (w.projected Y) (w.site F) +
        toll X Y ((Box p (w.pair.blank k)).comap (hub w.read)) := by
  intro X Y
  rw [spanFee, ←roll_lining m, ←roll_lining z, w.opened u h g]
  change gap (X.comap _) (bridge _ _ (turned _ _ _ _) (turned _ _ _ _)) = _
  rw [w.opened u h g]
  change gap (X.comap _) (Y.comap _) = _
  rw [←gap.projection, Submodule.map_comap_eq, inf_comm, ←toll_gap, w.site_exact cert, toll,
    gap.jet (hub w.read) w.hot blank]
  rfl

lemma certified_base : w.Certified (I:=I) (w.X ^ k • 1) := by
  refine ⟨w.Y ^ k • 1, ?_, ?_⟩ <;> rw [smul_mul_assoc, one_mul, smul_smul]
  rw [mul_comm]

lemma clears_base {e} (l : e ≤ d) : w.Clears (I:=I) (w.X ^ k • 1) l 1 := by
  ext i j
  by_cases h : i = j <;> simp [one_apply, h]

lemma site_base : w.site (I:=I) (w.X ^ k • 1) = Box p (w.pair.x ^ k) := by
  have e : Box p (I:=I) (w.read (w.X ^ k)) = Box p (w.pair.x ^ k) := by
    rw [map_pow]; exact case_assoc (fun _ => w.left.pow_pow)
  rw [site, code, ←e, box_range]
  congr 1
  apply LinearMap.ext
  intro x
  rw [wheel_apply, smul_mulVec, one_mulVec, axle_apply]

lemma blank_base : Box p (w.pair.blank k) ≤ w.site (I:=I) (w.X ^ k • 1) := by
  rw [site_base]
  exact case_mono fun _ => dvd_mul_right _ _

theorem pay [Laws] [Digit.API] {T : Tariff} {B offset x : ℝ}
    (w : Window p R d T.k C)
    (u : Leap p t a b) (h : w.Clears F l M) (g : w.Clears F r P)
    (m : Safe M) (z : Safe P) (cert : w.Certified F)
    (pat : Pattern w.pair T c B (w.site F))
    (ok : Ready T c (C + B) offset)
    (large : offset + 2 * (C + B) ≤ t.D)
    (depth : min x (3 * t.D) ≤ w.pair.t + offset) :
    Studio.Swap t c a.s b.s (echo n c M) (echo n c P) (T.charge t.D x) := by
  apply swap_fee l r m z (T.charge_nonneg ..)
  intro v
  have lr := u.low.trans u.high
  have ab : a.s < b.s := (a.center t.toApron).2.trans_lt (lr.trans_le (b.center _).1)
  obtain ⟨f, lev⟩ := t.levels n a.pos.le ab u.low.le u.high.le v

  let L : Temper := ⟨f, t.D, lev.mono, lev.close⟩
  rw [w.fee u h g m z cert pat.blank,
    w.fee u (w.clears_base _) (w.clears_base _) Safe.one Safe.one w.certified_base w.blank_base,
    w.site_base]
  refine (add_le_add ?_ le_rfl).trans (add_right_comm _ _ _).le
  exact Tube.bound (L:=L) ok (sup_le_sup (Submodule.map_mono w.hot) le_rfl)
    (w.packed u.calm_left.2 u.calm_right.2 lev c)
    (w.packed u.calm_left.2 u.calm_right.2 lev (fun _ => 2))
    pat large depth

end Window

variable (R) in
def Spun (r : Reel p I) (c : I → Shade) (T : Tariff) (C B offset : ℝ)
    (j : Stroke p) : Prop :=
  ∀ d : Deck, Inside p d → (1:ℝ) ∈ d →
  ∀ y, Contact j y →
    ∃ (w : Window p R d T.k C) (F : Matrix I I (Bath p d)),
      w.Certified F ∧ Pattern w.pair T c B (w.site F) ∧
      (∀ e (l : e ≤ d), Calm p e → w.Clears F l (r.spin e j)) ∧
      y + 1 ≤ w.pair.t + offset

theorem priced [Laws] [Digit.API] {T : Tariff} {c : I → Shade}
    {r : Reel p I} {B offset : ℝ}
    (ok : Ready T c (C + B) offset)
    (spin : ∀ᶠ j in germ p, Spun R r c T C B offset j)
    (solid : ∀ᶠ j in germ p, r.Solid j) : r.Priced c T := by
  refine ⟨offset + 2 * (C + B), ?_⟩
  filter_upwards [spin, solid] with j h s
  intro n t large a b u x _ contact
  let e := a.collar t
  let f := b.collar t
  have lr : e.hi < f.lo := u.low.trans u.high
  let d : Deck := ⟨e.lo, f.hi, e.pos, e.le.trans (lr.le.trans f.le)⟩
  have l : e ≤ d := e.le_of le_rfl (lr.le.trans f.le)
  have r : f ≤ d := f.le_of (e.le.trans lr.le) le_rfl
  obtain ⟨w, F, cert, pat, clear, depth⟩ :=
    h d ⟨u.left.1, u.right.2⟩ ⟨e.le.trans u.low.le, u.high.le.trans f.le⟩ _ contact
  apply w.pay (l:=l) (r:=r) u (clear _ _ u.calm_left) (clear _ _ u.calm_right)
    (s.safe u.calm_left) (s.safe u.calm_right) cert pat ok large
  refine le_trans ?_ depth
  rw [←min_add_add_right, sub_add_cancel, min_comm x]
  exact min_le_min (by linarith [t.large]) le_rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Node
