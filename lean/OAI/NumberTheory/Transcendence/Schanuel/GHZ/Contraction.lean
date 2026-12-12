module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Metric

/-!
# GHZ geometry helpers: core, ties and contraction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ

open Figure Circuit Presentation
open scoped unitInterval

variable {ι : Type} {s : Season ι} {X Y : ThermalReg s.thermalScale} [Sound]

section core
variable [HasCellAction] {m : Model s}

namespace Apartment

/-- A centered-cell witness. -/
def Passing {W : Env ι} (X : ThermalReg W.thermalScale) (x : Space W X) : Prop :=
  ∃ y : Cell W X, x = y.point ∧ Balanced (cellO _ _) y

lemma Passing.chord {W : Env ι} {X : ThermalReg W.thermalScale} {x y : Space W X}
    (hx : Passing X x) (hy : Passing X y) (t : I) :
    Passing X (CAT.chord x y t) := by
  obtain ⟨a, rfl, ba⟩ := hx
  obtain ⟨b, rfl, bb⟩ := hy
  refine ⟨_, (Cell.point_chord ..).symm, ?_⟩
  simpa using ba.chord bb t

lemma balanced_run {W : Env ι} {X Y : ThermalReg W.thermalScale} {x : Cell W X}
    (bx : Balanced (cellO _ _) x) (g : X ⇝ Y) :
    Balanced (cellO _ _) (run g x) :=
  (Anchor.run_balanced g).trans (bx.run _)

end Apartment

namespace Core

lemma congr {p p' : Figure s X} (h : Core m p) (eq : p.pt m = p'.pt m) :
    Core m p' := by
  rwa [Core, ← eq]

lemma of_origin {p : Figure s X} (eq : p.pt m = spaceO _ _) : Core m p :=
  ⟨cellO .., eq, .refl _⟩

variable [Frames] [Basic m]

lemma prod {p : Figure s X} {q : Figure s Y} (hp : Core m p) (hq : Core m q) :
    Core m (p.prod q) := by
  obtain ⟨x, hx, bx⟩ := hp
  obtain ⟨y, hy, by'⟩ := hq
  refine ⟨x ⊠ y, Basic.pt_cell_prod hx hy, ?_⟩
  change Balanced (basePt (m.post X ◇ m.post Y)) (x ⊠ y)
  rw [Anchor.base_pair]
  exact bx.pack by'

lemma relabel {p : Figure s X} (hp : Core m p) (e : ∀ i, X i ≃ Y i) :
    Core m (p.relabel e) := by
  obtain ⟨x, hx, bx⟩ := hp
  exact ⟨_, Basic.pt_cell_relabel hx e, Apartment.balanced_run bx _⟩

lemma prod_wing {p : Figure s X} {q : Figure s Y}
    (h : Core m (p.prod q)) (c : ∀ i, Config (Y i)) :
    Core m (p.prod (q.wing c)) := by
  obtain ⟨x, hx, bx⟩ := h
  exact ⟨_, Basic.pt_cell_prod_wing hx c, Apartment.balanced_run bx _⟩

lemma dist_prod_sq {p p' : Figure s X} {q q' : Figure s Y}
    (hp : Core m p) (hp' : Core m p') (hq : Core m q) (hq' : Core m q') :
    dist ((p.prod q).pt m) ((p'.prod q').pt m) ^ 2 =
      dist (p.pt m) (p'.pt m) ^ 2 + dist (q.pt m) (q'.pt m) ^ 2 := by
  obtain ⟨x, hx, bx⟩ := hp
  obtain ⟨x', hx', bx'⟩ := hp'
  obtain ⟨y, hy, -⟩ := hq
  obtain ⟨y', hy', -⟩ := hq'
  rw [Basic.pt_cell_prod hx hy, Basic.pt_cell_prod hx' hy', hx, hx', hy, hy']
  exact (bx.symm.trans bx').sq_pack_left y y'

end Core

end core

variable [Frames] {m n : Model s}

lemma Tie.chart_east (k : Tie m)
    (hX : X.Warm) (c : ∀ i, Config (X i)) {a b u v : ℝ} (ab : a ≤ b) (uv : v ≤ u) :
    (chart hX c a b u v).pt m = (east hX c a b u v).pt m := by
  rw [chart]
  rcases uv.eq_or_lt with h | h
  · subst v
    rw [ite_eq_left le_rfl]
    exact k.tie hX c ab u
  · rw [ite_eq_right h.not_ge]

omit [Frames] in
lemma DistanceContracts.push_eq (h : DistanceContracts m n)
    {p q : Figure s X} (eq : p.pt m = q.pt m) : p.pt n = q.pt n :=
  dist_eq_zero.mp <| le_antisymm ((h p q).trans (by rw [eq, dist_self])) dist_nonneg

lemma DistanceContracts.push_tie (h : DistanceContracts m n) (k : Tie m) :
    Tie n :=
  ⟨fun hX c _ _ ab u => h.push_eq (k.tie hX c ab u)⟩

end OAI.NumberTheory.Transcendence.Schanuel.GHZ
