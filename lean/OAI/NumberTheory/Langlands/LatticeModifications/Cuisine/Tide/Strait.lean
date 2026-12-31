module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sticker

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Stereo


/-- Positive widths paid in the hub colors. The two selected colors need
not have the same index; `x` is a color on the first slot and `y` on the second. -/
structure Strait (t : Twin) where
  x : ℕ
  y : ℕ
  bound : ℝ

namespace Strait

variable {t : Twin} (σ : Strait t)

structure Sound : Prop where
  good : t.Good
  left : (t.x, σ.x) ∈ t.fx
  right : (t.y, σ.y) ∈ t.fy
  nonneg : 0 ≤ σ.bound

def Wide (q : Qty) :=
  t.face.White q ∧ σ.bound < q (t.x, σ.x) ∧ σ.bound < q (t.y, σ.y)

/-- `σ` covers at least the same widths. -/
def Covers (τ : Strait t) :=
  ∀ q, τ.Wide q → σ.Wide q

theorem Covers.refl : σ.Covers σ := fun _ h => h

variable {σ} {τ : Strait t}

lemma Covers.of_le (x : σ.x = τ.x) (y : σ.y = τ.y) (b : σ.bound ≤ τ.bound) :
    σ.Covers τ := fun _ h =>
  ⟨h.1, lt_of_le_of_lt b (x ▸ h.2.1), lt_of_le_of_lt b (y ▸ h.2.2)⟩

lemma Wide.mono {q q' : Qty} (h : σ.Wide q) (l : q ≤ q') (s : t.face.supports q') :
    σ.Wide q' := by
  refine ⟨⟨s, h.1.nonneg.trans l, fun r hr => ?_⟩, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := h.1.positive r hr
    exact ⟨k, lt_of_lt_of_le hk (l _)⟩
  · exact lt_of_lt_of_le h.2.1 (Rat.cast_le.mpr (l _))
  · exact lt_of_lt_of_le h.2.2 (Rat.cast_le.mpr (l _))

lemma Wide.add {q w : Qty} (h : σ.Wide q) (s : t.face.supports w) (n : 0 ≤ w) :
    σ.Wide (q+w) :=
  h.mono (fun _ => le_add_of_nonneg_right (n _)) fun c nc =>
    show q c + w c = 0 by rw [h.1.supports c nc, s c nc, add_zero]

lemma Sound.wide (h : σ.Sound) {q : Qty}
    (s : t.face.supports q) (n : 0 ≤ q)
    (x : σ.bound < q (t.x, σ.x)) (y : σ.bound < q (t.y, σ.y)) : σ.Wide q := by
  refine ⟨⟨s, n, fun r hr => ?_⟩, x, y⟩
  rw [h.good.slots, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl|rfl
  · exact ⟨σ.x, Rat.cast_pos.mp (lt_of_le_of_lt h.nonneg x)⟩
  · exact ⟨σ.y, Rat.cast_pos.mp (lt_of_le_of_lt h.nonneg y)⟩

lemma Sound.exists_wide (h : σ.Sound) : ∃ q, σ.Wide q := by
  obtain ⟨c, hc⟩ := exists_rat_gt σ.bound
  have cp : 0 < c := Rat.cast_pos.mp (lt_of_le_of_lt h.nonneg hc)
  let q : Qty := fun r => if r ∈ t.face then c else 0
  refine ⟨q, h.wide (fun _ hr => ite_eq_right hr) (fun i => ?_) ?_ ?_⟩
  · dsimp [q]; split
    · exact cp.le
    · exact le_rfl
  · have : (t.x, σ.x) ∈ t.face := Finset.mem_union_left _ h.left
    simpa only [q, ite_eq_left this] using hc
  · have : (t.y, σ.y) ∈ t.face := Finset.mem_union_right _ h.right
    simpa only [q, ite_eq_left this] using hc

end Strait

/-- A unary hub. -/
structure Bay (F : Face) where
  hub : Col
  bound : ℝ

namespace Bay

variable {F : Face} (σ : Bay F)

structure Sound : Prop where
  mem : σ.hub ∈ F
  slots : F.slots = {σ.hub.1}
  nonneg : 0 ≤ σ.bound

def Wide (q : Qty) :=
  F.White q ∧ σ.bound < q σ.hub

end Bay

def Strait.left {t} (σ : Strait t) : Bay t.fx := ⟨(t.x, σ.x), σ.bound⟩

def Strait.right {t} (σ : Strait t) : Bay t.fy := ⟨(t.y, σ.y), σ.bound⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
