module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Crate.Digit
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Core.Door

/-!
# Constructing stage skins and labels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open Matrix

namespace Core

open Combinatorics.Langlands

variable {p : ℕ} [Fact p.Prime] (c : Core p)

variable [NormedAlgebra ℚ_[p] c.K] (C : Crate p c.K)
variable {s : Stage} {k k' : ℕ}

def fill (x : Slip c.K s.b k) : (c.house C).Fill s k where
  le := x.le
  put u := C.stencil _ (x.put ((C.stencil k).symm u))
  trim_put u := by
    change trim (I := C.I) _ _ = _
    erw [Crate.trim_stencil, x.back, AddEquiv.apply_symm_apply]
  put_zero := by
    change C.stencil _ (x.put ((C.stencil k).symm 0)) = 0
    rw [map_zero, x.put_zero, map_zero]

theorem fill_carries (x : Slip c.K s.b k) (y : Slip c.K s.b k')
    {M : Matrix (c.house C).Y (c.house C).Y ℤ_[p]} (z : integers c.K) (hz : M = C.σ z) :
    logSize ((c.fill C x).carries (c.fill C y) M) ≤ x.cost y z := by
  subst M
  refine logSize_le_of_injOn (C.stencil s.b).symm ?_ (C.stencil s.b).symm.injective.injOn
  rintro a ⟨ha, u, u', v, v', h⟩
  constructor
  · apply (C.stencil k').injective
    erw [← Crate.trim_stencil, map_zero, AddEquiv.apply_symm_apply]
    exact ha
  · refine ⟨(C.stencil k).symm u, (C.stencil k).symm u',
      (C.stencil k').symm v, (C.stencil k').symm v', (C.stencil s.b).injective ?_⟩
    erw [AddEquiv.apply_symm_apply, map_sub, Crate.stencil_mul, map_sub, map_sub]
    exact h

variable {ε D δ : ℝ}

def hide (d : c.Clear) (hd : s.kx + d.d ≤ s.b) (r : c.Receipt s ε D δ) :
    (c.house C).Skins s ε where
  α := C.blocks c.α
  β := C.blocks d.β
  d := d.d
  low := hd
  coeff := by
    change C.blocks d.β * C.blocks c.α = _
    rw [← map_mul, d.mul, map_pow, map_natCast]
    rfl
  x := c.fill C r.x
  y := c.fill C r.y
  x_small := le_trans (c.fill_carries C _ _ 1 (map_one C.σ).symm) r.x_small
  y_small := le_trans (c.fill_carries C _ _ 1 (map_one C.σ).symm) r.y_small

def Aligned (g h : AbsGal ℚ) : Prop :=
  ∀ j, (p : integers c.K) ∣ c.mark g j - c.mark h j

def low (i j : c.Index) (l : AbsGal ℚ) (hl : c.Aligned (c.bar i * l)⁻¹ (c.bar j)) :
    (c.house C).Low j where
  c := of fun x y => C.blocks (c.post i l) x (j, y)
  close x y := by
    change c.Index × C.I at x
    change C.I at y
    change (p : ℤ_[p]) ∣ C.blocks (c.post i l) x (j, y) -
      (1 : Matrix (c.Index × C.I) (c.Index × C.I) ℤ_[p]) x (j, y)
    rw [← map_one (C.blocks (n := c.Index)), Crate.blocks_apply, Crate.blocks_apply]
    apply C.σ_close
    rw [← mark_bar]
    exact hl _

def helper (i j : c.Index) (g : AbsGal ℚ) (hg : c.Aligned (c.bar i * g) (c.bar j)) :
    (c.house C).Helper j where
  a := (c.house C).row i g
  close x y := by
    change C.I at x
    change c.Index × C.I at y
    change (p : ℤ_[p]) ∣ C.blocks (c.gate g) (i, x) y -
      (1 : Matrix (c.Index × C.I) (c.Index × C.I) ℤ_[p]) (j, x) y
    rw [← map_one (C.blocks (n := c.Index)), Crate.blocks_apply, Crate.blocks_apply]
    apply C.σ_close
    have he : c.mark (c.bar j) y.1 = (1 : c.Mat) j y.1 := by
      simp only [mark_bar, one_apply, eq_comm]
    exact he ▸ hg y.1

variable {i j j' : c.Index} {l g : AbsGal ℚ}

private theorem code (d : c.Clear) (hd : s.kx + d.d ≤ s.b)
    (r : c.Receipt s ε D δ) (hl : c.Aligned (c.bar i * l)⁻¹ (c.bar j)) (g : AbsGal ℚ) :
    (c.house C).row i g * (c.hide C d hd r).α * (c.low C i j l hl).c =
      C.σ (c.coeff (g * l⁻¹)) := by
  refine Matrix.ext fun u v => ?_
  change C.I at u v
  change (C.blocks (c.gate g) * C.blocks c.α * C.blocks (c.post i l)) (i, u) (j, v) = _
  rw [← map_mul, ← map_mul, Crate.blocks_apply, prompt]

variable (d : c.Clear) (hd : s.kx + d.d ≤ s.b) (r : c.Receipt s ε D δ)
  (hl : c.Aligned (c.bar i * l)⁻¹ (c.bar j))

theorem hide_main (h : r.x.cost r.y (c.coeff (g * l⁻¹)) ≤ ε * s.b) :
    (c.hide C d hd r).fitsMain (c.low C i j l hl) ((c.house C).row i g) :=
  (c.fill_carries C r.x r.y _ (c.code C d hd r hl g)).trans h

theorem hide_helper (hg : c.Aligned (c.bar i * g) (c.bar j'))
    (h : r.x.cost r.x (c.coeff (g * l⁻¹)) ≤ ε * s.b) :
    (c.hide C d hd r).fitsHelper (c.low C i j l hl) (c.helper C i j' g hg) :=
  (c.fill_carries C r.x r.x _ (c.code C d hd r hl g)).trans h

end Core

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
