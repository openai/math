module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Tile.Retune
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Slider

/-! Traction: a slider drives shifts along all probes. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space

variable {d e f : Type}

def readout (i : e → d) : (d → ℤ) →+ (e → ℤ) where
  toFun p := p ∘ i
  map_zero' := rfl
  map_add' _ _ := rfl

variable [Fintype d] [Fintype e] [Fintype f]

/-- Binary sum of rates (after routing axes). -/
structure SplitRate (i : e → d) (j : f → d) (T : Matrix d d ℤ)
    (A : Matrix e e ℤ) (B : Matrix f f ℤ) : Prop where
  deg_eq (p) : deg T p = deg A (p ∘ i) + deg B (p ∘ j)
  tw (p a) : twist T 0 p a = twist A 0 (p ∘ i) (a ∘ i) + twist B 0 (p ∘ j) (a ∘ j)

variable [Phases] {C D : Ac} [Space C] [Space D] {X Y : C}

structure Traction (t : Tile (d → ℤ) X) (n : ℤ) (T : Matrix d d ℤ)
    (v : Slider d X) : Prop extends v.Fits T where
  retunes (p a b) :
    t.Retunes p (n*twist T 0 p (b-a)) (fun s => v.path p a b (n*s))

namespace Traction

variable {t : Tile (d → ℤ) X} {n : ℤ} {T : Matrix d d ℤ}


lemma map (F : AF C D) (hf : Linear F) {v : Slider d X} (h : Traction t n T v) :
    Traction (t.map F hf) n T (fun a b => F.map (v a b)) where
  retunes p a b := (h.retunes p a b).map F hf
  same := by simp [h.same]
  seq := by simp [← F.map_seq, h.seq]
  line a p b s _ hl := by rw [h.line _ _ _ _ hl, hf.map_smul]

variable [PhaseLaws] [Tensor C] [SpaceTensor C]

lemma pair {i : e → d} {j : f → d} {A B} (hr : SplitRate i j T A B)
    {x : Tile (e → ℤ) X} {y : Tile (f → ℤ) Y} {t}
    (ht : (x.pre (readout i)).Pair (y.pre (readout j)) t)
    {v w} (h : Traction x n A v) (k : Traction y n B w) :
    Traction t n T (fun a b => v (a ∘ i) (b ∘ i) ⊗ₐ w (a ∘ j) (b ∘ j)) where
  same := by simp [h.same, k.same]
  seq := by simp [tMap_seq_tMap, h.seq, k.seq]
  line a p b s l hl := by
    change v _ (along (p ∘ i) _ (s+l)) ⊗ₐ w _ (along (p ∘ j) _ (s+l)) = _
    rw [h.line _ _ _ _ hl, k.line _ _ _ _ hl, smul_tMap, tMap_smul, hr.deg_eq, hr.tw,
      multiplier_mul, mul_inv, mul_smul]
    rfl
  retunes p a b := by
    rw [hr.tw, mul_add]
    exact ht.retunes ((h.retunes _ (a ∘ i) (b ∘ i)).pre _)
      ((k.retunes _ (a ∘ j) (b ∘ j)).pre _)


lemma onRight {y : Tile (d → ℤ) Y} {z} (ht : t.Pair y z)
    {w} (h : Traction y n T w) :
    Traction z n T (fun a b => X ◁ₐ w a b) where
  same := by simp [h.same]
  seq := by simp [tMap_seq_tMap, h.seq]
  line _ _ _ _ _ hl := by rw [h.line _ _ _ _ hl, tMap_smul]
  retunes p a b := by
    simpa only [zero_add,Slider.path] using ht.retunes (Tile.Retunes.aid t p) (h.retunes p a b)

end Traction

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
