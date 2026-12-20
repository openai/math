module

public import OAI.NumberTheory.RankCircuits.Freeze.Query
public import OAI.NumberTheory.RankCircuits.Freeze.Cut
public import OAI.NumberTheory.RankCircuits.Spectral.Separate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square Harp Spectral
open scoped Surf

variable {E : Env}

private theorem split_axis {T : Theta} {f g : Z → ℂ} {z w : Z}
    (hf : T.Sec 2 z f) (hg : T.Sec 2 w g) {a b : ℤ} {x y : Z}
    (h : a • x + b • y = 0) :
    T.Sec (a^2*2 + b^2*2) (a • z + b • w)
      (fun t => f (a • t + x) * g (b • t + y)) := by
  have h' : a • ((2:ℤ) • x) + b • ((2:ℤ) • y) = 0 := by
    rw [smul_comm a, smul_comm b, ← smul_add, h, smul_zero]
  refine ((((hf.translate x).pull a).mul ((hg.translate y).pull b)).adjust rfl ?_).congr ?_
  · rw [smul_add,smul_add,add_add_add_comm,h',add_zero]
  · intro t
    rw [mul_mul_mul_comm,phase.zsmul_right,phase.zsmul_right,←phase.zsmul_left,
        ←phase.zsmul_left, ←phase.add_left, h', phase.zero_left, mul_one]

def tiltDeg (p : ℕ) := p^2+1

private theorem split_series {T : Theta} {I : Type*} [Finite I] (p : ℕ)
    (x y : I → Z) (z : Z) :
    Below (series T 2 z (fun i => p • x i + y i))
      (series T (2 * tiltDeg p) (p • z) x * series T (2 * tiltDeg p) z y) := by
  obtain ⟨g,hg,n⟩ := exists_nonzero T le_rfl 0 (fun i => -x i + p • y i)
  refine ⟨_,n,fun u hu => ?_⟩
  rw [mul_comm _ u]
  obtain ⟨f,hf,rfl⟩ := mem_series.mp hu
  refine separate_two (F := fun s t => f (p • s + t) * g (-s + p • t)) ?_ ?_ x y
  · intro t
    refine ((split_axis hf hg (a := p) (x := t) (b := -1) (y := p • t) (by simp)).adjust
      (by unfold tiltDeg; push_cast; ring) (by simp)).congr ?_
    intro s; simp
  · intro s
    refine ((split_axis hf hg (a := 1) (x := p • s) (b := p) (y := -s) (by simp)).adjust
      (by unfold tiltDeg; push_cast; ring) (by simp)).congr ?_
    intro t; simp [add_comm]

open Keys

private theorem tilt_cuts {j : Job E} (p : ℕ) (x y : Board j → Grid j.d)
    (a t : Test j) :
    ∃ b : Bool, Cuts (tiltDeg p) (a.read ∘ x) ((basic j b).read ∘ x)
      ((basic j false).read ∘ y) ((basic j true).read ∘ y)
      (t.read ∘ (p • x + y)) 1 := by
  obtain ⟨b,h⟩ : ∃ b, pr (basic j b).label ≠ pr a.label := by
    by_contra! r; exact basic_label_ne j ((r true).trans (r false).symm)
  refine ⟨b,?_⟩
  rw [Cuts,div_one]
  let lift (u : Board j → Grid j.d) i := (u i).val.up
  have m (a : Test j) (z : Board j → Grid j.d) := a.reads z (lift z) (fun _ => pr_up _)
  have k (i) : pr (p • lift x i + lift y i) = (p • x + y) i := by
    rw [map_add,map_nsmul]; unfold lift; rw [pr_up,pr_up]; rfl
  refine ((t.reads _ _ k).below.trans (split_series ..)).trans ?_
  exact ((m a x).cover (m _ _) h le_rfl).mul ((m _ y).cover (m _ _) (basic_label_ne j) le_rfl)

theorem tilt_cut (p : ℕ) (x y : SensorDial E) (a t : Pick E) :
    ∃ b, Cut (tiltDeg p) (query x a) (query x (basicPick E b))
      (query y (basicPick E (std false))) (query y (basicPick E (std true)))
      (query (std p • x + y) t) 1 := by
  standardize; exact tilt_cuts ..

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
