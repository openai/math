module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Climb
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Chevron
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import OAI.NumberTheory.Langlands.Euler.Degree

/-!
# Horizontal alignment on a peak slice: coordinates

Pure-aperture vector E, affordable aperture V, average-width H,
with V = E + c•H. Route anchors horizontal price to include the
satellite. Receipt evaluation locus keeps track of the corresponding
net width. Thus price z for the slot has due point z•H−locus.

If H is the average of X and Y, net width may also be split onto
these axes instead, changing label in direction X−Y. Similarly
moving the z width from H to X.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open Lab

structure Azimuth (ι : Type) where
  E : ι → ℝ
  V : ι → ℝ
  H : ι → ℝ
  sat : ℚ

namespace Azimuth

variable {ι : Type} (A : Azimuth ι)

def twoLin {k : Type} [Field k] (x y : ι → k) :
    (Bool → k) →ₗ[k] (ι → k) :=
  (LinearMap.proj false).smulRight x + (LinearMap.proj true).smulRight y

def path : Route Bool ι where
  vec := twoLin A.V A.H
  lin := twoLin (rc A.V) (rc A.H)
  run z := z false • rc A.V + (z true + A.sat) • rc A.H
  move' z w := by
    change (z false + w false) • rc A.V + (z true + w true + _) • rc A.H =
      _ + (w false • rc A.V + w true • rc A.H)
    simp only [add_smul]
    abel
  real x := by
    change _ + _ = rc (x false • A.V + x true • A.H)
    rw [map_add,map_smul,map_smul]
    rfl

lemma hor : Climb.hor A.path = A.H := by
  change (0:ℝ) • A.V + (1:ℝ) • A.H = _
  simp

lemma vert : Climb.vert A.path = A.V := by
  change (1:ℝ) • A.V + (0:ℝ) • A.H = _
  simp

def locus (a b : ℚ) : ι → ℝ :=
  (a:ℝ) • A.E + ((b:ℝ) - A.sat) • A.H

/-- Pull receipt polynomial to aperture and total width. -/
def pull (p : MvPolynomial ι ℂ) : Bivar :=
  Euler.pull ((-↑A.sat : ℂ) • rc A.H) (twoLin (rc A.E) (rc A.H)) p

lemma degree (p) : (A.pull p).totalDegree ≤ p.totalDegree :=
  Euler.totalDegree_pull_le ..

lemma ev_pull (p) (a b : ℚ) :
    ev (A.pull p) a b = MvPolynomial.eval (rc (A.locus a b)) p := by
  rw [ev,pull,Euler.eval_pull]
  refine congrArg (MvPolynomial.eval · p) ?_
  change _ + ((a:ℂ) • rc A.E + (b:ℂ) • rc A.H) = _
  funext i
  simp [locus]
  ring

/-- Splitting `t` of net width onto X. -/
def split (X Y : ι → ℝ) (a b t : ℚ) : ι → ℝ :=
  (a:ℝ) • A.E + (t:ℝ) • X + ((b:ℝ) - A.sat - t) • Y

structure Pair (L : Lab ι) (c : ℝ) (X Y : ι → ℝ) : Prop where
  mid : A.H = (1/2 : ℝ) • (X + Y)
  overhead : A.E = A.V - c • A.H
  vert : L.NN A.V
  left : L.NN X
  right : L.NN Y

lemma price_mem {L : Lab ι} {X : ι → ℝ} (h : L.NN X)
    (u : ι → ℝ) {z : ℂ} (hz : 0 ≤ z.im) :
    z • rc X - rc u ∈ L.ctube := by
  simpa [mem_ctube, im_smul] using h.smul hz

lemma point {K : Key} (h : A.E = A.V - K.C • A.H)
    (a b : ℚ) (z : ℂ) :
    A.path (Chevron.point K a b z) = z • rc A.H - rc (A.locus a b) := by
  change (-↑a:ℂ) • rc A.V + (K.source a b z + A.sat) • rc A.H = _
  funext i
  simp [Key.source,locus,h]
  ring

namespace Pair

variable {A} {X Y : ι → ℝ} {L : Lab ι} {c : ℝ} (p : A.Pair L c X Y)
include p

lemma flip : A.Pair L c Y X :=
  ⟨p.mid.trans (by rw [add_comm]),p.overhead,p.vert,p.right,p.left⟩

lemma ξ : Climb.ξ A.path c = A.E := by
  rw [Climb.ξ, A.vert,A.hor,← p.overhead]

lemma nn : L.NN A.H := p.mid.symm ▸ (p.left.add p.right).smul (by norm_num : (0:ℝ) ≤ 1/2)

lemma safe : A.path.Safe (orthant Bool) L where
  zero := by
    change (0:ℂ) • rc A.V + ((0:ℂ) + A.sat) • rc A.H ∈ L.ctube
    simpa using price_mem p.nn 0 (z := (A.sat:ℂ)) (by simp)
  nn hx := (p.vert.smul (orthant_nn.mp hx false)).add (p.nn.smul (orthant_nn.mp hx true))


lemma shift_split (a b t : ℚ) :
    ∃ r : ℂ, rc (A.split X Y a b t) = rc (A.locus a b) + r • rc (X-Y) := by
  use t - (b - A.sat)/2
  funext i
  simp [split,locus,p.mid]
  ring

lemma shift_price (z : ℂ) {u v : ι → ℝ}
    (h : ∃ r : ℂ, rc v = rc u + r • rc (X-Y)) :
    ∃ r : ℂ, z • rc X - rc v = z • rc A.H - rc u + r • rc (X-Y) := by
  obtain ⟨r,e⟩ := h
  use z/2 - r
  rw [e]
  funext i
  simp [p.mid]
  ring

end Pair
end Azimuth
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
