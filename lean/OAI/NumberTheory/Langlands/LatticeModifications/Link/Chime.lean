module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Gate

/-!
# Chimes on the weighted projective bundle

Compute the effect of a knot discount on the larger space. Vertex
biases here are readings of sections (`bell` = their readings in
depth units, allowed truncated from above), shifted for the default
vertex. Whenever a knot discount is active, all vertex biases are
close; in particular projective regularity forces the default
coordinate to be a unit, with each of the others small but nonzero.

Compare to the gated discount on a pair of strings. When the default
coordinate is a unit, if the other coordinates multiply direction
vectors to give the string differences, we may choose the bells to be
the measured depths of those differences. Then the two discounts agree.
And where they are positive, there is a linear formula for the apex
difference in terms of the measured depths (used for charge comparison).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link
open Insertion

/-- Weighted projective reading. -/
structure Chime (A I : Type*) where
  bell : Option A → ℝ
  x : Option A → I → ℝ

variable {J C A I : Type*} [Fintype A]
  (P : Dialect J C A I)

def Dialect.translate (z : A → ℝ) :=
  P.σ * P.j * (P.a * ∑ i, z i)

namespace Chime

variable (c : Chime A I)

structure Regular : Prop where
  nonneg (v) : 0 ≤ c.bell v
  unit : ∃ v, c.bell v = 0

def tune (v : Option A) :=
  P.j * (c.bell v - v.elim 0 (fun _ => P.D))

def z (i : A) := c.bell (some i) - P.D

variable [LinearOrder J] [LinearOrder C] [Fintype J] [Fintype C]

def grid := P.grid (c.tune P) c.x


variable [Nonempty C]

def apex (k : Knot J C P.d) :=
  ∑ j ∈ k.keep, (c.grid P).bid j

def discount (k : Knot J C P.d) :=
  max 0 (P.κ - (c.grid P).penalty k.colors)

lemma discount_nonneg (k) : 0 ≤ c.discount P k := le_max_left ..

def AtRing := c.bell none = 0 ∧ ∀ i, c.z P i ∈ Set.Icc (-1) 1

variable {P} {c} [Fintype I] [LinearOrder I] {Node : Type*}
  {F : Forest I Node} {K : ℝ} {ready : Node → I → Prop}

namespace Regular
variable (f : P.Fit) (g : c.Regular)
include f g

omit [Fintype I] in
/-- Near-winning vertices have low/true readings. -/
lemma low (test : P.Test F K c.x ready)
    {v i j} (h : P.label.symm (v,i) ∈ (c.grid P).close P.τ j) :
    c.bell v ≤ P.D + 1 := by
  obtain ⟨w,hw⟩ := g.unit
  obtain ⟨k,hk⟩ := test.forest.unit w
  have hlow : c.tune P v ≤ c.tune P w + P.j := by
    linarith only [test.small.of_close (b := c.tune P) (x := c.x) h w k,
      test.forest.values v i, f.thresholds v i, hk,
      test.forest.hier.large w k, test.forest.hier.nonneg]
  rw [tune,tune,hw,← mul_add_one] at hlow
  have := le_of_mul_le_mul_left hlow P.pos
  cases v <;> cases w <;> simp only [Option.elim_none,Option.elim_some] at this <;>
    linarith only [this,f.depth]


variable [Nonempty J] [Nonempty I]

lemma ring (test : P.Test F K c.x ready) (hit : P.Hit (c.tune P) c.x) :
    c.AtRing P := by
  have b (v w : Option A) : c.tune P v ≤ c.tune P w + P.j :=
    let ⟨i, hi⟩ := test.bias hit v
    (hi w).trans (add_le_add le_rfl (f.thresholds ..))
  have lo (i) : c.bell none ≤ c.z P i + 1 := by
    have h := b none (some i)
    rw [tune,tune,Option.elim_none,sub_zero, ← mul_add_one] at h
    exact le_of_mul_le_mul_left h P.pos
  have zero : c.bell none = 0 := by
    obtain ⟨w,hw⟩ := g.unit
    cases w with
    | none => exact hw
    | some i =>
        have l := lo i
        rw [z,hw] at l
        exfalso
        linarith only [l,f.depth,g.nonneg none]
  refine ⟨zero,fun i => ⟨by linarith only [lo i,zero],?_⟩⟩
  have h := b (some i) none
  rw [tune,tune,zero,Option.elim_none,sub_zero,← mul_add_one,zero_add] at h
  exact le_of_mul_le_mul_left h P.pos

omit g [Nonempty J] in
lemma hit (test : P.Test F K c.x ready) (k : Knot J C P.d)
    (h : 0 < c.discount P k) :
    P.Hit (c.tune P) c.x := by
  rw [discount, lt_max_iff, or_iff_right (lt_irrefl _)] at h
  have e := (test.regular _).detect f.dim k.chamber

    ((mul_le_mul_of_nonneg_right
       (show (c.grid P).penalty k.colors ≤ 2*P.κ by linarith only [h,f.κ]) (by positivity)).trans
       f.room)
  exact show Chamber _ ((c.grid P).close P.τ) from e ▸ k.chamber

end Regular

variable (P) (c)

/-- Pair of cost readings over common coordinates. -/
structure Harmonizes (s : Speech A I) : Prop where
  zero : c.bell none = 0
  z : c.z P = s.z
  x : c.x = s.x

namespace Harmonizes

variable {P} {c} {s : Speech A I} (h : c.Harmonizes P s)
include h

omit [Fintype I] [LinearOrder I] in
section

omit [Nonempty C] in
lemma cost (j : J) (a : C) :
    (s.grid P).cost j a = (c.grid P).cost j a + P.translate s.z := by
  obtain ⟨⟨v,i⟩,rfl⟩ := P.label.symm.surjective a
  rw [Speech.grid,grid,Canvas.cost_label,Canvas.cost_label,h.x]
  have b : c.tune P v = P.j * Simplex.read s.z v := by
    rw [← h.z]
    cases v with
    | none => rw [tune,h.zero,Option.elim_none,sub_zero]; rfl
    | some => rfl
  rw [b, Simplex.bias,Dialect.translate]
  ring


lemma bid (j : J) :
    (s.grid P).bid j = (c.grid P).bid j + P.translate s.z := by
  apply le_antisymm
  · obtain ⟨a,ha⟩ := (c.grid P).best j
    rw [← ha,← h.cost]
    exact Grid.bid_le ..
  · obtain ⟨a,ha⟩ := (s.grid P).best j
    rw [← ha,h.cost]
    exact add_le_add (Grid.bid_le ..) le_rfl

lemma penalty (k : Knot J C P.d) :
    (s.grid P).penalty k.colors = (c.grid P).penalty k.colors := by
  simp only [Grid.penalty,h.cost,h.bid,add_sub_add_right_eq_sub]

omit h in
private lemma formula (a b : ℝ) : a - min a b = max 0 (a-b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,sub_self,max_eq_left (sub_nonpos.mpr h)]
  · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]

lemma damp (k : Knot J C P.d) :
    (s.tip P k).apex - (s.tip P k).shallow ∈ Set.Icc 0 (c.discount P k) := by
  simp only [Speech.tip,Tip.competing,Speech.rival,h.penalty]
  rw [formula]
  refine ⟨le_max_left ..,max_le (discount_nonneg ..) ?_⟩
  refine le_trans ?_ (le_max_right ..)
  linarith only [Finset.sum_le_sum (s := k.keep) fun t _ => s.chunk_le P t]

end


variable [Nonempty J] [Nonempty I]

lemma compare (f : P.Fit) (g : c.Regular)
    (test : P.Test F K c.x ready)
    (well : P.Hit (c.tune P) c.x → P.offset + 3*P.unit ≤ s.cap)
    (k : Knot J C P.d) :
    (s.tip P k).apex - (s.tip P k).shallow = c.discount P k ∧
    (0 < c.discount P k →
      (s.tip P k).apex - c.apex P k =
         P.d * (P.offset + P.translate (c.z P))) := by
  by_cases low : c.discount P k ≤ 0
  · exact ⟨le_antisymm (h.damp k).2 (low.trans (h.damp k).1),
      fun high => (high.not_ge low).elim⟩
  have hit := Regular.hit f test k (lt_of_not_ge low)
  have spot : s.Spot P := ⟨h.z ▸ (g.ring f test hit).2,well hit⟩
  rw [h.x] at test
  have eq (j) := (spot.inactive f test j).1
  constructor
  · simp only [Speech.tip,Tip.competing,Speech.rival,h.penalty,eq]
    rw [formula,discount]
    congr 1
    ring

  · intro _
    simp only [Speech.tip,Tip.competing,eq,Speech.raw,h.bid,h.z]
    rw [apex,Finset.sum_add_distrib,Finset.sum_add_distrib]
    simp only [Finset.sum_const,nsmul_eq_mul,k.card_keep f.enough]
    ring

end Harmonizes
end Chime
end OAI.NumberTheory.Langlands.LatticeModifications.Link
