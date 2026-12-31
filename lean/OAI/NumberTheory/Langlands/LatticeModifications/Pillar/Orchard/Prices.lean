module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard.Road
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Cone

/-!
# Cubes for label comparisons

`Prices` represents fees from a fixed model and width palette in an
orchard. Its geometric KS tests are slabs (line comparison) and
apart squares. No positivity of the width transformation is assumed;
use `Fits` for widths where the KS test is valid. In particular,
not every silver label has to be usable as an increment.

-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar

namespace Orchard
open AG Lab Wall Cube

variable {R : Roster} {S : Shape R} {σ τ : Type}

structure Prices (O : Orchard σ) (Q : Counter S τ) where
  /-- Width embedding on this palette (not required injective). -/
  pigment : (τ → ℝ) →ₗ[ℝ] (σ → ℝ)
  read : VDivR Q.M.param →ₗ[ℝ] O.Fee
  /-- Common value of top (model scalar depth 1). -/
  depth : ℝ

namespace Prices
variable {O : Orchard σ} {Q : Counter S τ} (p : O.Prices Q)

/-- Width and fee of the label in the orchard. -/
def width : (Q.ι → ℝ) →ₗ[ℝ] (σ → ℝ) := p.pigment.comp Q.width
def fee : (Q.ι → ℝ) →ₗ[ℝ] O.Fee := p.read.comp Q.fee

def note (z : Q.ι → ℝ) : O.Note := ⟨p.width z, p.fee z⟩

/-- Width-width compatibility for this label. -/
def Wide (z : Q.ι → ℝ) : Prop := O.wide (p.width z)

/-- Conditions on eligible labels. No requirement of width-wise
nonnegativity here. -/
structure Fits (z : Q.ι → ℝ) : Prop where
  wide : p.Wide z
  fee : ¬ O.credit → VDivR.Effective (Q.fee z)
  weak : Q.H z ∈ Q.M.special.gd.weak

/-- Reading behaviour. In particular, effective fees are exactly
those nonnegative everywhere. -/
structure Good : Prop where
  pos : 0 < p.depth
  mem (a) : p.read a ∈ O.costs
  nonneg {a} : 0 ≤ p.read a ↔ VDivR.Effective a
  scalar : p.read (VDivR.scalar _) = fun _ => p.depth
  weak {z} : Q.H z ∈ Q.M.special.gd.weak → O.weak (p.width z) (p.fee z)
  hot {z} : Q.H z ∈ Q.M.special.gd.positive → O.hot (p.width z) (p.fee z)

section
variable [Finite τ]

section
variable (Q)

/-- Local shelter, a spelling using just the desk. -/
def Roof (d : Q.E) (x : Q.ι → ℝ) : Prop :=
  ∃ z, Q.H z ∈ Q.M.special.gd.positive ∧ Q.desk.trivialOn d (x-z)

/-- `Q.desk.v`, returning the exposed label type. -/
def relief (d : Q.E) : Q.ι → ℝ := Q.desk.v d

def Safe (x : Q.ι → ℝ) (d : Q.E) : Prop :=
  Roof Q d x ∧ Roof Q d (x + relief Q d)

/-- Label on layer k (number of horizontal coordinates included),
side b (if true, the cheaper side). -/
def slabLayer (z : Q.ι → ℝ) (d : Q.E) (t : Q.ι → ℝ)
    (b : Bool) (k : ℕ) : Q.ι → ℝ :=
  z + (if b then relief Q d else 0) + k • t

/-- Back vertex in slab. Static axis first. -/
def back {n : ℕ} (v : Vtx (n+1)) : Vtx n := fun j => v j.succ

/-- Label with explicit cube vertex. -/
def slabLabel (z : Q.ι → ℝ) (d : Q.E) (t : Q.ι → ℝ)
    {n : ℕ} (v : Vtx (n+1)) : Q.ι → ℝ :=
  slabLayer Q z d t (v 0) (level (back v))

def apartLabel (z : Q.ι → ℝ) (d : Fin 2 → Q.E) (v : Vtx 2) : Q.ι → ℝ :=
  z + ∑ j, if v j then relief Q (d j) else 0

end

def slab (W : ℝ) (n : ℕ) (z : Q.ι → ℝ) (d : Q.E) (t : Q.ι → ℝ) :
    Tile (O.native.yard ⊤ ⊤) (n+1) where
  W := W
  lo := 2
  z v := p.width (slabLabel Q z d t v)
  a v := p.fee (slabLabel Q z d t v)
  axis j := if j = 0 then none else some (p.note t)

def apart (W : ℝ) (z : Q.ι → ℝ) (d : Fin 2 → Q.E) :
    Tile (O.native.yard ⊤ ⊤) 2 where
  W := W
  lo := 0
  z v := p.width (apartLabel Q z d v)
  a v := p.fee (apartLabel Q z d v)
  axis _ := none

structure Tiler : Prop extends p.Good where
  slab_pairable {W n z d t} :
    0 < W → O.dim < n →
    Safe Q z d →
    p.Fits t → Q.H t ∈ Q.M.special.gd.positive →
    (∀ b k, 1 ≤ k → k ≤ n → p.Fits (slabLayer Q z d t b k)) →
    (p.slab W n z d t).Pairable
  apart_pairable {W z} {d : Fin 2 → Q.E} :
    0 < W → Q.desk.apart (d 0) (d 1) →
    (∀ v, p.Fits (apartLabel Q z d v)) →
    (p.apart W z d).Pairable

end

lemma width_eq (z) : p.width z = p.pigment (Q.width z) := rfl
lemma fee_eq (z) : p.fee z = p.read (Q.fee z) := rfl

lemma width_hor (x) : p.width (Q.hor x) = p.pigment x := rfl

lemma fee_hor (x) : p.fee (Q.hor x) = 0 := by simp [fee_eq]

lemma of_silver {z} (w : p.Wide z) (h : Q.Silver z) : p.Fits z :=
  ⟨w, fun _ => h.2.1, h.2.2⟩

variable {p} {z y : Q.ι → ℝ}

lemma Fits.add (hz : p.Fits z) (hy : p.Fits y) (s : O.Sound) : p.Fits (z+y) where
  wide := by
    rw [Wide, map_add]
    exact s.wide_add hz.wide hy.wide
  fee h := by
    rw [map_add]
    exact (hz.fee h).add (hy.fee h)
  weak := by
    rw [map_add]
    exact Q.M.special.gd.weak.add_mem hz.weak hy.weak

namespace Good
variable (g : p.Good)
include g

lemma fee_mem (z) : p.fee z ∈ O.costs := g.mem _

lemma valid (h : ¬ O.credit → VDivR.Effective (Q.fee z)) :
    O.Valid (p.fee z) :=
  ⟨g.fee_mem z, fun nc => g.nonneg.mpr (h nc)⟩

lemma live (h : p.Fits z) : O.Live (p.width z) (p.fee z) :=
  ⟨h.wide, g.valid h.fee, g.weak h.weak⟩

lemma plays (s : O.Sound) (h : p.Fits z) : O.Plays ⊤ (p.note z) :=
  ⟨g.live h, s.bounded (g.fee_mem _)⟩

end Good

variable [Finite τ] (p)

section
variable (Q)

lemma width_relief (d) : Q.width (relief Q d) = 0 := Q.width_v d

lemma fee_relief (d) : Q.fee (relief Q d) = -Q.costs.eCost d := Q.fee_v d

lemma H_relief (d) : Q.H (relief Q d) = Q.M.cl (Q.costs.eCost d) := Q.H_v d

lemma relief_top : Q.fee (relief Q Q.desk.top) = -VDivR.scalar _ :=
  (fee_relief Q _).trans (congrArg Neg.neg (Costs.eCost_scalar _))

lemma width_slabLayer (z d t b k) :
    Q.width (slabLayer Q z d t b k) = Q.width z + k • Q.width t := by
  rw [slabLayer, map_add, map_nsmul, map_add]
  cases b <;> simp [width_relief]

end

lemma width_zero (d) : p.width (relief Q d) = 0 := by
  rw [width_eq, width_relief, map_zero]

lemma fee_neg (d) : p.fee (relief Q d) = -p.read (Q.costs.eCost d) := by
  rw [fee_eq, fee_relief, map_neg]

variable {p}

lemma Good.fee_top (g : p.Good) :
    p.fee (relief Q Q.desk.top) = fun _ => -p.depth := by
  rw [fee_eq, relief_top, map_neg, g.scalar]; rfl

lemma Good.fee_nonpos (g : p.Good) (d) : p.fee (relief Q d) ≤ 0 := by
  rw [fee_neg]
  exact neg_nonpos.mpr (g.nonneg.mpr (Q.costs.eff d).effective)

section
variable {n : ℕ}

lemma level_back (v : Vtx (n+1)) :
    level v = (if v 0 then 1 else 0) + level (back v) := by
  rw [level, Fin.sum_univ_succ]; rfl

lemma back_pos {v : Vtx (n+1)} (h : 2 ≤ level v) :
    1 ≤ level (back v) ∧ level (back v) ≤ n := by
  constructor
  · rw [level_back] at h
    split at h <;> omega
  · have := level_add_codim (back v)
    omega

lemma back_face (b : Bool) (v : Vtx n) : back (face 0 b v) = v := by
  funext j
  change face 0 b v j.succ = _
  simpa using face_succ 0 b v j

variable {v w : Vtx (n+1)}

lemma back_eq (h : Cube.Step v w 0) : back w = back v :=
  funext fun j => (h.same _ j.succ_ne_zero).symm

lemma back_step {j : Fin n} (h : Cube.Step v w j.succ) : Cube.Step (back v) (back w) j where
  src := h.src
  tgt := h.tgt
  same _ ne := h.same _ (Fin.succ_injective _ |>.ne ne)

variable (Q)

lemma slabLabel_face (z d t b) (v : Vtx n) :
    slabLabel Q z d t (face 0 b v) = slabLayer Q z d t b (level v) := by
  rw [slabLabel, back_face, face_i]

lemma slabLabel_step_zero (z d t) (h : Cube.Step v w 0) :
    slabLabel Q z d t w = slabLabel Q z d t v + relief Q d := by
  rw [slabLabel, slabLabel, h.src, h.tgt, back_eq h, slabLayer, slabLayer]
  simp [add_right_comm]

lemma slabLabel_step_succ (z d t) {j : Fin n} (h : Cube.Step v w j.succ) :
    slabLabel Q z d t w = slabLabel Q z d t v + t := by
  rw [slabLabel, slabLabel, h.same _ (Ne.symm j.succ_ne_zero), (back_step h).edge.level,
    slabLayer, slabLayer, succ_nsmul, ← add_assoc]

lemma apartLabel_step (z d) {s t : Vtx 2} {j} (h : Cube.Step s t j) :
    apartLabel Q z d t = apartLabel Q z d s + relief Q (d j) := by
  rw [apartLabel, apartLabel,
    h.sum (fun i b => if b then relief Q (d i) else 0) (-(relief Q (d j))) (by simp)]
  abel

end
end Prices
end Orchard
end OAI.NumberTheory.Langlands.LatticeModifications.Pillar
