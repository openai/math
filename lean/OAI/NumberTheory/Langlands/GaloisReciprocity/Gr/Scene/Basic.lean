module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Sweep
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Level
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle

/-!
# Normalized scenes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open scoped Ac

open ArithmeticIntersections Arith Mixed
open Filter
open scoped Topology

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
  {r : Base.Relay U A B} {n : I → ℕ}

/-- Normalized physical scene: scalar spindles and grading stairs. -/
structure Scene (r : Base.Relay U A B) (n : I → ℕ) where
  s (i : I) : Spindle (A i).R
  k : Rhythm n
  c (w : ℝ) (i) : RankStair (n i) ((s i).X w).Cut

namespace Scene

variable (s : Scene r n)

@[instance_reducible]
def rail (w : ℝ) : Rail A n where
  X i := (s.s i).X w
  s i := ⟨s.c w i⟩

def rack (w : ℝ) : Rack r (s.rail w) := Classical.ofNonempty

abbrev rad (w v : ℝ) (a : Ix) : (s.rail w).Arrow (s.rail v) :=
  fun i => (s.s i).rad w v a

abbrev L (w : ℝ) (a : Ix) : (s.rail w).Cuts := fun i => ((s.s i).node w).L a

def send (w) (x) := (s.rack w).span.send ((s.rack w).dry x)

/-- Final spindle, obtained by grading. -/
@[instance_reducible]
def final : Spindle B.R where
  node w := ⟨(s.rack w).Z, fun a => s.send w (s.L w a)⟩
  rad w v a := (s.rack w).lift (s.rack v) (s.rad w v a)
  slot w F f := s.send w (fun i => (s.s i).slot w F f)

variable {w : ℝ}

theorem read_send {x} (h : (s.rack w).span.Visible ((s.rack w).dry x)) :
    (s.rack w).Read x (s.send w x) :=
  ⟨h, rfl⟩

theorem send_sup {x y z}
    (hx : (s.rack w).span.Visible ((s.rack w).dry x))
    (hy : (s.rack w).span.Visible ((s.rack w).dry y))
    (e : (s.rack w).dry z = (s.rack w).dry x ⊔ (s.rack w).dry y) :
    s.send w z = s.send w x ⊔ s.send w y := by
  rw [send, e, hx.send_sup hy]
  rfl

variable [∀ i, (A i).R.Coherent]

abbrev Level (w : ℝ) := (s.rail w).Level U s.k

/-- Criteria for transporting shaft laws. -/
structure Path : Prop where
  valid : ∀ᶠ i in U.f, (s.s i).toShaft.Valid 1
  ready {w : ℝ} : 0 ≤ w → (s.rail w).Ready U w
  level {w : ℝ} : 0 ≤ w → s.Level w (fun _ => ⊤)
  admits {w v : ℝ} {a} : Hop w v a → (s.rail w).Admits U (s.rail v) (s.rad w v a)

namespace Path

variable {s}

theorem node (h : s.Path) (hw : 0 ≤ w) :
    ∀ᶠ i in U.f, ((s.s i).node w).Valid 1 w :=
  h.valid.mono fun _ hi => hi.node hw

theorem ceiling_L (h : s.Path) (hw : 0 ≤ w) {a} (ha : 0 ≤ a) :
    (s.rail w).Ceiling U (s.L w a) 0 := by
  intro t ht
  filter_upwards [h.node hw] with i hi
  exact (EReal.coe_le_coe (neg_nonpos.mpr ht.le)).trans
    ((EReal.coe_zero.trans (hi.clear ha).symm).le)

variable [∀ i p, ((A i).prime p).canSpec.Good]

theorem read_L (h : s.Path) (hw : 0 ≤ w) {a} (ha : 0 ≤ a) :
    (s.rack w).Read (s.L w a) ((s.final.node w).L a) :=
  s.read_send ((s.rack w).visible (h.ready hw) (h.ceiling_L hw ha))

theorem rank_L (h : s.Path) (hw : 0 ≤ w) {a} (ha : 0 ≤ a) :
    rk ((s.final.node w).L a) = min w a.degree := by
  apply tendsto_nhds_unique ((h.read_L hw ha).rank (h.ready hw))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h.node hw] with i hi
  exact ((hi.rank_L ha).trans (one_mul _)).symm

end Path
end Scene

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
