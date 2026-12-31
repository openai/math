module

public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Pitch

/-!
# Reversing meromorphic edges
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Step

open _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} {E : Type} [Fact p.Prime]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K
local notation "B" => WB p K
local notation "M" => MF p K

variable {s : Step n E} {t : Tag p K}
  {X Y : Coset n E (WittVector p (unitBall K)) (Witt.Frame p K)}
  {f f' f'' : Gauge n E (MF p K)} {g g' : s.Edge t.mer} {b c : ℝ}

open Edge

def Edge.backwards (g : s.Edge t.mer) : s.rev.Edge t.mer :=
  Edge.mk g.dst g.src (across_rev.mpr g.across)

lemma Changes.rev (h : Changes g f f') :
    Changes g.backwards (f * s.diag t.merZ) (f' * s.diag t.merZ) := h.dst

lemma Renders.rev (h : s.Renders t f X Y) :
    s.rev.Renders t (f * s.diag t.merZ) Y X :=
  ⟨h.dst, by rw [diag_rev,mul_inv_cancel_right]; exact h.src⟩

lemma Adapts.rev (h : s.Adapts t f g) :
    s.rev.Adapts t (f * s.diag t.merZ) g.backwards :=
  let ⟨_,h,hp⟩ := h.changes
  h.rev.adapts (by simpa using hp.mul (Gauge.clean_diag ..).pole)

def backIdx (s : Step n E) (e : E) (hi : Bool) :
    s.rev.BlockIdx e hi ≃ s.BlockIdx e (!hi) :=
  Equiv.subtypeEquivRight fun i => by cases hi <;> simp [blockPred,high_rev]

lemma Adapts.balanced (h : s.Adapts t f g) (hf : f.Balanced) : g.src.Balanced := by
  obtain ⟨_,hg,hp⟩ := h.changes
  rw [← Gauge.balanced_map_iff MF.ofWB MF.norm_ofWB,
    ← inv_mul_eq_iff_eq_mul.mpr hg.eqn.symm]
  exact hp.zero_balanced.inv.mul hf

variable [CompleteSpace K]

lemma Edge.notes_backwards (g : s.Edge t.mer) (e : E) (hi : Bool) :
    notes _ _ e hi g.backwards =
      (notes _ _ e (!hi) g).submatrix (s.backIdx e hi) (s.backIdx e hi) := by
  change _ = (t.theta.mapMatrix (s.block _ _ (Gauge.matrix g.src))).submatrix _ _
  rw [g.across.block_eq]
  rfl

lemma Edge.pitch_backwards (g : s.Edge t.mer) (e : E) (hi : Bool) :
    g.backwards.pitch e hi = g.pitch e (!hi) := by
  rw [pitch, pitch, notes_backwards, Matrix.det_submatrix_equiv_self]

lemma Twin.rev (h : s.Twin t f f' b) :
    s.rev.Twin t (f * s.diag t.merZ) (f' * s.diag t.merZ) b := by
  obtain ⟨g,hg,hb⟩ := twin_iff.mp h
  refine twin_iff.mpr ⟨_,hg.rev, ?_, ?_⟩
  · intro e hi i j
    rw [notes_backwards]
    exact hb.le ..
  · intro e hi i j
    rw [show g.backwards⁻¹ = (g⁻¹).backwards from rfl, notes_backwards]
    exact hb.inv_le ..

lemma Sound.voltage_rev (h : s.Sound t f) (hf : f.Balanced) :
    s.rev.voltage t (f * s.diag t.merZ) = -s.voltage t f := by
  obtain ⟨g,hg⟩ := h
  rw [hg.rev.voltage, hg.voltage, pitch_backwards, eq_neg_iff_add_eq_zero]
  exact pitch_sum_zero (hg.balanced hf) _

end OAI.NumberTheory.Langlands.LatticeModifications.Step
