module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tag.ThetaShift
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Pitch

/-!
# Shifted voltages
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

variable (σ : E ≃ E) (i : ℤ)

lemma Renders.merF (h : s.Renders t f X Y) :
    (s.map σ).Renders (t.F i) (Gauge.merF σ i f) (X.merF σ i) (Y.merF σ i) :=
  ⟨Coset.merF_mk_mer _ _ h.src,
   by rw [← Gauge.merF_diag, ← map_mul]; exact Coset.merF_mk_mer _ _ h.dst⟩

def Edge.merF (g : s.Edge t.mer) : (s.map σ).Edge (t.F i).mer :=
  Edge.mk (Gauge.wbF σ i g.src) (Gauge.wbF σ i g.dst) (by
    rw [across_iff_diag_map MF.ofWB_injective
      (show MF.ofWB (t.F i).mer = (t.F i).merZ.val from rfl),
      ← Gauge.merF_ofWB, ← Gauge.merF_ofWB, ← Gauge.merF_diag, ← map_mul,
      ← map_mul,g.mer_across])

lemma Changes.merF (h : Changes g f f') :
    Changes (g.merF σ i) (Gauge.merF σ i f) (Gauge.merF σ i f') := by
  change _ * Gauge.map MF.ofWB (Gauge.wbF σ i g.src) = _
  rw [← Gauge.merF_ofWB, ← map_mul,h.eqn]

lemma Adapts.merF (h : s.Adapts t f g) :
    (s.map σ).Adapts (t.F i) (Gauge.merF σ i f) (g.merF σ i) :=
  let ⟨_,h,hp⟩ := h.changes
  (h.merF σ i).adapts (by simpa using hp.merF σ i)


namespace Edge

def shiftIdx (s : Step n E) (e : E) (hi : Bool) :
    (s.map σ).BlockIdx e hi ≃ s.BlockIdx (σ.symm e) hi :=
  Equiv.subtypeEquivRight fun j => by
    cases hi <;> simp [blockPred,High,σ.symm_apply_eq]

variable [CompleteSpace K] [IsAlgClosed K]

lemma notes_merF (g : s.Edge t.mer) (e : E) (hi : Bool) (j k) :
    ‖notes _ _ e hi (g.merF σ i) j k‖ =
      ‖notes _ _ (σ.symm e) hi g (shiftIdx σ s e hi j) (shiftIdx σ s e hi k)‖ ^
        ((p : ℝ)^i) :=
  t.norm_theta_F i (Gauge.matrix g.src (σ.symm e) j k)

lemma pitch_merF (g : s.Edge t.mer) (e : E) (hi : Bool) :
    (g.merF σ i).pitch e hi = (p : ℝ)^i * g.pitch (σ.symm e) hi := by
  let a := s.block (σ.symm e) hi (Gauge.matrix g.src)
  have ha : (s.map σ).block e hi (Gauge.matrix (g.merF σ i).src) =
      ((WB.frob ^ i).toRingHom.mapMatrix a).submatrix (shiftIdx σ s e hi) (shiftIdx σ s e hi) :=
    rfl
  rw [pitch, pitch, notes_det, ha, Matrix.det_submatrix_equiv_self, ← RingHom.map_det]
  change -Real.log ‖(t.F i).theta ((WB.frob ^ i) _)‖ = _
  unfold a
  rw [t.norm_theta_F, ← notes_det, Real.log_rpow (norm_pos_iff.mpr (notes_det_ne _ _ _)),
    mul_neg]

end Edge

variable [CompleteSpace K] [IsAlgClosed K]

lemma Twin.merF (h : s.Twin t f f' b) :
    (s.map σ).Twin (t.F i) (Gauge.merF σ i f) (Gauge.merF σ i f') ((p : ℝ)^i * b) := by
  obtain ⟨g,hg,hb⟩ := twin_iff.mp h
  have hp : 0 ≤ (p : ℝ)^i := by positivity
  refine twin_iff.mpr ⟨_,hg.merF σ i, ?_, ?_⟩
  · intro e hi j k
    rw [Edge.notes_merF,mul_comm,Real.exp_mul]
    exact Real.rpow_le_rpow (norm_nonneg _) (hb.le ..) hp
  · intro e hi j k
    rw [show (g.merF σ i)⁻¹ = (g⁻¹).merF σ i from rfl,
      Edge.notes_merF,mul_comm,Real.exp_mul]
    exact Real.rpow_le_rpow (norm_nonneg _) (hb.inv_le ..) hp

lemma Sound.voltage_merF (h : s.Sound t f) :
    (s.map σ).voltage (t.F i) (Gauge.merF σ i f) = (p : ℝ)^i * s.voltage t f := by
  obtain ⟨g,hg⟩ := h
  rw [(hg.merF σ i).voltage,hg.voltage,Edge.pitch_merF,map_factor,σ.symm_apply_apply]

end OAI.NumberTheory.Langlands.LatticeModifications.Step
