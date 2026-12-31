module

public import OAI.NumberTheory.Langlands.LatticeModifications.TunePitch

/-!
# Shifting a meromorphic edge change to a nearby tag
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Step

open _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} {E : Type} {P : Profile n E} [Fact p.Prime]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K
local notation "B" => WB p K
local notation "M" => MF p K

variable {t t' : Tag p K} {s : Step n E} {r d : ℝ}


open Edge

namespace Edge

omit [CompleteSpace K] in
lemma raw_pole {a : s.Edge t.mer} (ha : a.src.Pole r) : a.raw.Pole r := by
  intro e i j
  have := ha.1 e i j
  rw [← near_raw, near, Matrix.of_apply] at this
  split at this
  · rwa [norm_mul,Tag.mer_norm_one,one_mul] at this
  · exact this

lemma retag (a : s.Edge t.mer) (ha : a.src.Pole r) (hr : 0 ≤ r)
    (ht : ‖t.mer - t'.mer‖ ≤ Real.exp (-d)) (hd : 2*r < d) :
    ∃ b : s.Edge t'.mer, b.raw = a.raw ∧ a.src.Beat b.src (d-2*r) := by
  have he : MatFamily.Pole (Gauge.matrix a.src - s.near t'.mer a.raw) (-(d-2*r+r)) := by
    rw [← near_raw]
    intro e i j
    simp only [Pi.sub_apply,Matrix.sub_apply,near,Matrix.of_apply]
    split
    · rw [← sub_mul,norm_mul,show -(d-2*r+r) = -d+r by ring, Real.exp_add]
      exact mul_le_mul ht (raw_pole ha e i j) (norm_nonneg _) (Real.exp_pos _).le
    · rw [sub_self,norm_zero]; positivity
  have hu : IsUnit (s.near t'.mer a.raw) :=
    let ⟨_,_,hg⟩ := ha.perturb hr (by linarith) he
    hg ▸ matrix_isUnit _
  obtain ⟨b,hb⟩ := Edge.exists_raw hu
  refine ⟨b,hb,Gauge.beat_of_matrix (by linarith) ha ?_⟩
  rwa [← b.near_raw,hb]

end Edge

lemma voltage_beat [IsAlgClosed K] {x y : Gauge n E M} (hx : s.Sound t x)
    (hp : x.Pole r) (hr : 0 ≤ r)
    (ht : ‖t.mer - t'.mer‖ ≤ Real.exp (-d)) (hd : 2*r < d) (hd' : 2*n*r < d)
    {e} (hy : x.Beat y e) :
    s.voltage t x = s.voltage t' y := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb,hab⟩ := a.retag (ha.pole hp) hr ht hd
  have h : s.Adapts t' y b := by
    have he := hab.symm.map MF.ofWB (fun _ => (MF.norm_ofWB _).le)
    unfold Adapts at *
    simpa [← mul_assoc] using (hy.pole.mul ha).mul he.pole
  rw [ha.voltage,h.voltage,a.pitch_retag (ha.pole hp) hr ht hd' b hb]

end OAI.NumberTheory.Langlands.LatticeModifications.Step
