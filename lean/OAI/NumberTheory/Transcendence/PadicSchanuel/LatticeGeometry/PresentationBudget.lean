module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison.UniformCost
public import OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry.ArithmeticPresentations
public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Layout

/-!
# Cost bounds for arithmetic presentations

The size allowance is proportional to dimension. The tensor cost is small
on the scale set by the common calibration estimate. Avoidance bounds the
local cost.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry

open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Calibration Presentation Sampling ThermalPrice MetricComparison Matrix Filter

variable {p : ℕ} [Fact p.Prime]

/-- A family of presentations indexed over n and b. -/
abbrev Bundle (X : Rack) := ∀ n b, ArithmeticPresentation Key (X n b)

abbrev rackSum (X Y : Rack) : Rack := fun n => (X n).sum (Y n)

/-- Validity with room controlled using `B` as the unit of bulk. -/
def Funded (j : CalibrationProblem p) (f : SelectedScales j.plan) (B X : Rack) (t : Bundle X) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      (t (f.n i) b).OK (j.plan.μ (f.n i)) N (C * B.dim (f.n i) b)
        (ε * j.massFloor (f.n i)) (j.common ε (f.n i) b)

variable {j : CalibrationProblem p} {f : SelectedScales j.plan} {B X Y : Rack}

namespace Funded

variable {t : Bundle X}

lemma sum {r : Bundle Y} (ht : Funded j f B X t) (hr : Funded j f B Y r) :
    Funded j f B (rackSum X Y) (fun n b => (t n b).sum (r n b)) := by
  obtain ⟨D,hD,N,ht⟩ := ht
  obtain ⟨E,_,M,hr⟩ := hr
  refine ⟨Row.overhead (max N M) * max D E, one_le_mul_of_one_le_of_one_le
    (one_le_two.trans (Row.overhead_two _)) (hD.trans (le_max_left ..)), 2 * max N M, ?_⟩
  intro ε hε
  have hp : 0 < ε/5 := by positivity
  filter_upwards [ht _ hp, hr _ hp] with i hi ki
  filter_upwards [hi, ki, j.common_thirds hε (f.n i) 1] with b hb kb bound
  have hd := (B.dim_pos (f.n i) b).le
  have hc := j.common_mono (show ε/5 ≤ ε/3 by linarith only [hε]) (f.n i) b
  exact ((hb.mono (le_max_left N M)
    (mul_le_mul_of_nonneg_right (le_max_left D E) hd) le_rfl hc).sum
    (kb.mono (le_max_right ..) (mul_le_mul_of_nonneg_right (le_max_right ..) hd) le_rfl hc)).mono
      le_rfl (mul_assoc ..).symm.le (le_of_eq (by ring)) bound

lemma fiber {q : Bundle (rackSum X Y)} (h : Funded j f B (rackSum X Y) q) :
    Funded j f B Y (fun n b => (q n b).fiber) := by
  obtain ⟨C,hC,N,h⟩ := h
  exact ⟨C,hC,N,fun ε hε => (h ε hε).mono fun _ hi => hi.mono fun _ hb => hb.fiber⟩

lemma push (ht : Funded j f B X t)
    (M : ∀ n b, Matrix (Y n b) (X n b) (Laurent Key)) (hm : ∀ n b, Onto (M n b))
    (hc : ∀ ε, 0 < ε → ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      HasHeightBound (.all (j.plan.μ (f.n i))) (j.common ε (f.n i) b) (M (f.n i) b)) :
    Funded j f B Y (fun n b => (t n b).push (M n b) (hm n b)) := by
  obtain ⟨C,hC,N,h⟩ := ht
  refine ⟨C,hC,N,fun ε hε => ?_⟩
  have hp : 0 < ε/3 := by positivity
  filter_upwards [h _ hp, hc _ hp] with i hi ki
  filter_upwards [hi, ki, j.common_thirds hε (f.n i) 1] with b hb kb bound
  exact (hb.push (hm _ _) kb).mono le_rfl le_rfl
    (mul_le_mul_of_nonneg_right (by linarith only [hε]) (j.massFloor_pos _).le)
    ((add_assoc ..).le.trans bound)

lemma gate (ht : Funded j f B X t) (M : FixedLaurentProgram X) (hm : ∀ n b, Onto (M n b))
    (hc : M.HasUniformCost j f) :
    Funded j f B X (fun n b => (t n b).push (M n b) (hm n b)) :=
  ht.push M hm fun ε hε => (hc ε hε).mono fun _ hi => hi.mono fun _ hb => HasHeightBound.all.mpr hb

lemma join {r : Bundle X} (ht : Funded j f B X t) (hr : Funded j f B X r) :
    Funded j f B X (fun n b => (t n b).merge (r n b) 1) :=
  (ht.sum hr).push (fun _ _ => fromCols 1 1) (fun _ _ => ArithmeticPresentation.onto_cols _)
    fun _ hε => .of_forall fun i =>
      (j.eventually_common hε (f.n i) _).mono fun _ hb =>
        (HasHeightBound.one.cols HasHeightBound.one).mono hb

lemma meet {r : Bundle X} (ht : Funded j f B X t) (hr : Funded j f B X r) :
    Funded j f B X (fun n b => (t n b).meet (r n b)) :=
  ((ht.sum hr).push (Y := rackSum X X) (fun _ _ => shear _ _) (fun _ _ => shear_onto _ _)
    fun _ hε => .of_forall fun i =>
      (j.eventually_common hε (f.n i) _).mono fun _ hb =>
        (shear_heightBound _ _).mono hb).fiber

lemma localCash [HasFullValueGroup] {u : LocalPriceExtension p} {w : Waist j.plan} {s : ArchimedeanPhases j f w} (d : PairedEvaluations u s)
    (ht : Funded j f B X t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      HasHeightBound (.here (d.lamp.place i b)) (j.loc ε (f.n i) b) (t (f.n i) b).rows.mat := by
  classical
  obtain ⟨_,_,_,h⟩ := ht
  filter_upwards [d.echo.local_same (fun n b => (t n b).rows.mat)
    (fun _ hδ => (h _ hδ).mono fun _ hi => hi.mono fun _ hb =>
      HasHeightBound.all.mp hb.valid.cash) hε] with i hi
  filter_upwards [hi] with b hb
  exact HasHeightBound.here.mpr ⟨(j.loc_pos hε ..).le,hb⟩

end Funded

/-! ## Pulses -/

section
variable {A : Type} [Fintype A] [Nonempty A] [DecidableEq A] (L : Tensor.Layout ℝ A)

@[implicit_reducible]
def pulse : Row Key A where
  portLayout := (Gen.pulse L).portLayout
  mat := (1 : Matrix A A (Laurent Key))
  surj := Onto.one

lemma pulse_eval (σ : ℂ →+* ℂ) (z : Key → ℂˣ) :
    (pulse L).eval σ z = Gen.pulse L := by
  simp only [Row.eval, pulse, Gen.pulse, Laurent.run_one]

lemma pulse_valid (μ) :
    (pulse L).Valid μ (Fintype.card A) (Gen.pulse L).portLayout.rad 0 :=
  (pulse L).valid_port (HasHeightBound.one (Y := A))

end

lemma funded_pulse (j : CalibrationProblem p) (f : SelectedScales j.plan) {L : Pairing.LayoutFamily X}
    (h : Pairing.BoundedLayout j.plan X L) :
    Funded j f X X (fun n b => ArithmeticPresentation.leaf (pulse (L n b))) := by
  obtain ⟨C,hC⟩ := h.count
  obtain ⟨N,hN⟩ := exists_nat_ge C
  refine ⟨1,le_rfl,N,fun ε hε => ?_⟩
  filter_upwards [f.eventually hC, f.eventually (j.budget_small h.rad hε)] with i hi ki
  filter_upwards [hi, ki] with b hb kb
  rw [one_mul]
  exact ArithmeticPresentation.ok_leaf ((pulse_valid _ _).mono le_rfl kb (j.common_pos hε ..).le)
    (Nat.cast_le.mp (hb.trans hN))

end OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry
