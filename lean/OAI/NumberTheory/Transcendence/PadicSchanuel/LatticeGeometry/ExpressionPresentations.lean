module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry.CompatiblePairs
public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Approximation

/-!
# Lattice presentations of expressions

We construct, for each archimedean expression, a compatible family of
nonarchimedean lattices and a uniform strip bound.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry

open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Calibration Presentation Sampling ThermalPrice MetricComparison Matrix Filter

variable {p : ℕ} [Fact p.Prime]
variable [HasFullValueGroup] {u : LocalPriceExtension p} {j : CalibrationProblem p} {f : SelectedScales j.plan} {w : Waist j.plan}
  {s : ArchimedeanPhases j f w} {d : PairedEvaluations u s} {a : Bool} {X : Rack}

open ShiftedLattice Circuit Pairing

/-- No problem changing the mild-growth scale by a constant. -/
private lemma mildP (d : PairedEvaluations u s) (i : f.I) {r : ℕ → ℝ}
    (h : (f.env i ()).Mild (fun b => r b / j.plan.t (f.n i) b)) :
    (localEnvironment d i).Mild (fun b => r b / j.T (f.n i) b) := by
  intro a ha c hc
  have hH := j.plan.h_pos (f.n i)
  have hp := div_pos (mul_pos hc hH) (Real.rpow_pos_of_pos hH a)
  filter_upwards [h a ha _ hp] with b hb
  rw [CalibrationProblem.T, Real.mul_rpow (j.plan.t_pos ..).le hH.le, ← div_div,
    ← mul_div_assoc, div_le_iff₀ hH, mul_right_comm]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hH _)).mp hb

variable [Sound] [HasCellAction] (d)

private lemma input (o : Atom f w X) :
    ∃ y, Compat d (X := X) (fun i => (o.input i ()).val) y := by
  classical
  let play (i : f.I) := Plays f X o.lay i () (o.input i ())
  let rep (i) (h : play i) : ValuedPresentation (localEnvironment d i) (X (f.n i)).bulk (X (f.n i)) :=
    ValuedPresentation.ofGen (W := localEnvironment d i) (d := (X (f.n i)).bulk) (X (f.n i)) (fun b => Gen.pulse (o.lay (f.n i) b))
      (ValuedPresentation.origin (localEnvironment d i) (X (f.n i))).dim (mildP d i h.mild)
  refine ⟨(fun i => if h : play i then (rep i h).lat else originₚ ..),
    _, funded_pulse j f o.snug, ?_⟩
  filter_upwards [o.plays] with i hi
  exact ⟨_,rep i (hi ()), (hi ()).lat.symm, dite_eq_left (hi ()), fun b => by
    simp only [evalA, ArithmeticPresentation.eval_leaf, pulse_eval]; rfl, fun a b => by
    simp only [evalP, ArithmeticPresentation.eval_leaf, pulse_eval]; rfl⟩

omit [HasFullValueGroup] in
lemma runVal {ι : Type} {W : Env ι} {A : ThermalReg W.thermalScale} (g : A ⇝ A) (x : Cell W A) :
    (run g x).val = x.val.push _ g.mat g.surj := by
  rw [Cell.run_val, MatrixIso.act, Lat.rescale_self]

variable [ValuedLatticeLaws]

private lemma atom (o : Atom f w X) :
    ∃ y, Compat d (X := X) (fun i => (o.val i () (s.θ i)).val) y := by
  obtain ⟨y,h⟩ := input d o
  have hm n b : Onto (fixedSeedProgram o.gate n b) :=
    Onto.of_inverse _ (seedMap (o.gate n b)).val_inv
  refine ⟨_,h.gate _ hm (common_seed f o.binds.1) ?_ (fun _ => rfl)
    (fun _ _ _ => d.run_seed ..)⟩
  filter_upwards [o.binds.2] with i hi
  rw [Atom.val, runVal]
  exact Lat.push_congr _ ((hi () (s.θ i)).mono fun _ hb => (s.run_seed ..).trans hb.symm)

private lemma term (t : Term (Atom f w X)) :
    ∃ y, Compat d (X := X)
      (fun i => (t.read (fun o : Atom f w X => o.val i () (s.θ i))).val) y := by
  induction t with
  | leaf o r =>
    obtain ⟨y,h⟩ := atom d o
    exact ⟨_,h.shift r⟩
  | sup _ _ ih ik =>
    obtain ⟨_,h⟩ := ih
    obtain ⟨_,k⟩ := ik
    exact ⟨_,h.sup k⟩
  | inf _ _ ih ik =>
    obtain ⟨_,h⟩ := ih
    obtain ⟨_,k⟩ := ik
    exact ⟨_,h.inf k⟩

def archimedeanPresentation (s : ArchimedeanPhases j f w) (x : Expr f w X) : ArchimedeanLattices j f X :=
  fun i => (x.sample i () (s.θ i)).val

omit [HasFullValueGroup] [ValuedLatticeLaws] in
lemma archimedeanPresentation_strip (s : ArchimedeanPhases j f w) (x : Expr f w X) (i) :
    Strip (archimedeanPresentation s x i) (origin ..) x.width :=
  x.strip_sample i () (s.θ i)

lemma compile (x : Expr f w X) :
    ∃ y, Compat d (archimedeanPresentation s x) y ∧ ∀ i, Strip (y i) (originₚ ..) x.width := by
  obtain ⟨y,h : Compat d (archimedeanPresentation s x) _⟩ := term d x.term
  have k := h.clip x.width
  rw [show (fun i => clip (archimedeanPresentation s x i) (origin ..) x.width) = archimedeanPresentation s x from
    funext fun i => (archimedeanPresentation_strip s x i).clip_eq] at k
  exact ⟨_,k,fun _ => clip_strip _ _ x.sealed.1⟩

def localPresentation (x : Expr f w X) : LocalLattices d X := (compile d x).choose

lemma presentations_compatible (x : Expr f w X) :
    Compat d (archimedeanPresentation s x) (localPresentation d x) := (compile d x).choose_spec.1

lemma localPresentation_strip (x : Expr f w X) (i) :
    Strip (localPresentation d x i) (originₚ ..) x.width := (compile d x).choose_spec.2 i

end OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry
