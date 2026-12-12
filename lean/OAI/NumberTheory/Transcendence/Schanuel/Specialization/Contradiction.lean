module

public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Measurements
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Profile
public import OAI.NumberTheory.Transcendence.Schanuel.Flags.Moment
public import OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Bound
import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Boundary
import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Length

/-!
# Incompatibility of the jet and moment bounds

The positive lower bound in `SystemExistence` allows `JetBound.Certificates` to select two
degrees with a strict length gap. Specializing the path diagram gives related moment
measurements with this gap at every sample. The arithmetic packing bound rules out that
family, proving `ArithmeticPlane.NoApproxData`.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open ArithmeticPlane DiskDiagram Filter JetBound PolyAction Kummer

variable [StateSpace.Facts]

private lemma bandwidth {p : Calibration.Plan} {N : ℕ} {δ : ℝ}
    (s : MeasurementSystem p N δ) : Bandwidth s.venue s.b := by
  obtain ⟨c, h⟩ := fitsBand p s.R
  exact ⟨c, (s.f.eventually h).mono fun _ hi =>
    (inv_mul_le_iff₀' (p.log_K_pos _)).mpr hi⟩

section

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
variable {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
variable {U : Ultrafilter ℕ} {d m : ℕ} {δ : ℝ}

omit [StateSpace.Facts] in
private lemma poised {D : Type} (u : Ultrafilter D) (e : PathDiagram y z d m) :
    JetProfile y z m (m+1) (Variation.still u e.g.G₃ e.g.F₃) := by
  have h (j) : e.g.G₃.degree j ∈ Set.Icc (m+1) (m+1+d) := by
    rw [e.gen.degree]
    exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left j.le _⟩
  exact ⟨h, h, e.g.F₃, rfl, e.gen.top, e.gen.contain⟩

private lemma impossible [DecidableEq J] [Curves.ProGalois] [MomentPacking.PackingBound]
    (P : ApproxData J y z U) (gap : Gap P δ d m)
    (e : PathDiagram y z d m)
    (s : MeasurementSystem (plan P d) e.N δ) (hs : s.Prime) : False := by
  let t : Focus P s.f.V := ⟨_, s.f.tendsto⟩
  have fit : t.Fits s.K s.S := by
    refine ⟨fun _ => rfl, .of_forall fun i => ?_⟩
    suffices 1 - P.η ≤ s.w.β from
      Real.rpow_le_rpow_of_exponent_le ((plan P d).one_lt_K _).le this
    refine le_trans ?_ s.w.lower.le
    change _ ≤ 1 - P.η / 16
    linarith [P.margin.1]
  obtain ⟨σ, mem, late⟩ := e.execute P s hs
  refine MomentPacking.PackingBound.clash P d s.f.tendsto (.of_forall fun _ => rfl) (bandwidth s)
    s.pp.center σ (fun v => .of_forall (mem v)) (fun v i => (χ (σ v i)) ^ (m+1))
    (fun v => (s.m v).x (Variation.still s.f.V e.g.G₃ e.g.F₃))
    (fun v => (s.m v).band e.r₃.tame) late ?_
  have mn : m ≤ e.N := by have := e.large; omega
  intro v
  have h := gap.length_lt t (s.m v) fit mn e.large e.r₃.tame (poised _ e)
  -- Align the reference indices explicitly; direct defeq here can be expensive.
  rw [show t.a = s.venue.k from rfl] at h
  exact h

end

public theorem no_premise
    [Flags.Generation] [Curves.ProGalois] [MomentPacking.PackingBound]
    (power : SystemExistence) (cert : JetBound.Certificates) :
    ArithmeticPlane.NoApproxData := by
  classical
  obtain ⟨good, adj, floor⟩ := power
  refine ⟨good, adj, ?_⟩
  intro ι _ J _ K y z U P hp
  obtain ⟨β, lo, hi⟩ := exists_between (show 1 - P.η / 16 < 1 by linarith [P.margin.1])
  obtain ⟨δ, pos, sched⟩ := floor β ⟨by linarith [P.margin.2], hi⟩
  obtain ⟨d, m, gap⟩ := cert.gap P pos
  obtain ⟨e⟩ := PathDiagram.available P.adv d m
  obtain ⟨s, hs⟩ := sched (plan P d) lo hp e.N
  exact impossible P gap e s hs

end OAI.NumberTheory.Transcendence.Schanuel.Specialization
