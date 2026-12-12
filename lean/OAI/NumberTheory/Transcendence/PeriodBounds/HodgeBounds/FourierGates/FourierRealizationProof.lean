module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.FourierRealization
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.GateAmplificationOps
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.FourierArrayOps
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.LocalTestProof

/-!
# Deterministic amplification (proof)
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open OAI.NumberTheory.Transcendence.Schanuel Presentation VolumeComparison Filter Topology

variable {ι K : Type} [Field K] {X : Reg ι}

open Batch ShiftedLattice Circuit Puiseux Pump Tensor

namespace Rig
variable {r : Rig K X} {a : PrescribedBranch K} {w : Board ι} {ha : FourierAmplification}
  {p : ScoredGateTerm Bool K X}
  {P Q : Fleet Bool K X → Prop}

lemma gates.imp (h : gates p P) (k : ∀ g, P g → Q g) : gates p Q :=
  Pairing.Term.All.imp h (fun _ _ => k _)

lemma Gates.imp (h : r.Gates P) (k : ∀ g, P g → Q g) : r.Gates Q :=
  ⟨h.A.imp k, h.D.imp k, k _ h.one⟩

lemma gates_and :
    gates p (fun g => P g ∧ Q g) ↔ gates p P ∧ gates p Q :=
  Pairing.Term.all_and

lemma Gates.and (h : r.Gates P) (k : r.Gates Q) : r.Gates (fun g => P g ∧ Q g) :=
  ⟨gates_and.mpr ⟨h.A,k.A⟩, gates_and.mpr ⟨h.D,k.D⟩, h.one,k.one⟩

private lemma id_amp :
    a.amp ha w (X := X) 1 = 1 :=
  funext fun _ => a.beacon_one ha _

private lemma sealed_inflate {L} (h : p.Sealed (1,0) L) :
    (inflate a w ha p).Sealed (1,0) L := by
  simpa only [id_amp] using Sheet.sealed_relabel h (a.amp ha w)

private lemma fit {d M} (h : r.Form d M) (h₁ : d.crew 1 w.all) (h₂ : d.crew 1 a.array) :
    r.Fit a w ha d M := by
  refine ⟨?_, ?_, ?_, sealed_inflate h.guardA, sealed_inflate h.guardD⟩
  · exact ((EvaluationScale.Stage.O h₁).tensor ((EvaluationScale.Stage.O h₂).tensor h.stage)).mono (by omega)
  · have := h.sizeA
    have := h.sizeD
    intro v
    cases v <;> simp only [wye, two, LatticeExpression.size, inflate, Pairing.Term.size_bump,
      Sheet.size_relabel, ceiling, Pairing.Term.size] <;> omega
  · have m : r.ceiling.Marks (M * d.R) := by
      rintro i
      change |(0:ℝ)| + |r.L| ≤ _
      simpa [abs_of_nonneg h.guardA.1] using h.bound
    have k : (r.two a w ha).Marks (M * d.R) := ⟨m.relabel _, h.marksA.relabel _⟩
    intro v
    have k' := k.mono (le_add_of_nonneg_right (abs_nonneg (v.getD 0)))
    cases v with
    | none => exact k'
    | some v => exact ⟨(h.marksD.relabel _).bump _, k'⟩

private lemma amplify {Q : Fleet Bool K (a.hub w X) → Prop} {v}
    (h : r.Gates P) (k : ∀ g, P g → Q (a.amp ha w g)) :
    (r.wye a w ha v).Gates Q := by
  have h := h.imp k
  have t : (r.two a w ha).Gates Q :=
    ⟨(Sheet.all_relabel ..).mpr h.one, (Sheet.all_relabel ..).mpr h.A⟩
  cases v with
  | none => exact t
  | some v => exact ⟨(Pairing.Term.all_bump ..).mpr ((Sheet.all_relabel ..).mpr h.D), t⟩

variable {i : ι}

private lemma qual_amp {b : Scope K} {g : Fleet Bool K X} (h : b.Qualified (g i)) :
    b.Qualified (a.amp ha w g i) :=
  ⟨⟨a.beacon_abs ha _ b h.1.abs, .top⟩,
    ⟨a.beacon_abs ha _ b (g := (g i)⁻¹) h.2.abs, .top⟩⟩

private lemma perm {b d : Scope K} (h : r.Over a i b d) :
    ∃ π, r.Via a w ha i b d π := by
  have c := ha _ (X i) _ (w.N i) _ a.prim
  obtain ⟨π, _, hp⟩ := c.reorder d.σ (c.allBranches b.σ).1 (z := d.z) (z' := b.z)
    (by simpa [PrescribedBranch.e] using (h.root true).symm) (h.root false).symm
  refine ⟨π, ?_, ?_, ?_⟩
  · intro v
    refine amplify (h.left.and (h.right.and h.agree)) fun g hg => ?_
    obtain ⟨hb,hd,he⟩ := hg
    refine ⟨qual_amp hb, qual_amp hd, ?_⟩
    rw [PrescribedBranch.amp, PrescribedBranch.beacon_eval _ _ _ _ hb.1.abs, PrescribedBranch.beacon_eval _ _ _ _ hd.1.abs]
    refine Eq.trans ?_ (hp fun z => Puiseux.evalM d.σ z (g i).val).symm
    refine congrArg prism <| funext fun l => funext fun j => Matrix.ext fun x y => ?_
    exact tsum_congr (fun t => congrArg (· * _) <| congrArg (· x y) (he t))
  · intro v
    cases v
    · exact ⟨fun _ => Iff.rfl,trivial⟩
    · exact ⟨fun _ => Iff.rfl,fun _ => Iff.rfl,trivial⟩
  · rintro s M t x y ⟨h₁,h₂,h₃⟩
    exact ⟨h₁,fun ht => congrArg π (h₂ ht), h₃⟩

private lemma comb : r.Combinatorics a w ha where
  fit := fit
  carries h _ := amplify h fun _ k => a.beacon_carries ha _ k
  safe h _ := amplify h fun _ k => k.beacon ha _
  spot {i _ _} _b h _ :=
    amplify h fun g k =>
      ⟨⟨a.beacon_metered ha _ _ k.1.1.abs fun _ _ => (k.2 ..).rated.1,
        a.beacon_metered ha _ _ (g := (g i)⁻¹) k.1.2.abs fun _ _ => (k.2 ..).rated.2⟩,
        a.beacon_unitDet ha _ _ k.1.1.abs fun _ _ => (k.2 ..).det⟩
  perm := perm

variable [OperatorBounds] {F : Pod ι} {σ : K →+* ℂ} {c : ℝ}

private lemma summand
    (h : gates p fun g => ∀ᶠ i in F.b.U, a.Sturdy σ (F.b.t i) c (g i))
    (k : gates p fun g => ∀ z, Fluid F.b.U (a.actionAt F σ g z)) :
    r.Slide a w ha F σ p := by
  induction p with
  | sup _ _ u v =>
    have u := u h.1 k.1
    have v := v h.2 k.2
    exact ⟨⟨u.fluid.continuous.sup v.fluid.continuous,
        fun ht => congrArg₂ (· ⊔ ·) (u.fluid.agrees ht) (v.fluid.agrees ht)⟩,
      fun ht => (u.samples ht).sup (v.samples ht)⟩
  | inf _ _ u v =>
    have u := u h.1 k.1
    have v := v h.2 k.2
    exact ⟨⟨u.fluid.continuous.inf v.fluid.continuous,
        fun ht => congrArg₂ (· ⊓ ·) (u.fluid.agrees ht) (v.fluid.agrees ht)⟩,
      fun ht => (u.samples ht).inf (v.samples ht)⟩
  | leaf e s =>
    rcases e with ⟨g,t⟩
    have kh : ∀ z, Fluid F.b.U (a.actionAt F σ g z) := k
    have sh (s) : Continuous (shift (X := F.H X) · s) :=
      (isometry_iff_dist_eq.mpr fun _ _ => dist_shift ..).continuous
    exact ⟨⟨(sh _).comp ((sh _).comp (kh _).continuous),
        fun ht => congrArg (fun x => shift (shift x _) _) ((kh _).agrees ht)⟩,
      fun ht => (((PrescribedBranch.lantern_const (a := a) _).act ha h kh ht).shift _).shift _⟩

private lemma start_one (b : Cable X) (t : ι → Spin) :
    ScoredGateTerm.start F.C (ports a σ t) b 1 = b.eval F.C := by
  have h : pilot F.b.arch (ports a σ t) X 1 = Mov.ident _ := by
    refine Mov.ext (funext fun i => ?_)
    rw [← hereGL_val, (pilot_spec (A := 1) (.of_forall fun _ => Port.Rated.one) .one).2.1]
    exact Port.evalM_one _
  change (pilot F.b.arch _ _ _).act F.C _ = _
  rw [h]
  exact (AdmissibleGate.act_hall F.C idG (b.eval F.C)).trans (run_id _)

private lemma strip (h : p.Sealed (1,0) r.L) (t) :
    Strip (r.value a F σ p t) (r.G.eval F.C) r.L := by
  have hp := Sheet.strip_play F.b.U
    (ScoredGateTerm.start F.C (ports a σ t) r.G) p h
  rw [start_one] at hp
  exact hp

private lemma cap (t) :
    r.pumped a w ha F σ r.ceiling t =
      shift (a.repeatHub F w (r.G.eval F.C)) r.L := by
  have hz : limUnder F.C.U (0 : ι → ℝ) = 0 := tendsto_const_nhds.limUnder_eq
  rw [pumped, ScoredGateTerm.sem, inflate, Sheet.play_relabel, ceiling, Sheet.play_leaf,
    Function.comp_apply, id_amp, start_one, hz, zero_add]
  rfl

private lemma scene [Optics] (hn : Cheap F.W.toPace w.all) (hd : Cheap F.W.toPace a.array)
    (g : r.Guard) (h : r.Focus a F σ c) :
    r.Scene a w ha F σ := by
  have A : r.Slide a w ha F σ r.A :=
    summand (c := c) (Pairing.Term.eventually_all.mp (h.safe.mono fun _ k => k.A)) h.fluid
  have D : r.Slide a w ha F σ r.D :=
    summand (c := c) (Pairing.Term.eventually_all.mp (h.safe.mono fun _ k => k.D))
      (h.still.imp fun _ k _ => (k _).fluid _)
  have s : Still (r.value a F σ r.D) := by
    intro t u
    refine Sheet.play_congr _ _ _ ?_
    exact Pairing.Term.All.imp h.still fun _ _ k => k _ _ _
  refine ⟨rfl, cap, A.fluid, s, strip g.guardA, strip g.guardD,
    ?_, ?_, ?_⟩
  · intro θ
    exact Optics.report _ _ _ _ hn hd
      (A.samples tendsto_const_nhds) (fun _ => strip g.guardA _) (strip g.guardD _)
  · exact fun ht => (A.samples ht).unique (A.samples tendsto_const_nhds) hn hd
  · intro θ t
    have ht : Tendsto t F.b.U (𝓝 (limUnder F.b.U t)) := (F.b.U.map t).le_nhds_lim
    have e : (fun z => r.value a F σ r.D (fun _ => z)) = fun _ => (r.optic a w ha F σ θ).D :=
      funext fun _ => s ..
    refine (D.samples ht).unique ?_ hn hd
    rw [e]
    exact PrescribedBranch.lantern_const _

end Rig

theorem zoom : Zoom where
  arithmetic _ _ _ _ := Rig.comb
  summand _ _ _ _ _ _ _ _ h := Rig.summand (Pairing.Term.eventually_all.mp h)
  scene _ _ _ _ _ _ _ := by let := optics; exact Rig.scene

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
