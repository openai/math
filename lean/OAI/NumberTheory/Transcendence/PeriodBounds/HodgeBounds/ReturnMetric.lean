module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.GateLeakage
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.DiskInterpolation
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.QuadraticTails
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Permutation

/-!
# Returning flight metric

Two loops calibrating in leakage. Bound motion of the doubled action:
small leaks and origin motion, against rapidly falling tails.
At fixed replica factor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation ShiftedLattice Filter SurfaceEnergy.JetCost

variable [InterpolationSystem] {ι : Type} {b : ChargeScale ι} {s : ι → Side}
    {p : ∀ i, ValuationType.arch.Price (b.t i)}
    {S : Mask (Safe b.arch)} [Mask.Full S]

variable {X Y : Safe b.arch}

attribute [local instance] clipTail clipMassTail

/-- Finite stage buffer: tolerates additive errors δ, tails constant c. -/
structure Buffer (n : ℕ) (c ε δ : ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ ε
  safe : ∃ a : ℝ, 0 < a ∧
    3 * n * δ ≤ a ^ 3 * (2 * c) ∧
    2 * a * (2 * c) + 3 * δ ≤ ε

omit [InterpolationSystem] in
lemma buffer (n : ℕ) {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∃ δ : ℝ, Buffer n c ε δ := by
  let a := ε / (8*c)
  have ha : 0 < a := by unfold a; positivity
  let δ := min (a ^ 3 * (2*c) / (3 * n + 1)) (ε / 6)
  have h : δ ≤ ε / 6 := min_le_right ..
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hd, by linarith, a, ha, ?_, ?_⟩
  · refine (show 3 * n * δ ≤ (3*n + 1) * δ by linarith).trans ?_
    rw [← le_div_iff₀' (by positivity : 0 < 3 * (n : ℝ) + 1)]
    exact min_le_left ..
  · have : a * (8*c) = ε := div_mul_cancel₀ _ (by positivity)
    linarith

variable {x : AuxiliaryCompletion (.arch b s p) S X}

omit [Mask.Full S] in
lemma Buffer.move {n : ℕ} {c ε δ : ℝ} (safe : Buffer n c ε δ)
    {R} (hR : 0 ≤ R)
    (hx : Rapid x (AuxiliaryCompletion.o (.arch b s p) S X) (c*R) (δ*R)) (g : X ⇝ X)
    (ho : dist (AuxiliaryCompletion.o (.arch b s p) S X) (run g (AuxiliaryCompletion.o (.arch b s p) S X)) ≤ δ*R)
    (hg : gap x (run g x) + gap (run g x) x ≤ 3 * n * δ * R) :
    dist x (run g x) ≤ ε * R := by
  obtain ⟨a, ha, h₁, h₂⟩ := safe.safe
  have tails := hx.trans ((Rapid.of_dist_le ho).trans (hx.symm.run g))
  have v := hg.trans (mul_le_mul_of_nonneg_right h₁ hR)
  have j := mul_le_mul_of_nonneg_right h₂ hR
  have h' : gap x (run g x) + gap (run g x) x ≤ a^3 * (c*R + (0 + c*R)) := by
    linear_combination v
  exact (tails.read ha h').trans (by linear_combination j)

/-- Allocate leakage on one mode. -/
abbrev Lit (M : Safe b.arch) (v w : AuxiliaryCompletion (.arch b s p) S X)
    (A : PMat (X ◇ M).post (X ◇ M).post) (d : ℝ) :=
  Bares (shell v.cell M.post) (shell w.cell M.post) A d

abbrev matchbox (M : Safe b.arch) (d : ℝ) (L : ℕ) (v w : AuxiliaryCompletion (.arch b s p) S X)
    (A : PMat (X ◇ M).post (X ◇ M).post) :=
  Trail (fun v w A => Lit M v w A d) L v w A

lemma fuse {d : ℝ} (hd : 0 ≤ d) {M : Safe b.arch} {L}
    (amp : Amp (b.env s p)) {w A} (h : matchbox M d L x w A) :
    Lit M x w A (L*d) :=
  .flight amp (ample_shell amp x.ample_cell _) hd
    (h.map (fun v => shell v.cell M.post) (MonoidHom.id _) (fun _ _ _ hv => hv))

abbrev drag (M : Safe b.arch) (π : ∀ i, X i ≃ X i) (i : ι) :
    (X ◇ M).post i ≃ (X ◇ M).post i :=
  (π i).prodCongr (.refl _)

omit [Mask.Full S] in
lemma shell_perm (M : Safe b.arch) (π : ∀ i, X i ≃ X i) :
    shell (AuxiliaryCompletion.cell (run (AdmissibleGate.perm π) x)) M.post =
      run (MatrixIso.perm (drag M π)) (shell x.cell M.post) := by
  have e : (MatrixIso.perm (drag M π) : X.post ◇ M.post ⇝ X.post ◇ M.post) =
      (MatrixIso.perm π : X.post ⇝ X.post) ⨷ (idG : M.post ⇝ M.post) := by rw [MatrixIso.perm_idG, MatrixIso.perm_par]
  rw [e, shell, shell, run_par, run_id]; rfl

omit [Mask.Full S] in
lemma Lit.move (law : LeakageLaw (b.env s p)) {M : Safe b.arch} {y A d}
    (h : Lit M x y A d) (π τ : ∀ i, X i ≃ X i) :
    Lit M (run (AdmissibleGate.perm π) x) (run (AdmissibleGate.perm τ) y)
      (fun i => Matrix.reindex (drag M τ i) (drag M π i) (A i)) d := by
  obtain ⟨v,w,e,m⟩ := law.relabel h.src h.tgt h.easy (drag M π) (drag M τ)
  rw [Lit, shell_perm, shell_perm]
  exact ⟨v,w,e,m.trans_le h.bound⟩

lemma lit_perm (amp : Amp (b.env s p)) (M : Safe b.arch) {y : AuxiliaryCompletion (.arch b s p) S X}
    (π : ∀ i, X i ≃ X i) :
    Lit M x y (fun i => (drag M π i).pmat ℂ)
      (dist (run (AdmissibleGate.perm π) x) y) := by
  have h := Bares.trivial amp (drag M π) (ample_shell amp x.ample_cell M.post)
    (ample_shell amp y.ample_cell M.post)
  rw [← shell_perm, shell, shell, dist_pack_right, AuxiliaryCompletion.dist_cell] at h
  exact h

abbrev DoubleRegister (M : Safe b.arch) := Safe.const _ Bool ◇ M

theorem Buffer.returnEstimate (amp : Amp (b.env s p)) {M : Safe b.arch}
    {n : ℕ} {c ε δ : ℝ} (safe : Buffer n c ε δ)
    {R} (hR : 0 ≤ R)
    (hx : Rapid x (AuxiliaryCompletion.o (.arch b s p) S X) (c*R) (δ*R))
    {A B} (ha : Lit M x x A (n * (δ*R))) (hb : Lit M x x B (n * (δ*R)))
    (u : X ◇ DoubleRegister M ⇝ X ◇ DoubleRegister M)
    (hu : ∀ᶠ i in b.U, u.mat i = (CompositeHeights.double (A i) (B i)).val)
    (ho : let o := AuxiliaryCompletion.o (.arch b s p) S (X ◇ DoubleRegister M)
          dist o (run u o) ≤ δ*R) :
    let y := x ⊠ AuxiliaryCompletion.o (.arch b s p) S (DoubleRegister M)
    dist y (run u y) ≤ ε * R := by
  apply safe.move hR _ u ho
  · obtain ⟨v,w⟩ := played_gap amp x.ample_cell ha hb u.toDoor hu
    refine le_trans (add_le_add w v) ?_
    exact le_of_eq (by ring)
  · rw [AuxiliaryCompletion.o_pair (C := .arch b s p) (A := X)]
    exact hx.pack_right _

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
