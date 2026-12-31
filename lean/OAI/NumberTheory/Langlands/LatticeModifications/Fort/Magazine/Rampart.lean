module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fort.Magazine
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.CanPawn

/-!
# The pawn capability at one fixed diadem and crown

Price itself is the admissibility condition on the wage axis. Whoever
chooses the rigs and vertical fees, at all depths, we can scale by the
diadem multiples already.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fort.Magazine

open Filter Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Author
open scoped _root_.Topology

private lemma inflate (W : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ (N : ℕ → ℕ+) (ε : ℕ → ℚ), (∀ i, 0 ≤ ε i) ∧
      Tendsto ε UFrame.omega.f (𝓝 0) ∧
      ∀ i, W ≤ (ε i : ℝ) * (N i * d) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (W / d)
  refine ⟨fun i => ⟨i+1,Nat.succ_pos _⟩, (fun i => n / (i + 1)), ?_, ?_, ?_⟩
  · intro i
    positivity
  · apply Tendsto.mono_left _ UFrame.omega_le_atTop
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop)
  · intro i
    change W ≤ (↑((n : ℚ) / _) : ℝ) * (↑(i+1) * d)
    push_cast
    rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    exact (div_lt_iff₀ hd).mp hn |>.le


variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {o : Foundry B S} {s : o.Shop}
  {m : Actual B p} {H : Fleet B.rates p} {h : m.Warranty s l H}
  {I : Type} {U : UFrame I} {b : Album h.tape U}

variable {x : b.Snap} {z : g.Tags} {G : Face} {j : ℕ}
    {sh : ∀ i, (b.run.wide i).Shade (b.run.years i).lamp}

abbrev photo (M : Magazine g) (x : b.Snap) (z : g.Tags) (G : Face) (j : ℕ) :
    x.Photo where
  j := j
  g := G
  B := (M.k.table z).forecourt
  stage := (M.k.table z).plain G (x.t.sched.paint G)

theorem Stocked.canPawn [Serre.Available.{0}]
    {D : Daylight S} {c : Census} {M : Magazine g}
    {r : KH.Ribbon m.outpost S} {a A}
    (st : M.Stocked D c x.t G z r A)
    (L : Fortified D c h) (eq : b.H = H)
    (placed : Positioned g x z G j sh)
    (pos : 0 < a) (lt : a < A) :
    Palm.CanPawn (narrow b (fun _ => r)) a
      (fun X => ((M.photo x z G j).till X).deposit)
      b.run.buttons (fun _ => S.clock.totalDim) (fun n X v => M.Prices n X v.val) := by
  intro X v price
  obtain ⟨N,ε,nonneg,limit,le⟩ := inflate b.W M.D.A.positive
  let R : M.Fire := ⟨UFrame.omega, ε, X ∘ N, fun i => (v (N i)).val⟩
  have load : R.Loaded b.W := ⟨nonneg, limit, fun i => ⟨_, price _, le i⟩⟩
  refine ⟨⟨sh, UFrame.omega, A, ε, N⟩, st.fitsPawn load L eq placed pos lt
    (inferInstanceAs UFrame.omega.CI), ?_⟩
  intro i
  rw [mul_assoc]
  exact le i

end OAI.NumberTheory.Langlands.LatticeModifications.Fort.Magazine
