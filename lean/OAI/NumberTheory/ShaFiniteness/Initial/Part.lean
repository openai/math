module
public import OAI.NumberTheory.ShaFiniteness.Initial.SendB
public import OAI.NumberTheory.ShaFiniteness.Op.Clear

/-!
# Local branch representatives
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Setup
open OAI.NumberTheory.RankCircuits NSA Square Growth

set_option synthInstance.maxSize 4096

open Classical
variable (u : Setup) {p : Nat.Primes}

@[internal] def focus (v : FinEmb u.d.K p) (A : u.params.branch) :
    u.params.localMat (std p) := ★(fun w => if w = v then A else 0)

def part (v : FinEmb u.d.K p) (A : u.d.Bop) := u.focus v (u.sendB A)

theorem at_apply {v : FinEmb u.d.K p} {A : u.d.Bop}
    (h : A.IntegralAt v) (σ : u.params.k.Gal) :
    ★[M := u.sendB A](∀ i j, ‖v (σ (M σ i j))‖ ≤ 1) := by
  obtain ⟨τ,rfl⟩ := u.br_surj σ
  have a := u.send_at (h τ)
  rw [←u.sendB_apply] at a
  standardize with a; exact a

theorem part_ok {v : FinEmb u.d.K p} {A : u.d.Bop} (h : A.IntegralAt v) :
    u.params.OkLocal (u.part v A) := by
  have a := u.at_apply h
  unfold part
  standardize with a
  intro w σ i j
  dsimp only
  split; subst w; exact a ..
  simp

theorem atPrime_ok {A : u.d.Bop} (h : ∀ v : FinEmb u.d.K p, A.IntegralAt v) :
    u.params.OkLocal (u.params.atPrime (std p) (u.sendB A)) := by
  have a : ∀ v : u.params.k.fin (std p), ∀ σ : u.params.k.Gal,
      ★[M := u.sendB A](∀ i j, ‖v (σ (M σ i j))‖ ≤ 1) := by
    intro v σ
    obtain ⟨w,rfl⟩ := u.std_fin p v
    have a := u.at_apply (h w) σ
    standardize with a; exact a
  standardize with a; exact a

theorem at_inertia {v : FinEmb u.d.K p} {A : u.d.Bop} (h : A.BlockConst v)
    (g σ : u.params.k.Gal) :
    ★[M := u.sendB A](IsInertia v g → M (g * σ) = M σ) := by
  obtain ⟨k,rfl⟩ := u.br_surj g
  obtain ⟨τ,rfl⟩ := u.br_surj σ
  by_cases e : IsInertia v k
  · have b : u.d.Block v (k*τ) τ := by simpa [Script.Block]
    have a := congrArg u.send (h _ _ b)
    rw [←u.sendB_apply, ←u.sendB_apply] at a
    standardize with a; exact fun _ => a
  · standardize; exact fun hk => (e hk).elim

theorem part_coherent {v : FinEmb u.d.K p} {A : u.d.Bop} (h : A.BlockConst v) :
    ★[M := u.part v A](∀ w g σ, IsInertia w g → M w (g * σ) = M w σ) := by
  have a := u.at_inertia h
  unfold part
  standardize with a
  intro w g σ i
  dsimp only
  split
  · subst w; exact a g σ i
  · rfl

theorem clear (p : Nat.Primes) {A : u.d.Bop} (h : A.Rat) :
    ∃ d, 0 ≤ d ∧ ∀ v : FinEmb u.d.K p, (u.d.lift (u.d.pow p d) * A).IntegralAt v := by
  choose d nd k using fun σ => (h σ).exists_integralAt p
  obtain ⟨e,b⟩ := (Set.finite_range d).bddAbove
  refine ⟨e,(nd 1).trans (b (Set.mem_range_self 1)), fun v σ => ?_⟩
  have le : 0 ≤ e - d σ := sub_nonneg.mpr (b (Set.mem_range_self σ))
  change (Op.qpow u.d.n p e * A σ).IntegralAt _
  rw [←sub_add_cancel e (d σ), Op.qpow_add, mul_assoc]
  exact ((Op.good_qpow _ p le).integral.integralAt _).mul (k σ _)

theorem factor (v : FinEmb u.d.K p) {A : u.d.Bop} (h : A.Rat) (d : ℝ) :
    u.params.atPrime (std p) (u.sendB (u.d.lift (u.d.pow p d) * A)) * u.focus v 1 =
    u.params.atPrime (std p) (u.sendB (u.d.lift (u.d.pow p d))) * u.part v A := by
  rw [u.sendB_mul _ (fun σ => (h σ).supp)]
  · unfold part
    have f := u.params.finite
    standardize with f
    funext w σ
    by_cases e : w = v <;> simp [e]
  · exact fun _ => (Op.rat_qpow _ _ _).supp

end OAI.NumberTheory.ShaFiniteness.Init.Setup
