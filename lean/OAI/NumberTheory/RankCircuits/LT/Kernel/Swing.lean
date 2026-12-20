module

public import OAI.NumberTheory.RankCircuits.LT.Kernel.Sheet

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}

local notation "G" => GL2 (Ade K)

attribute [local instance] room_light

/-- Exchange amplitude and room on continuous bounded integrands. -/
lemma exchange (s : ℝ) [Fact (0 < s)] (F : G → G → ℂ)
    (c : Continuous (fun z : G × G => F z.1 z.2))
    (b : ∃ M : ℝ, ∀ g x, ‖F g x‖ ≤ M) (A : Amp G) :
    A (fun g => ∫ x, F g x ∂room K s) =
      ∫ x, A (fun g => F g x) ∂room K s := by
  obtain ⟨M,h⟩ := b
  exact A.integral_swap (Amp.dominated_of_bound c (fun _ _ => ⟨M,fun g _ => h g⟩))

/-- For periodic sheets, move a right translation between the variables
along the diagonal, under amplitude averaging. -/
lemma swing [Fact (0 < s)] (F : G → G → ℂ)
    (c : Continuous (fun z : G × G => F z.1 z.2))
    (p : ∀ γ x y, F (wall K s γ * x) (wall K s γ * y) = F x y)
    (b : ∃ M : ℝ, ∀ x y, ‖F x y‖ ≤ M) (A : Amp G) :
    (∫ x, A (fun g => F (x*g) x) ∂room K s) =
      ∫ x, A (fun g => F x (x*g⁻¹)) ∂room K s := by
  obtain ⟨M,h⟩ := b
  rw [← exchange s (fun g x => F (x*g) x)
      (c.comp ((continuous_snd.mul continuous_fst).prodMk continuous_snd))
      ⟨M,fun _ _ => h _ _⟩,
      ← exchange s (fun g x => F x (x*g⁻¹))
      (c.comp (continuous_snd.prodMk (continuous_snd.mul continuous_fst.inv)))
      ⟨M,fun _ _ => h _ _⟩]
  refine congrArg A (funext fun g => ?_)
  have c' : Continuous (fun x => F x (x*g⁻¹)) :=
    c.comp (continuous_id.prodMk (continuous_id.mul continuous_const))
  simpa using (slab K s).right c' (fun γ x => by rw [mul_assoc, p]) ⟨M,fun _ => h _ _⟩ g

/-- Soft amplitude: smooth with bounded sheet. -/
structure Soft (s : ℝ) (A : Amp G) : Prop where
  smooth : A.Smooth
  bound : ∃ M : ℝ, ∀ x y, ‖sheet s A x y‖ ≤ M

variable {A : Amp (GL2 (Ade K))}

lemma Soft.left [Fact (0 < s)] (a : Soft s A) (B : Amp G) : Soft s (B*A) := by
  obtain ⟨M,h⟩ := a.bound
  obtain ⟨b,S,-,e⟩ := B.bounded
  refine ⟨a.smooth.mul_left B, b*M, fun x y => ?_⟩
  rw [sheet_left s a.smooth]
  exact e.le (continuous_sheet s A (continuous_const.mul continuous_id) continuous_const)
    (le_trans (norm_nonneg _) (h 1 1)) (fun _ _ => h _ _)

/-- Allowed twist. No measure-preservation by the twist required. -/
structure Spin (s : ℝ) (σ : G → G) : Prop where
  cont : Continuous σ
  mul (x y) : σ (x*y) = σ x * σ y
  inv (x) : σ x⁻¹ = (σ x)⁻¹
  stable (γ) : ∃ δ, σ (wall K s γ) = wall K s δ

variable {σ : GL2 (Ade K) → GL2 (Ade K)}

lemma spin_of (s : ℝ) (e : σ = id ∨ ∃ j : K →+* K, σ = GL2.map (Ade.map j)) :
    Spin s σ := by
  rcases e with rfl|⟨j,rfl⟩
  · exact ⟨continuous_id,fun _ _ => rfl, fun _ => rfl, fun γ => ⟨γ,rfl⟩⟩
  let J := GL2.map (Ade.map j)
  refine ⟨continuous_map (Ade.continuous_map j), map_mul J, map_inv J,
    fun γ => ⟨(GL2.map j γ.1, γ.2), ?_⟩⟩
  rw [wall_apply, wall_apply, map_mul, map_scalar]
  have h : (Units.map (Ade.map j).toMonoidHom) (Ade.dial K s) = Ade.dial K s :=
    Ade.base_mapU_dial j s
  rw [map_zpow]
  refine congrArg₂ (· * ·)
    (congrArg (fun u => scalar (u ^ Multiplicative.toAdd γ.2)) h)
    (by ext <;> simp)

/-- Response of a soft carrier on a twisted diagonal. -/
def response (s : ℝ) (σ : G → G) (A : Amp G) : Amp G →ₗ[ℂ] ℂ :=
  Amp.atTest (fun g => ∫ x, sheet s A (x*g) (σ x) ∂room K s)

variable [Fact (0 < s)]

lemma response_eq (t : Spin s σ) (a : Soft s A) (B : Amp G) :
    response s σ A B = ∫ x, sheet s (B*A) x (σ x) ∂room K s := by
  obtain ⟨M,h⟩ := a.bound
  simp_rw [sheet_left s a.smooth]
  exact exchange s (fun g x => sheet s A (x*g) (σ x))
    (continuous_sheet s A (continuous_snd.mul continuous_fst) (t.cont.comp continuous_snd))
    ⟨M,fun _ _ => h _ _⟩ B

lemma response_read (t : Spin s σ) (a : Soft s A)
    {B : Amp G} {φ} (h : (B*A).Has φ) :
    response s σ A B = tr s σ φ := by
  rw [response_eq t a, tr, ← h.kernel_eq]
  rfl

lemma Spin.swing_sheet (t : Spin s σ) (a : Soft s A) {B : Amp G}
    (hB : B.push σ = B) :
    (∫ x, sheet s (B*A) x (σ x) ∂room K s) =
      ∫ x, sheet s (A*B) x (σ x) ∂room K s := by
  obtain ⟨M,h⟩ := a.bound
  simp_rw [sheet_left s a.smooth, sheet_right s a.smooth]
  have p γ x y : sheet s A (wall K s γ * x) (σ (wall K s γ * y)) =
      sheet s A x (σ y) := by
    obtain ⟨δ,e⟩ := t.stable γ
    rw [t.mul, e, sheet_row s A _ δ]
    exact sheet_col s A _ γ x
  rw [swing (s := s) (fun x y => sheet s A x (σ y))
    (continuous_sheet s A continuous_fst (t.cont.comp continuous_snd))
    p ⟨M,fun _ _ => h _ _⟩]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have c := continuous_sheet s A (continuous_const (y := x))
    ((continuous_const (y := σ x)).mul continuous_id'.inv)
  have eqn := B.push_apply t.cont c
  rw [hB] at eqn
  simp only [t.mul, t.inv]
  exact eqn.symm

lemma response_cyclic (t : Spin s σ) (a : Soft s A) {B : Amp G}
    (hc : Commute B A) (hB : B.push σ = B) (C : Amp G) :
    response s σ A (B*C) = response s σ A (C*B) := by
  rw [response_eq t a, response_eq t a, mul_assoc, mul_assoc, hc.eq, ← mul_assoc C]
  exact t.swing_sheet (a.left C) hB

end OAI.NumberTheory.RankCircuits.LT.Kernel
