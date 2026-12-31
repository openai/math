module

public import OAI.ArithmeticGeometry.Langlands.FF.Scalar
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Relative
import OAI.ArithmeticGeometry.Langlands.FF.GaloisLog
import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Double

/-!
# Period data

`IsPeriod` bundles the properties we need of an interpolating period:
good on the plus annulus, eigenvector, two-parameter vanishing on the
circle.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open ArithmeticGeometry.Langlands.FF

variable {p : ℕ} [Fact p.Prime]

namespace Family.Path

variable [Theory] {Y : Type} [Nonempty Y] {S : Family p Y}

/-- Period of weight `w`. -/
structure IsPeriod (u : S.Path) (w : ℕ) (f : Y → Plus p) : Prop where
  good : S.Good f
  eigen (y) : B.frob p _ (f y) = p ^ w * f y
  joint : S.Joint u.param w (fun y => Frame.circle (f y))

namespace IsPeriod

variable {u : S.Path} {w : ℕ} {f g : Y → Plus p}

lemma add (hf : u.IsPeriod w f) (hg : u.IsPeriod w g) :
    u.IsPeriod w (fun y => f y + g y) where
  good := hf.good.add hg.good
  eigen y := by simp only [map_add, hf.eigen, hg.eigen, mul_add]
  joint := (hf.joint.add hg.joint).congr (fun y => (map_add _ _ _).symm)

lemma mul (hf : u.IsPeriod w f) (h : S.Good g)
    (hg : ∀ y, B.frob p _ (g y) = g y) :
    u.IsPeriod w (fun y => f y * g y) where
  good := hf.good.mul h
  eigen y := by simp only [map_mul, hf.eigen, hg, mul_assoc]
  joint := (hf.joint.mul (h.res _)).congr (fun y => (map_mul _ _ _).symm)

variable [S.Full]

lemma zero : u.IsPeriod w (fun _ => 0) where
  good := good_const _
  eigen y := by simp
  joint := by simp only [map_zero]; exact joint_zero

lemma sum {ι : Type*} (t : Finset ι) (v : ι → Y → Plus p)
    (h : ∀ i ∈ t, u.IsPeriod w (v i)) :
    u.IsPeriod w (fun y => ∑ i ∈ t, v i y) := by
  have hh : u.IsPeriod w (∑ i ∈ t, v i) :=
    Finset.sum_induction _ _ (fun _ _ => add) zero h
  convert hh using 1
  ext y
  rw [Finset.sum_apply]

lemma mul_scalar (hf : u.IsPeriod w f) (a : ℚ_[p]) :
    u.IsPeriod w (fun y => f y * algebraMap _ _ a) :=
  hf.mul (good_const _) (fun _ => AlgEquiv.commutes _ _)

end IsPeriod
end Family.Path

open Filter Topology

namespace Frame

open ArithmeticGeometry.Langlands

variable [Theory] {ι : Type} [Fintype ι] [DecidableEq ι]
variable (ρ : Gp p →* Matrix ι ι ℚ_[p]) {w : ℕ} (b : Frame ρ w)

section
variable {Y : Type} [Nonempty Y] {S : Family p Y}
  (u : S.Path) {U : Set (Twist p)} (d : Twist.Center S u.g U)

/-- Recentered family. -/
private def move : S.Path := ⟨d.action, d.good u.ok⟩

local notation "t₀" => t p (Cp p)

private def matrix (y : Y) : Matrix ι ι (Plus p) :=
  b.ratio ((move u d).g y) * (ρ (d.σ y)⁻¹).map (algebraMap _ _)

omit [Nonempty Y] in
private lemma cross_matrix (hn : ∀ g ∈ U, b.Nice g)
    (y : Y) (σ : Gp p) (hy : u.g y = Twist.gal σ) :
    matrix ρ b u d y = t₀ .allPlus ^ w • (ρ σ).map (algebraMap _ _) := by
  have hx : (move u d).g y = Twist.gal (σ * d.σ y) := by rw [map_mul, ← hy]; rfl
  rw [matrix, (hn ((move u d).g y) (d.mem y)).gal _ hx, smul_mul_assoc, ← Matrix.map_mul, ← map_mul,
    mul_assoc, mul_inv_cancel, mul_one]

private lemma param_move [S.Full] :
    ∃ e, S.Good e ∧ ∀ y, (move u d).param y = u.param y * e y := by
  refine ⟨_, d.part.good (fun i => algebraMap _ (Circle p) (cycloQ ℚ_[p] p (d.correction i))),
    fun y => ?_⟩
  change (u.g y * Twist.gal _).mapB _ (t₀ _) = _
  rw [Twist.mapB_mul, Twist.mapB_gal, smul_t, map_smul, Algebra.smul_def, mul_comm]
  rfl

private lemma matrix_period [S.Full] [Theta] [TLaws]
    (hd : ‖(move u d).delta - 1‖ < 1) (ha : b.Agreement (move u d))
    (hn : ∀ y, b.Nice ((move u d).g y)) (i j : ι) :
    u.IsPeriod w (fun y => matrix ρ b u d y i j) := by
  obtain ⟨_, he, hm⟩ := param_move u d
  simp only [matrix, Matrix.mul_apply, Matrix.map_apply]
  refine Family.Path.IsPeriod.sum _ _ fun k _ => ?_
  refine Family.Path.IsPeriod.mul ?_ ?_ (fun _ => AlgEquiv.commutes _ _)
  · exact ⟨b.good_ratio _ hd hn i k, fun y => (hn y).eigen i k,
      (b.joint_ratio _ hd ha hn i k).mono he hm⟩
  · exact d.part.good (fun a => algebraMap _ _ (ρ (d.correction a)⁻¹ k j))

end

include b

/-- The matrix of periods. -/
theorem periods [Theta] [TLaws] [ScalarTheory] (hw : w ≠ 0) :
    ∃ r > (0 : ℝ),
      ∀ {Y : Type} [Nonempty Y] {S : Family p Y} [S.Full] [Perfectoid p S.R]
        (u : S.Path), (∀ y, (u.g y).width ≤ r) →
      ∃ M : Y → Matrix ι ι (Plus p),
        (∀ i j, u.IsPeriod w (fun y => M y i j)) ∧
        ∀ y σ, u.g y = Twist.gal σ →
          M y = t p (Cp p) .allPlus ^ w • (ρ σ).map (algebraMap _ _) := by
  obtain ⟨V, hV, ha⟩ := b.agreement_near hw
  let U := {g | g ∈ V ∧ b.Nice g ∧ ‖g.delta - 1‖ < 1/2}
  have hU : U ∈ 𝓝 1 :=
    inter_mem hV (b.eventual_nice.and (Twist.eventual_delta (by norm_num : (0:ℝ) < 1/2)))
  obtain ⟨r, hr, center⟩ := Twist.center hU
  refine ⟨r, hr, ?_⟩
  intro Y _ S _ _ u hu
  obtain ⟨d⟩ := center S u.g u.ok hu
  have mem (y) : (move u d).g y ∈ U := d.mem y
  exact ⟨matrix ρ b u d, matrix_period ρ b u d
    ((move u d).delta_lt (by norm_num : (1:ℝ)/2 < 1) (fun y => (mem y).2.2.le))
    (ha _ _ (fun y => (mem y).1)) (fun y => (mem y).2.1),
    cross_matrix ρ b u d (fun _ h => h.2.1)⟩

end Frame
end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
