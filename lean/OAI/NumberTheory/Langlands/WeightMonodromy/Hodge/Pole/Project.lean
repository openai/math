module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Chip
import OAI.NumberTheory.Langlands.Tower.AinfOps

/-!
# Projecting shots

Each shot gives equations for all rows. Postcompose with a projection v
on the input side; then use a single block of output rows for the clean
shot, plus the witnessing row for the shot with a hit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands.FF ArithmeticGeometry.Langlands.Sen.CC Filter

variable {p : ℕ} [Fact p.Prime]
variable {B : Blocks p} {s : Stage} {ε : ℝ} {J d : ℕ}
    {I Z : Type} [Fintype I] {W : I → AinfC p}

local notation "A" => AinfC p

def substMatrix (W : I → A) (v : I → Matrix B.X Z A) : Matrix B.X Z A :=
  ∑ j, W j • v j

namespace Shot

variable {D : Scene p s J} (r : Shot B D d W)
    (v : I → Matrix B.X Z (AinfC p))

def project (x : D.drift.T.X) (h : AbsGal ℚ) : Matrix B.X Z A :=
  ∑ j, r.x x j * (ρ B h * v j)

lemma analytic (h : AbsGal ℚ) (i k) :
    D.drift.T.AinfFn (fun x => r.project v x h i k) := by
  simp only [project, Matrix.sum_apply]
  exact Tower.AinfFn.sum fun _ _ => Tower.AinfFn.sum fun _ _ =>
    (r.analyticX _ _ _).mul (.const _)

variable [Theory] [WittData]

lemma project_terminal (t : D.trial.U) (h : AbsGal ℚ) :
    Near s .terminal (r.project v t h)
      (r.y t • (ρ B (here (D.trial.gt t)*h) * substMatrix W v)) := by
  rw [project, substMatrix, map_mul, Matrix.mul_sum, Finset.smul_sum]
  apply Near.sum
  intro j _
  rw [Matrix.mul_smul, smul_smul, Matrix.mul_assoc, ← Matrix.smul_mul]
  exact (r.terminal t j).mul_right _

lemma project_center (a : I) (ha : ∀ j, j ≠ a → r.err j = 0) (h : AbsGal ℚ) :
    Near s .center (r.project v D.trial.c h)
      ((p ^ feeY s * r.α) • (ρ B (here D.trial.gc * h) * substMatrix W v) +
        (p : A) ^ (s.b-d) • (r.err a * ρ B (here D.trial.gc * h) * v a)) := by
  have hsum (M : Matrix B.X B.X A) : ∑ j, r.err j * M * v j = r.err a * M * v a :=
    Finset.sum_eq_single_of_mem _ (Finset.mem_univ a) fun j _ hj => by
      rw [ha j hj, Matrix.zero_mul, Matrix.zero_mul]
  rw [project, substMatrix, map_mul, Matrix.mul_sum, ← hsum,
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Near.sum
  intro j _
  have hh := (r.centerX j).mul_right (ρ B h * v j)
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul] at hh
  rw [Matrix.mul_smul, smul_smul]
  simpa only [Matrix.mul_assoc] using hh

end Shot

namespace Volley

variable {a : I} {i : B.X} (V : Volley B s ε d W a i)
    (v : I → Matrix B.X Z (AinfC p))

def shot : B.U → Shot B V.scene d W
  | some _ => V.first
  | none => V.second

def block (i : B.X) (c : B.U → A) : Matrix B.U B.Y A :=
  Matrix.of fun u j => if j = u.getD i.2 then c u else 0

lemma smul_block (c : B.U → A) (m : A) :
    m • block i c = block i (fun u => m * c u) := by
  ext u j
  simp [block]

lemma block_mul (c : B.U → A) (g : AbsGal ℚ) (M : Matrix B.X Z A) (u j) :
    (block i c * ((trialRules p).row i.1 g * M)) u j =
      (c u • (ρ B g * M)) (i.1, u.getD i.2) j := by
  rw [Matrix.mul_apply]
  simp only [block, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rfl

def offer : Offer V.scene.drift B Z where
  y x _ := block i (fun u => (V.shot u).y x)
  z x h := Matrix.of fun u j => (V.shot u).project v x h (i.1, u.getD i.2) j
  analyticY _ u j := by
    by_cases hj : j = u.getD i.2
    · simpa only [block, Matrix.of_apply, ite_eq_left hj] using (V.shot u).analyticY
    · simp only [block, Matrix.of_apply, ite_eq_right hj]
      exact .const _
  analyticZ h u j := (V.shot u).analytic v h _ j

/-- Center error row before postcomposition. -/
def err : Matrix Unit B.X A := Matrix.of fun _ => V.second.err a i

variable [Theory] [WittData]

lemma can (defect : Matrix Unit Z A → Prop)
    (hf : ∀ g, defect (V.err * ρ B g * v a)) :
    (trialRules p).can s ((trialRules p).Terminal B s ε i.1 (substMatrix W v))
      ((trialRules p).Center B s ε d defect) := by
  refine ⟨_, _, V.offer v, V.scene.denom, V.scene.contact.ge, V.scene.dc, V.scene.dt,
    ?center, ?terminal⟩
  case terminal =>
    intro t
    refine ⟨block i (fun u => (V.shot u).y t), fun h =>
      ⟨fun _ _ => Close.refl _, fun u j => ?_⟩⟩
    rw [Matrix.mul_assoc, block_mul]
    exact (V.shot u).project_terminal v t h _ j
  case center =>
    intro h
    let g := here V.scene.trial.gc * h
    refine ⟨block i (fun u => (V.shot u).α),
      (trialRules p).row i.1 g * substMatrix W v, V.first.α, _,
      V.anchor, hf g, ?_, fun u j => ?_, fun u j => ?_⟩
    · ext u j
      simp [block, shot, Matrix.one_apply, eq_comm]
    · rw [smul_block]
      change Close s .center (if j = u.getD i.2 then (V.shot u).y V.scene.trial.c else 0)
        (if j = u.getD i.2 then p ^ feeY s * (V.shot u).α else 0)
      split
      · exact (V.shot u).centerY
      · exact .refl _
    · rw [smul_block, Matrix.add_apply, block_mul]
      have hmiss : ∀ k, k ≠ a → (V.shot u).err k = 0 := by
        cases u
        · exact V.miss
        · exact fun k _ => V.clean k
      have herr :
          (Matrix.single (none : B.U) () (1 : A) * (V.err * ρ B g * v a)) u j =
            ((V.shot u).err a * ρ B g * v a) (i.1, u.getD i.2) j := by
        rw [Matrix.mul_apply, Fintype.sum_unique]
        cases u
        · simp [Matrix.single]
          rfl
        · simp [shot, V.clean, Matrix.single]
      rw [Matrix.smul_apply _ (Matrix.single _ _ _ * _), herr]
      exact (V.shot u).project_center v a hmiss h _ j

end Volley

lemma witness {M : Matrix Unit B.X A} {k : B.X} (hk : short s ε (M () k))
    (g : AbsGal ℚ) :
    ∃ v : Matrix B.X Unit A, short s ε ((M * ρ B g * v) () ()) := by
  refine ⟨ρ B (g⁻¹) * Matrix.single k () (1 : A), ?_⟩
  rw [Matrix.mul_assoc, ←Matrix.mul_assoc (ρ B g), ←map_mul, mul_inv_cancel, map_one,
    Matrix.one_mul, Matrix.mul_apply]
  simpa [Matrix.single] using hk

lemma challengeW [Theory] [WittData] {i : B.X} (V : Volley B s ε d (fun _ => 1) () i)
    (δ : ℝ) (hd : δ * s.b ≤ d) (hle : d ≤ s.kx) :
    (trialRules p).ChallengeW B s ε δ := by
  refine ⟨i.1, d, hd, hle, ?_⟩
  rw [show (1 : Matrix B.X B.X A) = substMatrix (fun _ : Unit => 1) (fun _ => 1) from
    by simp [substMatrix]]
  apply V.can
  intro g
  rw [Matrix.mul_one]
  obtain ⟨k,hk⟩ := V.hit
  exact witness (M := V.err) (k := k) hk g

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
