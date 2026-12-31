module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Harbor
public import OAI.NumberTheory.Langlands.GradeSeq

/-!
# Basic schedule of layouts

An arithmetic state lives in a Bay: one sequence of graded-window
systems with marker weights and labels. Resident layouts at a width
can be used for reading all page probes (via a Routing).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open ArithmeticGeometry.Langlands

open Filter

structure Bay (r : Run) where
  /-- Broad window width. -/
  W₁ : ℕ → PosReal
  /-- Active grading system. -/
  S : GradeSeq.{0} UFrame.omega
  /-- Marker weights. -/
  B : Batch.{0} UFrame.omega
  /-- For each request g, actual base labels near g. -/
  γ (i : ℕ) (g : AbsGal r.P.F) (m : B.shares i) : AbsGal r.P.F
  near (i g m) (s : Bool) (k : r.C.Ax) :
    Word.mk 1 ((r.P.sheet s).a (γ i g m) k) = Word.mk 1 ((r.P.sheet s).a g k)

namespace Bay

variable {r : Run} (b : Bay r)

abbrev Mark (i : ℕ) : Type := b.B.shares i

theorem near_basis (i : ℕ) (m : b.Mark i) (s : Bool) (k l : r.C.Ax) :
    Word.mk 1 ((r.P.sheet s).a (b.γ i ((r.P.sheet s).basis k) m) l)
      = if l = k then 1 else 0 := by
  rw [b.near, Sheet.a_basis, Pi.single_apply]
  split <;> simp

/-- Actual marker label at a harbor. -/
def label (i : ℕ) (θ : Harbor r.P) (m : b.Mark i) : AbsGal r.P.F :=
  r.P.loc.galMap θ.h * b.γ i θ.g m

/-- Layout available at a width (patches will be Full). -/
def Resident (w : ℕ → PosReal) (θ : r.Ship) : Prop :=
  ∀ᶠ i in UFrame.omega.f,
    (b.W₁ i).val ≤ (w i).val * (2 ^ (r.t i ^ 30) * (r.P.Q : ℝ) ^ (θ i).j)

theorem resident_W₁ (θ : r.Ship) : b.Resident b.W₁ θ := by
  apply Eventually.of_forall
  intro i
  refine le_mul_of_one_le_right (b.W₁ i).property.le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ ?_))
  exact_mod_cast (one_lt_resCard r.P.L).le

theorem Resident.mono {b : Bay r} {w v : ℕ → PosReal} {θ : r.Ship}
    (h : b.Resident w θ) (hv : ∀ᶠ i in UFrame.omega.f, (w i).val ≤ (v i).val) :
    b.Resident v θ := by
  filter_upwards [h, hv] with i hi hi'
  exact hi.trans (mul_le_mul_of_nonneg_right hi' (by positivity))

end Bay

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
