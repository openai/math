module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ShapeBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.PreparationOrder
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.GateComparison

/-!
Operands and job format in arithmetic syntax, with title gates as inputs.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds

open FourierGates VolumeComparison Seating OAI.NumberTheory.Transcendence.Schanuel.Presentation Filter

variable {K : Type} [Field K] [Digit]
    {P : SeedTable} {Y : Type} [Alphabet Y] [AddCommGroup Y]

def render (m : ArithmeticPlans ℕ) (ℓ : PrescribedBranch K)
    (g : m.GateEvaluation P (Fleet Bool K))
    (d : SeedPreparation P Y) (q : Probe Y) (J t : ℝ) : Job K where
  toPrescribedBranch := ℓ
  X := m.table (Y × d.W) d.pile
  A := m.render g d.meal
  D := m.render g (d.ref q J t)

variable {m : ArithmeticPlans ℕ} {ℓ : PrescribedBranch K} {g : m.GateEvaluation P (Fleet Bool K)}
    {d : SeedPreparation P Y} {q : Probe Y} {J t : ℝ}

lemma render_all {F : ∀ X : Reg ℕ, Fleet Bool K X → Prop}
    (h : ∀ z, F _ (g z)) :
    (render m ℓ g d q J t).Both F :=
  ⟨ArithmeticPlans.all_render _ _ h _, ArithmeticPlans.all_render _ _ h _⟩

lemma render_known : (render m ℓ g d q J t).D.gates = [] := by
  have : (render m ℓ g d q J t).D.All (fun _ _ => False) :=
    ArithmeticPlans.all_known ..

  exact List.eq_nil_iff_forall_not_mem.mpr (Seed.all_iff.mp this)

def large (n : ℕ) (r : Recipe) (J t B : ℝ) : Prop :=
  let f := shape r.menu
  let g := shape (r.refMenu J t)
  f.depth ≤ n ∧ f.bound ≤ n ∧ g.depth ≤ n ∧ g.bound ≤ n ∧ B + size r.pile ≤ n

omit [Digit] in
lemma eventually_large (r : Recipe) (J t B : ℝ) :
    ∀ᶠ n in atTop, large n r J t B := by
  simp only [large, eventually_and]
  repeat' apply And.intro
  all_goals first | apply eventually_ge_atTop |
    exact tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)

structure Capacity (m : ArithmeticPlans ℕ) (n : ℕ) : Prop where
  page (X : Type) [Alphabet X] {B : ℝ} (h : width X ≤ B * Real.log m.k) :
    Crew VolumeComparison.tick atTop m.k (signal m.k n) B (m.row X)
  mode : Crew VolumeComparison.tick atTop m.k (signal m.k n) 1 m.M

lemma render_form {n D : ℕ} {B : ℝ} (hk : 0 < m.k)
    (hc : Capacity m n)
    (hd : large D d.recipe J t B) (hw : width (Y × d.W) ≤ B * Real.log m.k) :
    (render m ℓ g d q J t).Form m.k n D := by
  obtain ⟨a,b,c,e,f⟩ := hd
  refine ⟨((hc.page _ hw).prod (crew_modes m hc.mode d.pile)).mono ?_,
    (shape_render m g hk d.meal).depth_eq.le.trans a,
    (shape_render m g hk (d.ref q J t)).depth_eq.le.trans c,
    Digit.val, Digit.prime.one_lt,
    (format_render m g hk d.meal).tepid.mono (mul_le_mul_of_nonneg_right b hk.le),
    (format_render m g hk (d.ref q J t)).tepid.mono (mul_le_mul_of_nonneg_right e hk.le)⟩
  rw [mul_one]
  exact f

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds
