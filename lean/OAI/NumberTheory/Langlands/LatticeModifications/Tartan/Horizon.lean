module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tartan.Settling
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Deal
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Patch

/-! Meshes and a.e. invariance for arithmetic Exchange chambers. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Tartan

open Filter _root_.Topology Set _root_.MeasureTheory

open DG
open scoped Ac
open ArithmeticIntersections Arith Supply Solo Pair Pair.Illum Exchange Exchange.Borealis Plaza

set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}

/-- Family of geometric meshes is nonempty on every plaque. -/
theorem nonempty (Ω : Anchor.Plaque S) :
    ∃ π : ℕ → Finpartition Ω, Mesh π := mesh_exists Ω

variable (C : Worth.Patch S)

private theorem fee_bound (r : ℝ) :
    ∃ c : ℝ, ∀ a, |C.area a * r| ≤ (Offset.Haar S.n k S.b).real a * c := by
  refine ⟨|r|, fun a => ?_⟩
  rw [abs_mul, abs_of_nonneg (C.area_nonneg a)]
  exact mul_le_mul_of_nonneg_right (measureReal_mono (C.crop_le a) a.finite) (abs_nonneg _)

variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}
  [Reamp.{0}] [Serre.Available.{0}] {I : Type}
  [Db.Law]
  {U : UFrame I} (H : Plaza.Station W U)
  {c : Seal.Mode} {e : H.spool} (y : H.Y c e) (x : H.X c e)

private theorem gauge : Metered (H.dealAt C.area y x) :=
  fun _ _ => fee_bound C _

/-- For reading: assume this exact deal plays. Then all of its primitive and batch
deficits tend to zero on every geometric mesh of every mask; in particular every
pair of good booths has the Hub fineness hypothesis. -/
theorem horizon (plays : (H.dealAt C.area y x).Plays H.bank) :
    Settles (H.dealAt C.area y x) ∧ Settles (H.dealAt C.area y x).batch :=
  ⟨settles (gauge C H y x) plays.good, settles (gauge C H y x).batch plays.batch⟩

/-- On lit charges, a.e.-equal masks give identical color. -/
theorem immaterial (ok : (H.dealAt C.area y x).batch.Accounts H.bank)
    {ψ : y.hall.cat → ℂ} {χ : x.hall.cat → ℂ}
    (litY : Deal.Lit H.bank y.hall ψ) (litX : Deal.Lit H.bank x.hall χ)
    {a b : Anchor.Plaque S} (eq : (a : Set _) =ᵐ[Offset.Haar S.n k S.b] (b : Set _)) :
    (H.dealAt C.area y x).color H.bank a ψ χ = (H.dealAt C.area y x).color H.bank b ψ χ :=
  same_color (gauge C H y x) ok eq litY litX

end OAI.NumberTheory.Langlands.LatticeModifications.Tartan
