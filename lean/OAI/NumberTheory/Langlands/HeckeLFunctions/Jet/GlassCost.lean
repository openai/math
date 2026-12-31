module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Figures
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormPoleBasic

/-!
# Cut cost bound gives sweeps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open ArithmeticIntersections Arith
open scoped Ac
open ED Scope
variable {C : Ac.{0}} [Tensor C] {S : Scope C} {H K X Y : C}
  {k : Type} [Field k] [Algebra K0 k] {k₀ : Scalars C k}
  {B : Type} [CommRing B] [Algebra k B]
  (L : S.sys.Loader S.sys H) (M : S.sys.Loader S.sys K)
  [Division] {ι : Type} [Fintype ι]
  {R R' : Arith} {P : S.Paint R} {P' : S.Paint R'}
  (a : Device P X ι) (q : Key k₀ B S X)

/-- Moving image cut admits a cost bound on any step. -/
def Guides (w : Shape S H X ι) : Prop :=
  ∀ U V b, gap (w U) (S.pull (L.arr (q.op b)) (w V)) ≤ (a.stall q).cost U V b

omit [Algebra K0 k] in
theorem Device.stall_act (b : B) : (a.stall q).act b = q.action P b := rfl

variable {L M q a} {w : Shape S H X ι} {p : Framed k ι B}

theorem Guides.shines (g : Guides L a q w) (h : a.Mounts q p) : Shines L q p w := by
  intro U V f
  apply gap_eq_zero.mp
  refine le_antisymm ((g U V _).trans ?_) (gap_nonneg ..)
  have eq : (a.stall q).pull U V (p.eval f) = R.gen.map (a.A.map f) := by
    rw [Stall.pull, Device.stall_act, ← h.reads, Gauge.op]
    change (a.g.e U).hom ≫ₐ _ ≫ₐ (a.g.e V).inv = _
    simp
  rw [Stall.cost, eq, Form.pole_eq_zero.mpr ?_, ENNReal.toReal_zero]
  exact (Bundle.integral_form ..).mpr (Bundle.integral_map ..)

omit [Algebra K0 k] in
theorem Guides.sweeps {b : Device P' X ι} {e : Shape S K X ι}
    (g : Guides L a q w) (k : Guides M b q e) (c : L.Commute M)
    {m : ℝ} (hh : S.sys.mass H = m) (hk : S.sys.mass K = m) :
    Sweeps (a.stall q) (b.stall q) m (overlap L M w e) := by
  intro U V u
  let f : IsoA (S.i X) (S.i X) :=
    { hom := q.op u
      inv := q.op ↑u⁻¹
      hom_inv := by rw [← Mor.mul_def, ← map_mul, Units.inv_mul, map_one]; rfl
      inv_hom := by rw [← Mor.mul_def, ← map_mul, Units.mul_inv, map_one]; rfl }
  refine (pane_rank L M c f (w U) (w V) (e U) (e V)).trans ?_
  rw [hh, hk, ← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add (g U V u) (k U V u))
    ((S.sys.mass_nonneg H).trans_eq hh)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
