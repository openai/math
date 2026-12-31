module

public import OAI.NumberTheory.Langlands.LatticeModifications.ToriPin
public import OAI.NumberTheory.Langlands.LatticeModifications.Pose
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.LatticeModificationsWindow

/-! # Shifting a CM pose -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open _root_.OAI.NumberTheory.Langlands.Witt MGL Tori

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

/-- Needed compatibility of gauges for displacement by invariant `D`. -/
def Pins (l : S.Scope p) : Prop :=
  ∀ D, shift l.perm D = D →
    ∃ j : l.J, l.localize j = l.part D ∧ l.field.gauge j = dg (powv pu D)

lemma Quake.IsPose.mark [DiagLaw] {q : l.Quake} {c D B d x}
    (hx : q.IsPose c D B d x) (h : GoodD l.perm c D) {R}
    (hR : Tori.shift l.perm R = R)
    {j} (hj : l.field.gauge j = dg (powv pu R)) :
    q.IsPose c (D+R) B (l.view d (1,j,1)) (x.window (1,j,1)) := by
  refine ⟨?_, hx.aux, congrArg (l.view · (1,j,1)) hx.label⟩
  intro s i
  change l.field.gauge j⁻¹ • ((x.string s).lat i) = _
  rw [map_inv,hj,hx.lat,Coset.smul_mk, Quake.diagFrame, Quake.diagFrame,
      column_add _ q.clean h hR,map_mul,powv_neg,map_inv]

lemma view_pinned (h) (j : l.J) :
    l.view (toAuto h) (1,j,1) = toAuto (h * insertPrime (l.localize j)) := by
  rw [toAuto_mul]
  change (1 : MGL S.n (Adele F))⁻¹ • ((insertPrime (l.localize j))⁻¹ • ((Offset.adel (1 : Offset S.n F))⁻¹ • toAuto h)) = _
  simp
