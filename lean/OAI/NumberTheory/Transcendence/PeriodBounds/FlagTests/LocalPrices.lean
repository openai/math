module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateSelection
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ResidueField
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.FiniteVolumes

/-!
# Using local prices

Price lifts in a form convenient for both fires. Agrees as in FlagTests.Matches. Cf. OAI.NumberTheory.Transcendence
JointSampling JointLaw etc.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open ExactCosts Arith OAI.NumberTheory.Transcendence.Schanuel Presentation ThermalPrice Tensor
attribute [local instance] Arith.primes_fact

/-- May model exactly completedAt v or use a bigger coefficient field. -/
structure Mount (v : RPlace) where
  fire : ValuationType
  emb : completedAt v →+* ℂ
  field (z) : emb z ∈ fire.K
  norm (z) : fire.v (emb z) = ‖z‖
  up {t} : Warm v t → fire.Price t
  cost {t} (Q : Warm v t)
    {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → completedAt v) :
    fire.cost (up Q) L (emb ∘ x) = Q.ρ L x

namespace Mount

@[implicit_reducible]
def std : Mount none where
  fire := .arch
  emb := .id ℂ
  field _ := trivial
  norm _ := rfl
  up := id
  cost _ _ _ _ _ _ := rfl

@[implicit_reducible]
def lift [PadicSchanuel.LocalWeights.HasFullValueGroup] (p : Nat.Primes) (L : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.LocalPriceExtension p.val) (box : DenseValueField)
    (h : L.box.K ≤ box.K) : Mount (some p) where
  fire := .frost box
  emb := L.ι
  field z := h (L.mem_box z)
  norm := L.norm
  up := L.up
  cost Q _ _ _ A x := L.eq Q A x

abbrev base [PadicSchanuel.LocalWeights.HasFullValueGroup] (p : Nat.Primes) (L : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.LocalPriceExtension p.val) : Mount (some p) :=
  lift p L L.box le_rfl

variable {v : RPlace} (m : Mount v) {t : ℝ}

def Exact : Prop := m.emb.fieldRange = m.fire.K

lemma std_exact : std.Exact := (RingHom.fieldRange_eq_top_iff ..).mpr fun x => ⟨x,rfl⟩

lemma base_exact [PadicSchanuel.LocalWeights.HasFullValueGroup] (p : Nat.Primes) (L : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.LocalPriceExtension p.val) : (base p L).Exact := rfl

lemma armed : m.fire.Armed := by
  have : IsAlgClosed (completedAt v) := by cases v <;> infer_instance
  exact ValuationType.armed_of_range_le m.emb m.field

lemma agrees (Q : Warm v t) : Matches m.fire (m.up Q) Q := by
  intro X _ _ L x
  simpa only [Function.comp_def, map_ratCast] using m.cost Q L (fun i => (x i : completedAt v))

abbrev wheel (Q : Warm v t) (d : Side) : Wheel :=
  ⟨m.fire,_,m.up Q,d⟩

abbrev oven {ι : Type} (b : ChargeScale ι) (Q : ∀ i, Warm v (b.t i)) (d : ι → Side) : PriceSystem ι where
  toChargeScale := b
  fire := m.fire
  side := d
  price i := m.up (Q i)

end Mount

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
