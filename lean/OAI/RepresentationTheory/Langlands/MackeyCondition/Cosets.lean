module

public import OAI.RepresentationTheory.Langlands.MackeyCondition.Mackey
public import OAI.RepresentationTheory.Langlands.InductionCosetSection
public import Mathlib.GroupTheory.Index

/-!
# Mackey restriction on cosets and sections
-/

@[expose] public section
noncomputable section

namespace OAI.RepresentationTheory.Langlands.MackeyCondition

variable {G H B : Type*} [Group G] [Group H] [Group B] {f : H →* G} {g : B →* G}
variable {ι : Type*} {A : ι → Type*} [∀ i, Group (A i)]
variable {a : ∀ i, A i →* H} {b : ∀ i, A i →* B} {r : ι → G}
variable (mc : MackeyCondition f g a b r)

include mc

/-- The coset map of the `i`th component. -/
def cosetMap (i : ι) : B ⧸ (b i).range → G ⧸ f.range :=
  Quotient.lift (fun t => ↑(g t * r i)) fun t u htu => by
    obtain ⟨x, rfl⟩ := (coset_eq_iff (b i)).mp (Quotient.sound htu)
    apply (coset_eq_iff f).mpr
    exact ⟨a i x, by rw [map_mul, mul_assoc, ← mc.comm, mul_assoc]⟩

@[simp]
lemma cosetMap_mk (i : ι) (t : B) : mc.cosetMap i t = ↑(g t * r i) := rfl

lemma cosetMap_smul (i : ι) (t : B) (y : B ⧸ (b i).range) :
    mc.cosetMap i (t • y) = g t • mc.cosetMap i y := by
  induction y using QuotientGroup.induction_on with
  | _ y =>
    exact congrArg QuotientGroup.mk
      (show g (t * y) * r i = g t * (g y * r i) by rw [map_mul, mul_assoc])

/-- Mackey reindexing of the coset space. -/
def cosetEquiv : (Σ i, B ⧸ (b i).range) ≃ (G ⧸ f.range) :=
  Equiv.ofBijective (fun x => mc.cosetMap x.1 x.2) <| by
    constructor
    · rintro ⟨i, t⟩ ⟨j, u⟩ e
      obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective t
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective u
      change (↑(g t * r i) : G ⧸ f.range) = ↑(g u * r j) at e
      obtain ⟨h, hh⟩ := (coset_eq_iff f).mp e
      have k : g (t⁻¹ * u) * r j = r i * f h := by
        rw [map_mul, map_inv, mul_assoc, ← hh, mul_assoc, inv_mul_cancel_left]
      obtain rfl := mc.distinct k
      obtain ⟨x, hx, _⟩ := mc.stabilizer k
      exact congrArg (Sigma.mk j) (QuotientGroup.eq.mpr ⟨x, hx⟩)
    · intro z
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
      obtain ⟨i, t, h, hh⟩ := mc.surj z
      refine ⟨⟨i, t⟩, ?_⟩
      show mc.cosetMap i t = ↑z
      rw [cosetMap_mk, hh, coset_mul_apply]

@[simp]
lemma cosetEquiv_apply (x) : mc.cosetEquiv x = mc.cosetMap x.1 x.2 := rfl

lemma cosetMap_injective (i : ι) : Function.Injective (mc.cosetMap i) := by
  intro x y h
  have e : (⟨i, x⟩ : Σ i, B ⧸ (b i).range) = ⟨i, y⟩ := mc.cosetEquiv.injective h
  simpa using e

lemma finite [f.range.FiniteIndex] : Finite ι := by
  have := Finite.of_equiv _ mc.cosetEquiv.symm
  exact Finite.of_surjective (fun x : (Σ i, B ⧸ (b i).range) => x.1) fun i =>
    ⟨⟨i, ↑(1 : B)⟩, rfl⟩

lemma finiteIndex [f.range.FiniteIndex] (i : ι) : (b i).range.FiniteIndex := by
  have := Finite.of_injective _ (mc.cosetMap_injective i)
  exact Subgroup.finiteIndex_of_finite_quotient

variable (s : ∀ i, CosetSection (b i))

/-- Assemble sections of all the `b i` into one section of `f`. -/
def cosetSection : CosetSection f where
  toFun y := let x := mc.cosetEquiv.symm y; g (s x.1 x.2) * r x.1
  property y := by
    dsimp only
    rw [← cosetMap_mk mc, CosetSection.mk_apply, ← cosetEquiv_apply,
      Equiv.apply_symm_apply]

@[simp]
lemma cosetSection_apply (i : ι) (y) :
    mc.cosetSection s (mc.cosetMap i y) = g (s i y) * r i := by
  change mc.cosetSection s (mc.cosetEquiv ⟨i, y⟩) = _
  exact congrArg (fun x : Σ i, B ⧸ (b i).range => g (s x.1 x.2) * r x.1)
    (mc.cosetEquiv.symm_apply_apply ⟨i, y⟩)

lemma cocycle_cosetSection (hf : Function.Injective f) (i : ι) (t : B) (y) :
    (mc.cosetSection s).cocycle (g t) (mc.cosetMap i y) = a i ((s i).cocycle t y) := by
  apply (mc.cosetSection s).tail_eq hf (x := mc.cosetMap i (t • y))
  rw [cosetSection_apply, cosetSection_apply, mul_assoc, ← mc.comm, ← mul_assoc,
    ← map_mul, CosetSection.mul_cocycle, map_mul, mul_assoc]

end OAI.RepresentationTheory.Langlands.MackeyCondition
