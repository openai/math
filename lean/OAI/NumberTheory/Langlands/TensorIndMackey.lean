module

public import OAI.NumberTheory.Langlands.TensorIndBasic
public import OAI.RepresentationTheory.Langlands.MackeyCondition.Mackey
import OAI.RepresentationTheory.Langlands.MackeyCondition.Cosets

/-! # Mackey restriction of tensor induction, via cycles -/

public section

namespace OAI.NumberTheory.Langlands

open RepresentationTheory.Langlands

variable {G B : Type} {H : Type*} [Group G] [Group H] [Group B]
variable {ι : Type*} {A : ι → Type*} [∀ i, Group (A i)]
variable {r : ι → G}

/-- Assemble cycles for the composite action. -/
private lemma cycles {f : H →* G} {g : B →* G}
    {a : ∀ i, A i →* H} {b : ∀ i, A i →* B}
    (mc : MackeyCondition f g a b r) {t : B}
    {J : ι → Type*} {d : ∀ i, J i → ℕ} {s : ∀ i, J i → B} {z : ∀ i, J i → A i}
    (c : ∀ i, IndCycles (b i) t (d i) (s i) (z i)) :
    IndCycles f (g t) (fun p : Σ i, J i ↦ d p.1 p.2)
      (fun p ↦ g (s p.1 p.2) * r p.1)
      (fun p ↦ a p.1 (z p.1 p.2)) := by
  refine ⟨fun p ↦ (c _).pos _, fun p ↦ ?_, ?_⟩
  · rw [← mul_assoc, ← map_pow, ← map_mul, (c p.1).turn, map_mul, mul_assoc,
      mc.comm, mul_assoc]
  · let e := Equiv.sigmaCongrRight fun i ↦ Equiv.ofBijective _ (c i).bijective
    convert (mc.cosetEquiv.bijective.comp e.bijective).comp
      (Equiv.sigmaAssoc _).bijective using 1
    funext p
    rw [← mul_assoc, ← map_pow, ← map_mul]
    rfl

namespace Param

variable [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace B]
variable [∀ i, TopologicalSpace (A i)]
variable [SeparatelyContinuousMul G] [SeparatelyContinuousMul B]
variable {f : H →ₜ* G} {g : B →ₜ* G}

theorem tind_mackey [Fintype ι] (P : Param H)
    {a : ∀ i, A i →ₜ* H} {b : ∀ i, A i →ₜ* B}
    (hf : GoodInd f) (hb : ∀ i, GoodInd (b i))
    (mc : MackeyCondition f.toMonoidHom g.toMonoidHom
      (fun i ↦ (a i).toMonoidHom) (fun i ↦ (b i).toMonoidHom) r) :
    (P.tind f).comp g = ∏ i, (P.comp (a i)).tind (b i) := by
  ext t
  let := fun i ↦ (hb i).finiteIndex
  choose n d s z c using fun i ↦ exists_indCycles (b i).toMonoidHom t
  refine (char_tind_cycles P hf (cycles mc c)).trans ?_
  rw [Fintype.prod_sigma, show char (G := B) = ⇑charHom from rfl, map_prod, Finset.prod_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [charHom_apply, char_tind_cycles _ (hb i) (c i)]
  rfl

end Param
end OAI.NumberTheory.Langlands
