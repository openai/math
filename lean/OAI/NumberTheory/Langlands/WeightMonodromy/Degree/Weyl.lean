module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Blocks
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Weyl permutation
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Degree

open Module FRep
variable {k G I J : Type} [Field k] [Group G] {X Y : FRep k G}
  {a : I → G} {χ : I → k} {P : (I → k) → Prop}

/-- Weyl group: automorphisms by conjugation, i.e. normalizer mod centralizer
(`Subgroup.normalizerMonoidHom_ker`). -/
abbrev Weyl (T : Subgroup G) : Type := T.normalizerMonoidHom.range

variable {T : Subgroup G}

private def wtVec (X : FRep k G) (T : Subgroup G) (χ : T → k) (v : X) :=
  ∀ t : T, X.ρ t v = χ t • v

private theorem weyl_vec (u : Weyl T) :
    ∃ g : G, ∀ χ v, wtVec X T χ v → wtVec X T (χ ∘ u.val) (X.ρ g v) := by
  obtain ⟨n,hn⟩ := u.property
  refine ⟨n.val⁻¹, ?_⟩
  intro χ v hv t
  rw [Function.comp_apply]
  have e : ((u.val t : T) : G) = n.val * t.val * n.val⁻¹ := by rw [← hn]; rfl
  rw [← map_smul, ← hv, ← End.mul_apply, ← map_mul,
    e, ← End.mul_apply, ← map_mul, ← mul_assoc, inv_mul_cancel_left]

private theorem weyl_mem (u : Weyl T) (χ : weights X T.subtype) :
    χ.val ∘ u.val ∈ weights X T.subtype := by
  obtain ⟨g,hg⟩ := weyl_vec (X := X) u
  obtain ⟨v,n,h⟩ := χ.property
  refine ⟨_, ?_, hg _ v h⟩
  intro e
  exact n (by rw [← X.ρ.inv_self_apply g v, e, map_zero])

theorem weyl_weights (sp : Split X T.subtype) (faith : Function.Injective X.ρ) :
    ∃ f : Weyl T ↪ Equiv.Perm (weights X T.subtype),
      ∀ u χ, (f u χ).val = χ.val ∘ u.val := by
  have : Finite (weights X T.subtype) := sp.finite
  let g := fun (u : Weyl T) (χ : weights X T.subtype) =>
    (⟨_,weyl_mem u χ⟩ : weights X T.subtype)
  have gi (u) : Function.Injective (g u) := by
    intro χ ψ h
    apply Subtype.ext
    funext t
    obtain ⟨x,rfl⟩ := u.val.surjective t
    exact congrArg (fun z => z.val x) h
  let f := fun u => Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (gi u))
  refine ⟨⟨f, ?_⟩, fun _ _ => rfl⟩
  obtain ⟨J,b,w,d,_⟩ := sp
  intro u v h
  apply Subtype.ext
  refine DFunLike.ext _ _ fun t => Subtype.ext (faith (b.ext fun j => ?_))
  change X.ρ (T.subtype (u.val t)) _ = X.ρ (T.subtype (v.val t)) _
  rw [d,d]
  have e : w j (u.val t) = w j (v.val t) :=
    congrArg (fun e : Equiv.Perm (weights X T.subtype) => (e ⟨_,d.mem j⟩).val t) h
  rw [e]

theorem finite_weyl (sp : Split X T.subtype) (faith : Function.Injective X.ρ) :
    Finite (Weyl T) := by
  obtain ⟨f,_⟩ := weyl_weights sp faith
  have : Finite (weights X T.subtype) := sp.finite
  exact Finite.of_injective f f.injective

theorem weyl_realize {s : G} (sp : Split X T.subtype)
    (faith : Function.Injective X.ρ) (al : Aligned X s T) :
    ∃ f : Weyl T ↪ Equiv.Perm (values X s), ∀ u, Realize (f u) := by
  obtain ⟨e,he⟩ := al
  obtain ⟨f,hf⟩ := weyl_weights sp faith
  refine ⟨f.trans e.symm.permCongr.toEmbedding, fun u => ?_⟩
  obtain ⟨g,hg⟩ := weyl_vec (X := X) u
  refine ⟨g, fun x v hv => (he _ _).mpr ?_⟩
  change wtVec X T (e (e.symm (f u (e x)))).val _
  rw [e.apply_symm_apply,hf]
  exact hg _ _ ((he x v).mp hv)
