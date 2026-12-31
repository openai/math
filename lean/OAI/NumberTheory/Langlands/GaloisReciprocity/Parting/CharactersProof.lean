module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Parting.Characters
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Parting.Refine

import OAI.NumberTheory.Langlands.GaloisReciprocity.Parting.PushCircle

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Parting

open Set

variable {F : Type} [Field F] [NumberField F]

private theorem product {ι : Type} [Finite ι] {m : ℕ} (v : ι → Place F)
    (inj : Function.Injective v)
    (ψ : (i : ι) → (v i).Compˣ →ₜ* Circle) (h : ∀ i x, ψ i x ^ m = 1) :
    ∃ u : Idele F →ₜ* Circle, (∀ x, u x ^ m = 1) ∧
      ∀ i x, u (Idele.single (v i) x) = ψ i x := by
  let := Fintype.ofFinite ι
  let f i := (ψ i).comp (Idele.eval (v i))
  have eqn (x) : (∏ i, f i) x = ∏ i, f i x :=
    map_prod (⟨⟨fun g ↦ g x, rfl⟩, fun _ _ ↦ rfl⟩ : (Idele F →ₜ* Circle) →* Circle) f Finset.univ
  refine ⟨∏ i, f i, ?_, ?_⟩
  · intro x
    rw [eqn, ← Finset.prod_pow]
    exact Finset.prod_eq_one fun _ _ ↦ h _ _
  · intro i x
    rw [eqn, Fintype.prod_eq_single i]
    · simp [f]
    · intro j ne
      simp [f, inj.ne ne]

public theorem prescription [PNT.FrobeniusDensity] (fg : UnitsFG) : Characters := by
  intro F _ _ m hm ι _ v inj ψ h
  obtain ⟨u, low, e⟩ := product v inj ψ h
  obtain ⟨H, op, single, principal, full⟩ := refined fg (finite_range v) hm
  let f := (IdeleClass.mk F).toMonoidHom.comp H.subtype
  have hof : IsOpenMap f :=
    (IdeleClass.isOpenQuotientMap_mk F).isOpenMap.comp op.isOpenMap_subtype_val
  let η := u.comp ⟨H.subtype, continuous_subtype_val⟩
  have ker : f.ker ≤ η.ker := by
    rintro ⟨x, hx⟩ h
    obtain ⟨a, rfl⟩ := (IdeleClass.mk_eq_one x).mp h
    obtain ⟨b, rfl⟩ := principal a hx
    change u (Idele.principal F (b ^ m)) = _
    rw [map_pow, map_pow, low]
  obtain ⟨χ, hχ⟩ := extend_open f hof η ker
  have formula (x) (hx : x ∈ H) : χ (IdeleClass.mk F x) = u x := hχ ⟨x, hx⟩
  refine ⟨χ, ?_, fun i x ↦ (formula _ (single _ (mem_range_self i) x)).trans (e i x)⟩
  intro c
  obtain ⟨x, rfl, hx⟩ := full c
  rw [← map_pow, ← map_pow, formula _ hx, map_pow, pow_mul', low, one_pow]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Parting
