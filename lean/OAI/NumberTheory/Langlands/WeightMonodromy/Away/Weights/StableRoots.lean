module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Attainment
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Galois-invariant spectra
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

set_option autoImplicit false

open scoped Classical

variable {E : IntermediateField ℚ (AlgClosure ℚ)}
    {s : Multiset (AlgClosure ℚ)}

def Stable (E : IntermediateField ℚ (AlgClosure ℚ)) (s : Multiset (AlgClosure ℚ)) :=
  ∀ σ ∈ E.fixingSubgroup, s.map σ = s

theorem Stable.sum (h : Stable E s) : s.sum ∈ E := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [map_multiset_sum, h _ hσ]

theorem Stable.prod (h : Stable E s) : s.prod ∈ E := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [map_multiset_prod, h _ hσ]

theorem Stable.inv (h : Stable E s) : Stable E (s.map (·⁻¹)) := by
  intro σ hσ
  conv => rhs; rw [← h σ hσ]
  rw [Multiset.map_map, Multiset.map_map]
  simp only [Function.comp_def, map_inv₀]

variable {k l : Type} [Field k] [Field l] [CharZero k] [CharZero l]
    {ι : AlgClosure ℚ →+* k} {j : AlgClosure ℚ →+* l}

theorem filter_pure_map (t : Multiset k) (f : k →+* l) (r : ℝ) :
    (t.map f).filter (fun x => HasAllNorm x r) = (t.filter fun x => HasAllNorm x r).map f := by
  rw [Multiset.filter_map]
  congr 1
  exact Multiset.filter_congr fun _ _ => hasAllNorm_map_iff f

theorem Stable.pure (h : Stable E s) (r : ℝ) :
    Stable E (s.filter fun x => HasAllNorm x r) := by
  intro σ hσ
  change Multiset.map σ.toRingHom _ = _
  rw [← filter_pure_map, show s.map σ.toRingHom = s from h σ hσ]

theorem filter_same {t : Multiset k} {u : Multiset l} (h : SameRoots ι j t u) (r : ℝ) :
    SameRoots ι j (t.filter fun x => HasAllNorm x r) (u.filter fun x => HasAllNorm x r) := by
  obtain ⟨s,rfl,rfl⟩ := h
  rw [filter_pure_map, filter_pure_map]
  exact ⟨_,rfl,rfl⟩

theorem filter_over {t : Multiset k} (h : RootsOver ι E t) (r : ℝ) :
    RootsOver ι E (t.filter fun x => HasAllNorm x r) :=
  fun j hj => filter_same (h j hj) _

omit [CharZero k] in
theorem exists_stable {t : Multiset k} (h : RootsOver ι E t) :
    ∃ s, Stable E s ∧ s.map ι = t := by
  obtain ⟨s,rfl,-⟩ := h ι (fun _ _ => rfl)
  refine ⟨s, fun σ hσ => Multiset.map_injective ι.injective ?_, rfl⟩
  obtain ⟨u,he,he'⟩ := h (ι.comp σ.toRingHom) fun x hx =>
    congrArg ι (show σ x = x from hσ ⟨x,hx⟩)
  have := Multiset.map_injective ι.injective he
  subst u
  rw [Multiset.map_map]
  exact he'

theorem Extremal.stable {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal ℚ)} {ι : AlgClosure ℚ →+* QpBar p} {β : ℝ} {v : FinPlace ℚ}
    (h : Extremal X ι E β) (hv : X.BigGood v) :
    ∃ s, Stable E s ∧ s.map ι = X.aFrobRoots v :=
  exists_stable fun j hj => (h.jordan v hv j hj).roots

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
