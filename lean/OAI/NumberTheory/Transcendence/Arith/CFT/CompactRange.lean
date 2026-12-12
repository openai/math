module

public import OAI.NumberTheory.Transcendence.Arith.CFT.Link
public import OAI.NumberTheory.Transcendence.Arith.Adele.Ideal

/-!
# Compatibility for larger targets

Transport of idèle characters to the Galois side with noncompact
totally disconnected target (given compact range, automatic for
ultrametric normed groups).
-/

public section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Place Local

variable {K : IntermediateField ℚ ℂ} [NumberField K]

section

variable {A : Type*} [CommGroup A] [TopologicalSpace A]
  [IsTopologicalGroup A] [TotallyDisconnectedSpace A] [Reciprocity]

lemma exists_compatible_left_of_compact [Existence] (f : Idele K →ₜ* A)
    (hf : ∀ x, f (Idele.diag x) = 1) (hc : IsCompact (Set.range f)) :
    ∃ F, Compatible F f := by
  have : CompactSpace f.range := isCompact_iff_compactSpace.mp hc
  let f' : Idele K →ₜ* f.range :=
    ⟨f.toMonoidHom.rangeRestrict, f.continuous.subtype_mk _⟩
  obtain ⟨F,hF⟩ := exists_compatible_left f' (fun x => Subtype.ext (hf x))
  let i : f.range →ₜ* A := ⟨f.range.subtype, continuous_subtype_val⟩
  exact ⟨i.comp F, fun _ _ h => congrArg Subtype.val (hF h)⟩

lemma Compatible.frobenius' {F : GK K →ₜ* A} {f : Idele K →ₜ* A}
    (h : Compatible F f) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
    {g : GK K} (hg : IsGeoFrobK K ι g⁻¹)
    (hu : ∀ x ∈ (fin (finPlace K ι)).subgroup, f (Idele.single _ x) = 1)
    {x} (hx : (finPlace K ι).ord x = 1) :
    F g = f (Idele.single _ x) := by
  have : CompactSpace F.range := isCompact_iff_compactSpace.mp (isCompact_range F.continuous)
  let F' : GK K →ₜ* F.range :=
    ⟨F.toMonoidHom.rangeRestrict, F.continuous.subtype_mk _⟩
  let f' : Idele K →ₜ* F.range :=
    ⟨f.toMonoidHom.codRestrict _ (fun x => h.range.ge ⟨x,rfl⟩), f.continuous.subtype_mk _⟩
  have h' : Compatible F' f' := fun _ _ e => Subtype.ext (h e)
  exact congrArg Subtype.val (h'.frobenius ι hg (fun x hx => Subtype.ext (hu x hx)) hx)

end

variable {A : Type*} [NormedCommGroup A] [IsUltrametricDist A]

lemma compact_range_idele (f : Idele K →ₜ* A) (hf : ∀ x, f (Idele.diag x) = 1) :
    IsCompact (Set.range f) := by
  obtain ⟨s,hs,hr⟩ := Idele.compact_reps K
  suffices f '' s = Set.range f from this ▸ hs.image f.continuous
  apply le_antisymm (Set.image_subset_range ..)
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy,h⟩ := hr x
  refine ⟨y,hy,Eq.symm (div_eq_one.mp (norm_le_zero_iff'.mp (le_of_forall_gt_imp_ge_of_dense
    (fun ε hε => ?_))))⟩
  let U : Subgroup A := {
    carrier := {z | ‖z‖ < ε}
    one_mem' := by simpa
    mul_mem' := fun ha hb => (IsUltrametricDist.norm_mul_le_max ..).trans_lt (max_lt ha hb)
    inv_mem' := fun {a} ha => (norm_inv' a).trans_lt ha }
  rw [← map_div]
  apply le_of_lt
  have ho : IsOpen (U : Set A) := isOpen_lt continuous_norm' continuous_const
  refine h (U.comap f.toMonoidHom) (ho.preimage f.continuous) ?_
  rintro _ ⟨z,rfl⟩
  change f (Idele.diag z) ∈ U
  rw [hf]
  exact U.one_mem

lemma Link.eval_one {B : Type*} [CommGroup B] [TopologicalSpace B]
    [IsTopologicalGroup B] [CompactSpace B] [TotallyDisconnectedSpace B] [Reciprocity]
    {σ : GK K} (h : Link σ 1) (F : GK K →ₜ* B) : F σ = 1 := by
  obtain ⟨f,hf⟩ := exists_compatible_right F
  rw [hf h, map_one]

lemma Link.pow {σ : GK K} {x} (h : Link σ x) (n : ℕ) : Link (σ^n) (x^n) :=
  fun _ _ hm => by rw [map_pow, map_pow, h hm]

lemma exists_link_restricted [Reciprocity] (σ : GK K) (s : Set Nat.Primes) :
    ∃ x ∈ Idele.restricted K s, Link (σ ^ NumberField.classNumber K) x := by
  obtain ⟨y,hy⟩ := exists_link_right σ
  obtain ⟨x,hx,_,⟨z,rfl⟩,e⟩ := Subgroup.mem_sup.mp (Idele.clearsPow_classNumber (places K s) y)
  refine ⟨x,hx,?_⟩
  simpa [← e] using (hy.pow (NumberField.classNumber K)).mul (Link.diag z).inv

end OAI.NumberTheory.Transcendence.Arith.CFT
