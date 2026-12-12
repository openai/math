module

public import OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
public import OAI.NumberTheory.Transcendence.Arith.Adele.Ray

/-!
# Uniqueness by almost-all Euler data
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

open Filter NumberField Place

variable {K : Type*} [Field K] [NumberField K] (ψ : Hecke K)

lemma le_ker_diag : Idele.diag.range ≤ ψ.ker := by
  rintro _ ⟨x, rfl⟩
  exact ψ.principal x

lemma eventually_unramified : ∀ᶠ v : FinPlace K in cofinite, ψ.Unramified v :=
  (Place.eventually_iff_fin.mp (Idele.eventually_single_le ψ.isOpen_ker)).mono
    (fun _ h _ hx => h hx)

lemma tail_le_ker_iff (S : Set (Place K)) (hs : ∀ v : InfinitePlace K, .inf v ∈ S) :
    Idele.tail S ≤ ψ.ker ↔ ∀ v : FinPlace K, .fin v ∉ S → ψ.Unramified v := by
  rw [Idele.tail_le_iff (ψ.ker.isClosed_of_isOpen ψ.isOpen_ker)]
  constructor
  · intro h v hv x hx
    exact h _ hv hx
  · rintro h (v|v) hv x hx
    · exact (hv (hs v)).elim
    · exact h v hv x hx

lemma hasProd_component (x : Idele K) :
    HasProd (fun v => ψ.component v (x v)) (ψ x) :=
  (Idele.hasProd_single x).map ψ ψ.continuous

lemma component_finsupp (x : Idele K) :
    Function.HasFiniteMulSupport (fun v => ψ.component v (x v)) := by
  change ∀ᶠ v in cofinite, ψ.component v (x v) = 1
  filter_upwards [Idele.eventually_single_le ψ.isOpen_ker, Idele.eventually_mem x]
    with v h hx using h hx

lemma finprod_component (x : Idele K) :
    ∏ᶠ v, ψ.component v (x v) = ψ x := by
  simpa only [tprod_eq_finprod (ψ.component_finsupp x)] using (ψ.hasProd_component x).tprod_eq

variable {ψ η : Hecke K}

lemma ext_uniformizer
    (h : ∀ᶠ v : FinPlace K in cofinite,
      ∃ x, v.ord x = 1 ∧ ψ.component (.fin v) x = η.component (.fin v) x) : ψ = η := by
  rw [← div_eq_one]
  suffices he : (ψ / η).ker = ⊤ from
    ext (fun _ => (ψ / η).mem_ker.mp <| he ▸ Subgroup.mem_top _)
  refine Idele.eq_top_of_uniformizers (ψ / η).isOpen_ker (ψ / η).le_ker_diag ?_
  filter_upwards [h] with v ⟨x,hx,h⟩
  refine ⟨x,hx, ?_⟩
  change (ψ/η).component _ x = 1
  simp [h]

lemma ext_euler (h : ∀ᶠ v in cofinite, ψ.euler v = η.euler v) : ψ = η := by
  apply ext_uniformizer
  filter_upwards [h, ψ.eventually_unramified, η.eventually_unramified] with v h hψ hη
  exact ⟨_, v.ord_uniformizer, (hψ.euler_eq.symm.trans h).trans hη.euler_eq⟩

end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
