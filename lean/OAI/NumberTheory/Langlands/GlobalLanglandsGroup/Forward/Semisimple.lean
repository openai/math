module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.PreliminarySolution
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroupLevel
import OAI.NumberTheory.Langlands.QuotientSeparation
import OAI.NumberTheory.Langlands.Representative
import OAI.NumberTheory.Langlands.TimeRep
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.Char

/-! Semisimple preliminary transfer in the generality of P6 ex:semisimple. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

open _root_.Filter SatakeEq

open FRep in
private theorem diagonal {G : Type*} [Group G] [TopologicalSpace G] [HasTime G]
    {X : FRep ℂ G} (hs : X.Semisimple) (hc : X.IsContinuous)
    (g : G) {n : ℕ} (a : Fin n → ℂ) (ha : Finset.univ.val.map a = X.roots g) :
    ∃ e : X ≃ₗ[ℂ] (Fin n → ℂ), ∀ v i, e (X.ρ g v) i = a i * e v i := by
  let p : Multiplicative ℤ →ₜ* G := ⟨zpowersHom G g,continuous_of_discreteTopology⟩
  have ne (i : Fin n) : a i ≠ 0 := fun h ↦
    X.zero_notMem_roots g (ha ▸ Multiset.mem_map.mpr ⟨i, by simp, h⟩)
  let χ (i : Fin n) : Multiplicative ℤ →* ℂ := {
    toFun j := a i ^ j.toAdd
    map_one' := zpow_zero _
    map_mul' _ _ := zpow_add₀ (ne i) _ _ }
  have t : (X.comp p.toMonoidHom).Iso (pi (fun i ↦ line (χ i))) := by
    apply ((hs.comp_time hc p).iso_iff_char_eq (.pi fun _ ↦ semisimple_line _)).mpr
    funext j
    rw [char_comp, char_pi, Finset.sum_apply]
    change X.char (g ^ j.toAdd) = _
    rw [← sum_roots, roots_zpow, ← ha, Multiset.map_map]
    simp only [char_line]
    rfl
  obtain ⟨e⟩ := t
  refine ⟨e.toLinearEquiv, fun v i ↦ ?_⟩
  have h := e.isIntertwining _ _ (Multiplicative.ofAdd 1) v
  have s : e.toLinearEquiv (X.ρ (g ^ (1:ℤ)) v) i = a i ^ (1:ℤ) * e.toLinearEquiv v i :=
    congrFun h i
  simpa only [zpow_one] using s

/-- P6 ex:semisimple. -/
def Semi (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K] : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {n : ℕ} [NeZero n] {S : FinPlace F → Multiset ℂ},
    (∀ᶠ v in cofinite, (S v).card = n ∧ 0 ∉ S v) →
    ∀ {m : (Fin n → ZF K ι) → ℂ}, m ≠ 0 →
      IsSolution (motionPlacements K ι) (firstPowers n) S m →
    ∃ X : FRep ℂ (ZF K ι), X.IsContinuous ∧ X.Semisimple ∧ X.dim = n ∧
      (∀ᶠ q in atTop, ∀ z, levelMap K ι q z = 1 → X.ρ z = 1) ∧
      ∀ᶠ v in cofinite, ∀ f ∈ frobs K ι v, X.roots f = S v ∧
        ∀ a : Fin n → ℂ, Finset.univ.val.map a = S v →
        ∃ e : X ≃ₗ[ℂ] (Fin n → ℂ), ∀ x i, e (X.ρ f x) i = a i * e x i

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

theorem semi [PrimeDistribution K] : Semi K := by
  intro F _ _ ι n _ S hS m hne h
  obtain ⟨P,hd,hm⟩ := preliminary_solution hS hne h
  refine ⟨P.rep,P.isContinuous_rep,P.semisimple_rep,P.dim_rep.trans hd,?_,?_⟩
  · have : SmallKernels K := ⟨LieQuotient.exists_kernel_subset⟩
    exact (levels_frep P.isContinuous_rep).mono fun _ t _ e ↦ t e
  filter_upwards [hm] with v hv f hf
  have hr : P.rep.roots f = S v := by rw [P.roots_rep, hv f hf]
  exact ⟨hr, fun a ha ↦ diagonal P.semisimple_rep P.isContinuous_rep f a (ha.trans hr.symm)⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
