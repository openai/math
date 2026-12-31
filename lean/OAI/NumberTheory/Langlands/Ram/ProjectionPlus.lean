module

public import OAI.NumberTheory.Langlands.Ram.Projection

/-!
# Right limits, finite quotient rule
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

open Filter

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

lemma exists_upper_of_plus {r : ℝ} {σ : AbsGal K} (h : σ ∈ AbsGal.upperPlus K r)
    {p : AbsGal K → Prop} (hp : ∀ᶠ τ in nhds σ, p τ) :
    ∃ s > r, ∃ τ ∈ AbsGal.upper K s, p τ := by
  change σ ∈ closure (((⨆ s : Set.Ioi r, AbsGal.upper K s) : Subgroup _) : Set (AbsGal K)) at h
  obtain ⟨τ, ht, hm⟩ := mem_closure_iff_nhds.mp h _ hp
  have hd : Directed (· ≤ ·) (fun s : Set.Ioi r => AbsGal.upper K s) :=
    fun a b => ⟨min a b,
      AbsGal.upper_antitone K (by exact min_le_left (a : ℝ) _),
      AbsGal.upper_antitone K (by exact min_le_right _ (b : ℝ))⟩
  obtain ⟨s, hs⟩ := (Subgroup.mem_iSup_of_directed hd).mp hm
  exact ⟨s, s.prop, _, hs, ht⟩

variable (L : Type) [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L]

lemma height_surjective : Function.Surjective (height K L) := by
  intro x
  have he : (ramIndex K L : ℝ) ≠ 0 := by exact_mod_cast (ramIndex_pos K L).ne'
  exact ⟨phi K L (x * ramIndex K L - 1) + 1,
    by rw [height, add_sub_cancel_right, psi_phi, sub_add_cancel, mul_div_cancel_right₀ _ he]⟩

lemma height_lt_iff {c : ℝ} {t : WithTop ℝ} :
    ↑(height K L c) < t ↔ ∃ s > c, ↑(height K L s) ≤ t := by
  constructor
  · cases t with
    | top => intro; exact ⟨c+1, by linarith, le_top⟩
    | coe x =>
      obtain ⟨s, rfl⟩ := height_surjective K L x
      rw [WithTop.coe_lt_coe, (height_strictMono K L).lt_iff_lt]
      exact fun h => ⟨s, h, le_rfl⟩
  · rintro ⟨s, hs, h⟩
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (height_strictMono K L hs)) h

section

variable {K L}

omit [IsUltrametricDist L] in
lemma eventually_comp_eq (f : L →ₐ[K] AlgClosure K) (σ : AbsGal K) :
    ∀ᶠ τ : AbsGal K in nhds σ, τ.toAlgHom.comp f = σ.toAlgHom.comp f := by
  have := LocalFld.finiteDimensional K L
  have h (g : L →ₐ[K] AlgClosure K) :
      IsClosed {τ : AbsGal K | τ.toAlgHom.comp f = g} := by
    simp_rw [DFunLike.ext_iff, Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq
      (continuous_id.smul (continuous_const (y := f x))) continuous_const
  let p (g : L →ₐ[K] AlgClosure K) (τ : AbsGal K) :=
    σ.toAlgHom.comp f ≠ g → τ.toAlgHom.comp f ≠ g
  have hh : ∀ᶠ τ in nhds σ, ∀ g, p g τ :=
    eventually_all.mpr fun g => eventually_imp_distrib_left.mpr fun hn =>
      (h g).isOpen_compl.mem_nhds hn
  filter_upwards [hh] with τ ht
  exact of_not_not fun hn => ht _ (Ne.symm hn) rfl

theorem height_lt_pair (f g : L →ₐ[K] AlgClosure K) {c : ℝ} (hc : 0 ≤ c) :
    ↑(height K L c) < pair K f g ↔
      ∃ σ ∈ AbsGal.upperPlus K (c - 1), σ.toAlgHom.comp f = g := by
  rw [height_lt_iff]
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨σ, hm, e⟩ := (height_le_pair _ _ (lt_of_le_of_lt hc hs)).mp h
    exact ⟨σ, AbsGal.upper_le_upperPlus K (sub_lt_sub_right hs 1) hm, e⟩
  · rintro ⟨σ, hm, rfl⟩
    obtain ⟨s, hs, τ, ht, e⟩ := exists_upper_of_plus K hm (eventually_comp_eq f σ)
    refine ⟨s+1, by linarith, ?_⟩
    rw [height_le_pair _ _ (by linarith), add_sub_cancel_right]
    exact ⟨τ, ht, e⟩

theorem map_upperPlus_of_emb (f : L →ₐ[K] AlgClosure K) (res : AbsGal K →* Gal(L/K))
    (hres : ∀ σ x, f (res σ x) = σ (f x)) (r : ℝ) :
    (AbsGal.upperPlus K r).map res = upperPlus K L r := by
  ext g
  rw [mem_upperPlus]
  simp_rw [← map_upper_of_emb f res hres]
  constructor
  · rintro ⟨σ, hm, rfl⟩
    obtain ⟨s, hs, τ, ht, e⟩ := exists_upper_of_plus K hm (eventually_comp_eq f σ)
    refine ⟨s, hs, τ, ht, AlgEquiv.ext fun x => ?_⟩
    apply f.injective
    change f _ = f _
    rw [hres, hres]
    have := DFunLike.congr_fun e x
    exact this
  · rintro ⟨s, hs, σ, hm, rfl⟩
    exact ⟨σ, AbsGal.upper_le_upperPlus K hs hm, rfl⟩

end

theorem map_upperPlus [Algebra L (AlgClosure K)]
    [IsScalarTower K L (AlgClosure K)] [Normal K L] (r : ℝ) :
    (AbsGal.upperPlus K r).map (AlgEquiv.restrictNormalHom L) = upperPlus K L r :=
  map_upperPlus_of_emb (IsScalarTower.toAlgHom K L _) _
    (fun σ x => σ.restrictNormal_commutes L x) r

section Quotient

variable (M : Type) [NontriviallyNormedField M] [LocalFld M] [IsUltrametricDist M]
  [Algebra K M] [NormSMulClass K M]
  [Algebra L M] [IsScalarTower K L M] [Normal K L] [Normal K M]

private theorem finite_maps (r : ℝ) :
    (upper K M r).map (AlgEquiv.restrictNormalHom L) = upper K L r ∧
    (upperPlus K M r).map (AlgEquiv.restrictNormalHom L) = upperPlus K L r := by
  have := LocalFld.finiteDimensional K M
  let f : M →ₐ[K] AlgClosure K := IsAlgClosed.lift
  let := f.toRingHom.toAlgebra
  have : IsScalarTower K M (AlgClosure K) := .of_algebraMap_eq fun a => (f.commutes a).symm
  rw [← map_upper K M, ← map_upperPlus K M, Subgroup.map_map, Subgroup.map_map]
  let g := f.comp (IsScalarTower.toAlgHom K L M)
  let res : AbsGal K →* Gal(L/K) :=
    (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictNormalHom M)
  have hg (σ : AbsGal K) (x) : g (res σ x) = σ (g x) := by
    change f (algebraMap L M ((σ.restrictNormal M).restrictNormal L x)) = _
    rw [AlgEquiv.restrictNormal_commutes]
    exact σ.restrictNormal_commutes M _
  exact ⟨map_upper_of_emb g res hg _, map_upperPlus_of_emb g res hg _⟩

theorem upper_quotient (r : ℝ) :
    (upper K M r).map (AlgEquiv.restrictNormalHom L) = upper K L r :=
  (finite_maps K L M r).1

theorem upperPlus_quotient (r : ℝ) :
    (upperPlus K M r).map (AlgEquiv.restrictNormalHom L) = upperPlus K L r :=
  (finite_maps K L M r).2

end Quotient
end OAI.NumberTheory.Langlands.Ram
