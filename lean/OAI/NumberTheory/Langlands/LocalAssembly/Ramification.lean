module

public import OAI.NumberTheory.Langlands.LocalRamificationLaw.Ramification
public import OAI.NumberTheory.Langlands.LubinTower.Level
import OAI.NumberTheory.Langlands.LocalAssembly.LubinNorm

/-!
# Ramification law from Lubin jumps

It suffices to know the size of the image of absolute upper ramification
at a Lubin level. Indeed the level stabilizers correspond precisely to
the unit filtration, and it distinguishes closed subgroups.
-/

public section

namespace OAI.NumberTheory.Langlands.LocalAssembly

open GroupTheory.Langlands

open LubinTower LocalWeil LocalReciprocity

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

private theorem detect {k : ℕ} (hk : 0 < k) (B : Subgroup Kˣ)
    (hc : IsClosed (B : Set Kˣ))
    (h : ∀ n, (unitFiltration K (n+1)).relIndex B = resCard K ^ (n+1-k)) :
    B = unitFiltration K k := by
  have h' (m : ℕ) : (unitFiltration K (k+m)).relIndex B = resCard K ^ m := by
    cases k with
    | zero => omega
    | succ k =>
      rw [show k.succ + m = k + m + 1 from by omega, h]
      congr 1
      omega
  have le : B ≤ unitFiltration K k := Subgroup.relIndex_eq_one.mp (by simpa using h' 0)
  have dense (m : ℕ) : unitFiltration K k ≤ unitFiltration K (k+m) ⊔ B := by
    have eq := Subgroup.relIndex_mul_relIndex _ _ _ le_sup_left
      (sup_le (unitFiltration_antitone K (Nat.le_add_right k m)) le)
    rw [Subgroup.relIndex_sup_left, relIndex_unitFiltration K hk, h'] at eq
    exact Subgroup.relIndex_eq_one.mp (mul_left_cancel₀
      (pow_ne_zero _ (zero_lt_one.trans (one_lt_resCard K)).ne') (eq.trans (mul_one _).symm))
  refine le_antisymm le (fun x hx => ?_)
  by_contra hn
  let V := (fun y => y⁻¹ * x) ⁻¹' (B : Set Kˣ)ᶜ
  have vo : IsOpen V := hc.isOpen_compl.preimage (continuous_inv.mul continuous_const)
  have v1 : 1 ∈ V := by simpa [V] using hn
  obtain ⟨m, -, hm⟩ := (nhds_basis_unitFiltration K).mem_iff.mp (vo.mem_nhds v1)
  obtain ⟨y, hy, z, hz, he⟩ := Subgroup.mem_sup.mp (dense m hx)
  have hy' : y⁻¹ * x ∉ B := hm (unitFiltration_antitone K (Nat.le_add_left _ _) hy)
  exact hy' (by rwa [← he, inv_mul_cancel_left])

variable [LocalReciprocity]

private theorem un (w : LocalWeil K) :
    classArith K w ∈ unitFiltration K 0 ↔ toGalois K w ∈ AbsGal.inertia K := by
  rw [mem_zero, AbsGal.mem_inertia, ← Multiplicative.toAdd.injective.eq_iff, toAdd_one,
    degree_toGalois, Int.cast_eq_zero, ← ordHom_classArith]
  rfl

omit [LocalReciprocity] in
private theorem over {σ : AbsGal K} (h : σ ∈ AbsGal.inertia K) :
    ∃ w, toGalois K w = σ := by
  obtain ⟨w, hw, -⟩ := exists_lift_na σ 0
    (by rw [(AbsGal.mem_inertia _ _).mp h, toAdd_one, Int.cast_zero])
  exact ⟨w, hw⟩

theorem ramification [LubinLaw] {π : Kˣ} {x : ℕ → AlgClosure K}
    (hx : LubinTower π x) (r : ℝ)
    (h : 0 < r → ∀ n, (layer x n).fixingSubgroup.relIndex (AbsGal.upper K r)
      = resCard K ^ (n+1-⌈r⌉₊)) :
    (unitFiltration K ⌈r⌉₊).map (artLocal K).toMonoidHom =
      (AbsGal.upper K r).map (TopAb.mk _).toMonoidHom := by
  let H := (AbsGal.upper K r).comap (toGalois K).toMonoidHom
  have e : H.map (toGalois K).toMonoidHom = AbsGal.upper K r :=
    Subgroup.map_comap_eq_self (fun σ h => over K (AbsGal.upper_le_inertia K r h))
  suffices H.map (classArith K).toMonoidHom = unitFiltration K ⌈r⌉₊ by
    rw [← this, ← e, Subgroup.map_map, Subgroup.map_map]
    exact congrArg (fun f => H.map f) (MonoidHom.ext (artLocal_classArith K))
  rcases le_or_gt r 0 with hr | hr
  · rw [Nat.ceil_eq_zero.mpr hr, show H = (unitFiltration K 0).comap (classArith K).toMonoidHom from
      Subgroup.ext fun x => by
        dsimp only [H]
        rw [AbsGal.upper_of_nonpos K hr]
        exact (un K x).symm]
    exact Subgroup.map_comap_eq_self (fun x _ => surjective_classArith K x)
  refine detect K (Nat.ceil_pos.mpr hr) _
    ((isProperMap_classArith K).isClosedMap _ ((AbsGal.upper_isClosed K r).preimage
      (toGalois K).continuous)) (fun n => ?_)
  rw [← h hr, ← e, ← Subgroup.relIndex_comap, ← Subgroup.relIndex_comap,
    Subgroup.relIndex, Subgroup.relIndex]
  congr 1
  ext w
  have hz := (un K w).mpr (AbsGal.upper_le_inertia K r w.prop)
  change classArith K w ∈ unitFiltration K _ ↔ toGalois K w ∈ (layer x n).fixingSubgroup
  rw [← range_step (K := pack K), mem_step, LubinLaw.fix_iff hx (artLocal_classArith K w),
    (mem_zero _).mp hz, zpow_zero, div_one]

end OAI.NumberTheory.Langlands.LocalAssembly
