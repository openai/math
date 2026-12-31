module

public import OAI.NumberTheory.Langlands.Placed
public import OAI.NumberTheory.Langlands.GM.Lie

/-!
# Local density and exponentials in identity component
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {X Y : Matrix ι ι ℂ}


open LAG Filter Set Topology

lemma Placed.local_z (p : Placed G) {s : Set Aˣ}
    (h : ∀ᶠ x in 𝓝 1, x ∈ G → x ∈ s) :
    (idComp ℂ G : Set Aˣ) ⊆ zClosure ℂ s := by
  let H := idComp ℂ G
  let K : Set Aˣ := ↑(H ⊓ unitaryGrp ι)
  let t (x : Aˣ) := (fun y => x⁻¹ * y) ⁻¹' zClosure ℂ s
  have ht (x) : ZClosed ℂ (t x) :=
    zClosed_zClosure.preimage (regular_const.mul regular_id)
  have aux (x) (_ : x ∈ K) : {y | y ∈ K → y ∈ t x} ∈ 𝓝 x := by
    rename_i hx
    have tend : Tendsto (fun y => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
      simpa using! (continuous_const.mul continuous_id (f := fun _ => x⁻¹)).tendsto x
    filter_upwards [tend.eventually h] with y hy using fun hy' =>
      subset_zClosure (hy (idComp_le (H.mul_mem (H.inv_mem hx.1) hy'.1)))
  obtain ⟨I, hI, cov⟩ := p.id_comp.isCompact.elim_nhds_subcover _ aux
  have cov' : K ⊆ ⋃ x ∈ (I : Set Aˣ), t x := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (cov hy)
    exact mem_iUnion₂.mpr ⟨x,hx,hxy hy⟩
  have zz : (H : Set Aˣ) ⊆ _ := subset_trans (show (H : Set Aˣ) ⊆ zClosure ℂ K from p.id_comp.dense)
    (zClosure_minimal cov' (zClosed_biUnion I.finite_toSet (fun x _ => ht x)))
  obtain ⟨x,hx,hsub⟩ := zIrred_idComp.subset_of_biUnion I.finite_toSet (fun x _ => ht x) zz
  intro y hy
  have e : x⁻¹ * (x*y) ∈ zClosure ℂ s := hsub (H.mul_mem (hI x hx).1 hy)
  simpa using e

lemma uexp_nsmul (X : A) (n : ℕ) : uexp (n • X) = uexp X ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, uexp_add, ih, pow_succ]
    exact (Commute.refl X).smul_left n

lemma Tangent.component {X : A} (h : Tangent G X) : Tangent (idComp ℂ G) X := by
  intro z
  let H := (idComp ℂ G).subgroupOf G
  have hn : H.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have hn' : (H.index : ℂ) ≠ 0 := by exact_mod_cast hn
  have hh : uexp ((z / H.index) • X) ^ H.index ∈ idComp ℂ G :=
    H.pow_index_mem (⟨_, h (z / H.index)⟩ : G)
  rw [← uexp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_div_cancel₀ _ hn'] at hh
  exact hh

lemma Tangent.exp_comp (hx : Tangent G X) : uexp X ∈ idComp ℂ G :=
  hx.component.uexp_mem
