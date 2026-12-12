module

public import OAI.NumberTheory.Transcendence.Groups.Group.Basic
public import OAI.NumberTheory.Transcendence.Groups.Affine.Fiber

/-! # Dimension identities for algebraic groups -/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set Function
open scoped Pointwise

variable {X Y : Type} [Preaffine X] [Preaffine Y]
  [Group X]

@[simp] theorem zdim_univ_subgroup (G : Subgroup X) : zdim (univ : Set G) = zdim (G : Set X) :=
  zdim_univ_subtype

theorem zdim_subgroupOf {G H : Subgroup X} (h : G ≤ H) :
    zdim (G.subgroupOf H : Set H) = zdim (G : Set X) :=
  zdim_preimage_val (SetLike.coe_subset_coe.mpr h)

theorem zdim_map_subtype (G : Subgroup X) (H : Subgroup G) :
    zdim (H.map G.subtype : Set X) = zdim (H : Set G) :=
  zdim_image_val _

variable [RegularMul X]

theorem zInducing_mulLeft (x : X) : ZInducing (x * ·) :=
  zInducing_id.of_factors (regular_const.mul regular_id)
    ((regular_const (y := x⁻¹)).mul regular_id) (inv_mul_cancel_left _)

theorem zInducing_mulRight (x : X) : ZInducing (· * x) :=
  zInducing_id.of_factors (regular_id.mul regular_const)
    (regular_id.mul (regular_const (y := x⁻¹))) (fun _ => mul_inv_cancel_right ..)

theorem zdim_left_coset (x : X) (s : Set X) : zdim (x • s) = zdim s :=
  (zInducing_mulLeft x).zdim_image

theorem Regular.zdim_range_add_ker [Affine X] [ZFiniteType Y] [ZSeparated Y] [Group Y]
    {f : X →* Y} (hf : Regular f) :
    zdim (f.range : Set Y) + zdim (f.ker : Set X) = zdim (univ : Set X) := by
  rw [MonoidHom.coe_range, ← image_univ]
  refine (hf.zdim_eq_image_add zConstructible_univ univ_nonempty ?_).symm
  rintro _ ⟨x,-,rfl⟩
  rw [univ_inter, show (f : X → Y) ⁻¹' {f x} = x • (f.ker : Set X) by
    ext y
    simp [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]
    exact eq_comm.trans inv_mul_eq_one.symm]
  exact zdim_left_coset ..

variable [RegularInv X] [ZFiniteType X]

theorem zdim_zIdentityComponent (G : Subgroup X) :
    zdim (zIdentityComponent G : Set X) = zdim (G : Set X) := by
  obtain ⟨s, hs, e⟩ := exists_component_zdim_eq (show (G : Set X).Nonempty from ⟨1,G.one_mem⟩)
  obtain ⟨x,hx⟩ := hs.irreducible.nonempty
  rwa [hs.eq_smul_zIdentityComponent hx, zdim_left_coset] at e

theorem ZConnected.eq_of_le_of_zdim {G H : Subgroup X} (hH : ZConnected (H : Set X))
    (hG : ZClosed (G : Set X)) (hle : G ≤ H) (hd : zdim (H : Set X) ≤ zdim (G : Set X)) :
    G = H :=
  SetLike.coe_injective <|
    hH.zIrreducible_subgroup.eq_of_zdim_le hG ⟨1, G.one_mem⟩ hle hd
theorem ZClosed.zIdentityComponent_eq_iff {G H : Subgroup X} (hG : ZClosed (G : Set X))
    (hle : G ≤ H) :
    Groups.zIdentityComponent G = Groups.zIdentityComponent H ↔
       zdim (G : Set X) = zdim (H : Set X) := by
  rw [← zdim_zIdentityComponent, ← zdim_zIdentityComponent H]
  refine ⟨fun e => by rw [e], fun e => ?_⟩
  exact (zConnected_zIdentityComponent H).eq_of_le_of_zdim hG.zIdentityComponent
    (zIdentityComponent_mono hle) e.ge

theorem zIdentityComponent_eq_bot_iff_zdim [ZSeparated X] (G : Subgroup X) :
    zIdentityComponent G = ⊥ ↔ zdim (G : Set X) = 0 := by
  rw [← zdim_zIdentityComponent]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [e, Subgroup.coe_bot, zdim_eq_zero_iff]
    exact finite_singleton _
  · exact ((zConnected_zIdentityComponent G).eq_of_le_of_zdim zClosed_subgroup_bot
      bot_le (by rw [e]; exact Nat.zero_le _)).symm

end OAI.NumberTheory.Transcendence.Groups
