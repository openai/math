module

public import OAI.NumberTheory.Transcendence.Groups.Tangent.Subgroup
public import OAI.NumberTheory.Transcendence.Groups.Group.Commutator
public import OAI.NumberTheory.Transcendence.Groups.Lie.Theory

/-!
# Infinitesimal generation

Differentiate a dominant word map to compute the Lie algebra of a generated group.
As applications, generation by subgroups and commutator Lie identities.

Also assembles `TangentTheory`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set Function
open scoped commutatorElement Pointwise

/-! ## Words and Lie generation -/

section

variable {X Y : Type} [Preaffine X] [Group X] [RegularMul X]
  [Preaffine Y]
variable {G : Subgroup X} {f : Y → X}

/-- The right derivative takes values in the tangent subspace. -/
theorem Regular.dlog_mem (hf : Regular f) (hm : ∀ y, f y ∈ G) {y : Y} (D : ZTangent y) :
    hf.dlog y D ∈ subgroupTangent G := by
  exact ⟨_, (dlog_monoidHom_comp (p := G.subtype)
    regular_subtype_val (hf.subtype_mk hm) D).symm⟩

theorem Regular.exists_range_dlog [ZFiniteType X] [Affine Y] (hf : Regular f)
    (he : range f = G) :
    ∃ y, (hf.dlog y).range = subgroupTangent G := by
  have hm (y) : f y ∈ G := he.subset (mem_range_self y)
  have hr : range (fun y => (⟨_, hm y⟩ : G)) = univ := by
    refine eq_univ_iff_forall.mpr fun g => ?_
    obtain ⟨y, hy⟩ := show g.val ∈ range f from he.symm ▸ g.prop
    exact ⟨y, Subtype.ext hy⟩
  obtain ⟨_, _, ⟨y, hy⟩, hs⟩ :=
    (hf.subtype_mk hm).exists_zOpen_surjective_dmap (hr ▸ zClosure_univ)
  refine ⟨y, le_antisymm ?_ ?_⟩
  · rintro _ ⟨D, rfl⟩
    exact hf.dlog_mem hm D
  · rintro _ ⟨E, rfl⟩
    obtain ⟨E, rfl⟩ := (rightTriv (⟨_, hm y⟩ : G)).surjective E
    obtain ⟨D, rfl⟩ := hs y hy E
    exact ⟨D, dlog_monoidHom_comp (p := G.subtype)
      regular_subtype_val (hf.subtype_mk hm) D⟩

variable [RegularInv X] [Affine X]

/-- Lie algebra of a generated group is spanned by conjugates of right derivatives
of generating maps. -/
theorem subgroupTangent_le_of_generate {ι : Type*}
    {U : ι → Type} [∀ i, Preaffine (U i)] [∀ i, Affine (U i)]
    (p : ∀ i, U i → X)
    (hp : ∀ i, Regular (p i))
    (hi : ∀ i, ZIrreducible (range (p i)))
    (h1 : ∀ i, 1 ∈ range (p i))
    (he : zSubgroupClosure (⋃ i, range (p i)) = G)
    (P : Submodule ℂ (ZTangent (1 : X)))
    (hd : ∀ i, ∀ g ∈ G, ∀ u D, tangentAd g ((hp i).dlog u D) ∈ P) :
    subgroupTangent G ≤ P := by
  have hm (i : ι) (u : U i) : p i u ∈ G := by
    rw [← he]
    exact subset_zSubgroupClosure _ (mem_iUnion.mpr ⟨i, u, rfl⟩)
  have word (l : List ι) :
      ∃ (V : Type) (_ : Preaffine V) (_ : Affine V) (w : V → X) (hw : Regular w),
        range w = (l.map fun i => range (p i)).prod ∧
          ∀ g ∈ G, ∀ v D, tangentAd g (hw.dlog v D) ∈ P := by
    induction l with
    | nil =>
      refine ⟨X, inferInstance, inferInstance, fun _ => 1, regular_const, ?_, ?_⟩
      · simp; rfl
      · simp [Regular.dlog_const]
    | cons i l ih =>
      obtain ⟨V, _, _, w, hw, hew, hwd⟩ := ih
      refine ⟨U i × V, inferInstance, inferInstance, _,
        ((hp i).comp' regular_fst).mul (hw.comp' regular_snd), ?_, ?_⟩
      · rw [List.map_cons, List.prod_cons, ← hew]
        apply Subset.antisymm
        · rintro _ ⟨⟨u, v⟩, rfl⟩
          exact mul_mem_mul (mem_range_self u) (mem_range_self v)
        · rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
          exact ⟨(u, v), rfl⟩
      · intro g hg v D
        rw [Regular.dlog_mul ((hp i).comp' regular_fst) (hw.comp' regular_snd),
          map_add, (hp i).dlog_comp regular_fst rfl,
          hw.dlog_comp regular_snd rfl, ← Module.End.mul_apply, ← tangentAd_mul]
        exact P.add_mem (hd i g hg _ _) (hwd _ (G.mul_mem hg (hm i _)) _ _)
  obtain ⟨l, hel, _⟩ := exists_list_prod_eq_zSubgroupClosure h1 hi
    (fun i => (hp i).zConstructible_range)
  rw [he] at hel
  obtain ⟨V, _, _, w, hw, hew, hwd⟩ := word l
  obtain ⟨v, hv⟩ := hw.exists_range_dlog (hew.trans hel)
  rw [← hv]
  rintro _ ⟨D, rfl⟩
  simpa [tangentAd_one] using hwd 1 G.one_mem v D

theorem subgroupTangent_le_of_generate_subgroup {ι : Type*} (H : ι → Subgroup X)
    (hH : ∀ i, ZClosed (H i : Set X)) (hc : ∀ i, ZConnected (H i : Set X))
    (he : zSubgroupClosure (⋃ i, (H i : Set X)) = G)
    (P : Submodule ℂ (ZTangent (1 : X)))
    (hp : ∀ i, ∀ g ∈ G, ∀ D ∈ subgroupTangent (H i), tangentAd g D ∈ P) :
    subgroupTangent G ≤ P := by
  have : ∀ i, Affine (H i) := fun i => (hH i).affine_subgroup
  have eq (i) : (range fun x : H i => x.val) = (H i : Set X) := Subtype.range_val
  refine subgroupTangent_le_of_generate (fun i (x : H i) => x.val)
    (fun i => regular_subtype_val)
    (fun i => by simpa only [eq] using (hc i).zIrreducible_subgroup)
    (fun i => ⟨1, rfl⟩) (by simpa only [eq] using he) P ?_
  intro i g hg u D
  exact hp i g hg _ (regular_subtype_val.dlog_mem (fun x => x.prop) D)

end

/-! ## Group commutators -/

section

variable {X : Type} [Preaffine X] [Group X] [RegularMul X] [RegularInv X]

theorem Regular.dlog_commutator_right {Y : Type} [Preaffine Y]
    (g : X) {f : Y → X} (hf : Regular f) {y : Y} (D : ZTangent y) :
    ((regular_const (y := g)).commutatorElement hf).dlog y D =
      tangentAd g (hf.dlog y D) - tangentAd ⁅g, f y⁆ (hf.dlog y D) := by
  let hg := regular_const (X := Y) (y := g)
  let hi := regular_const (X := Y) (y := g⁻¹)
  change (((hg.mul hf).mul hi).mul hf.inv).dlog y D = _
  rw [dlog_mul ((hg.mul hf).mul hi) hf.inv, dlog_mul (hg.mul hf) hi, dlog_mul hg hf,
    dlog_const, dlog_const, LinearMap.zero_apply,
    map_zero, dlog_inv hf, map_neg, ← Module.End.mul_apply, ← tangentAd_mul,
    zero_add, add_zero]
  rfl

variable {G H : Subgroup X}

theorem tangentAd_sub_mem_subgroupTangent_commutator {g} (hg : g ∈ G)
    {D} (hD : D ∈ subgroupTangent H) :
    tangentAd g D - D ∈ subgroupTangent ⁅G, H⁆ := by
  obtain ⟨D, rfl⟩ := hD
  have h := ((regular_const (y := g)).commutatorElement regular_subtype_val).dlog_mem
    (fun x : H => Subgroup.commutator_mem_commutator hg x.prop) D
  rw [Regular.dlog_commutator_right g regular_subtype_val, Subgroup.coe_one,
    commutatorElement_one_right, tangentAd_one, LinearMap.id_apply,
    Regular.dlog_eq _ (show (1 : H).val = 1 from rfl), rightTriv_one] at h
  exact h

variable [Affine X]

theorem subgroupTangent_commutator_le_iff (hH : ZClosed (H : Set X))
    (hc : ZConnected (H : Set X)) (hn : H ≤ Subgroup.normalizer (G : Set X))
    (P : Submodule ℂ (ZTangent (1 : X))) :
    subgroupTangent ⁅G, H⁆ ≤ P ↔
      ∀ g ∈ G, ∀ D ∈ subgroupTangent H, tangentAd g D - D ∈ P := by
  refine ⟨fun h g hg D hD => h (tangentAd_sub_mem_subgroupTangent_commutator hg hD),
    fun hp => ?_⟩
  have := hH.affine_subgroup
  let f (g : G) (x : H) := ⁅g.val, x.val⁆
  have hf (g) : Regular (f g) := regular_const.commutatorElement regular_subtype_val
  have he : (⋃ g, range (f g)) = simpleCommutators G H := by
    ext x
    simp only [mem_iUnion, mem_range, f, simpleCommutators, mem_ofPred,
      Subtype.exists, exists_prop]
  apply subgroupTangent_le_of_generate f hf
  · intro g
    rw [← image_univ]
    exact hc.univ_subgroup.zIrreducible_univ.image (hf g)
  · intro g
    exact ⟨1, by simp [f]⟩
  · rw [he, ← zSubgroupClosure_closure, closure_simpleCommutators]
    exact (hH.commutator' hc G).zSubgroupClosure_eq
  · intro g k hk u D
    have hle : ⁅G,H⁆ ≤ G := Subgroup.le_normalizer_iff_commutator_le_left.mp hn
    unfold f
    rw [Regular.dlog_commutator_right g.val regular_subtype_val,
      map_sub, ← Module.End.mul_apply, ← tangentAd_mul,
      ← Module.End.mul_apply, ← tangentAd_mul]
    have hD : regular_subtype_val.dlog u D ∈ subgroupTangent H :=
      regular_subtype_val.dlog_mem (fun x => x.prop) D
    simpa using P.sub_mem (hp _ (G.mul_mem (hle hk) g.prop) _ hD)
      (hp _ (G.mul_mem (hle hk)
        (hle (Subgroup.commutator_mem_commutator g.prop u.prop))) _ hD)

end

/-! ## Matrix groups -/

attribute [local instance 100] LieRing.ofAssociativeRing

open Matrix ZTangent

variable {n : Type} [Fintype n] [DecidableEq n]
variable {G H : Subgroup (GL n ℂ)}

theorem glEquiv_tangentAd (g : GL n ℂ) (D : ZTangent (1 : GL n ℂ)) :
    glEquiv 1 (tangentAd g D) = g.val * glEquiv 1 D * (g⁻¹).val := by
  let p : GL n ℂ →* Matrix n n ℂ := Units.coeHom _
  have hp : VRegular p := vRegular_matrix.mpr regular_units_val
  exact deriv_tangentAd hp g D

theorem lieOf_le_iff_subgroupTangent_le (P : Submodule ℂ (Matrix n n ℂ)) :
    (lieOf G).toSubmodule ≤ P ↔ subgroupTangent G ≤ P.comap (glEquiv 1).toLinearMap := by
  change (∀ ⦃x⦄, x ∈ lieOf G → x ∈ P) ↔ _
  simp only [(glEquiv (1 : GL n ℂ)).surjective.forall, glEquiv_mem_lieOf]
  rfl

theorem lieOf_le_of_generate {ι : Type*} (H : ι → Subgroup (GL n ℂ))
    (hH : ∀ i, ZClosed (H i : Set (GL n ℂ)))
    (hc : ∀ i, ZConnected (H i : Set (GL n ℂ)))
    (he : zSubgroupClosure (⋃ i, (H i : Set (GL n ℂ))) = G)
    (P : Submodule ℂ (Matrix n n ℂ))
    (hp : ∀ i, ∀ g ∈ G, ∀ x ∈ lieOf (H i), g.val * x * (g⁻¹).val ∈ P) :
    (lieOf G).toSubmodule ≤ P := by
  rw [lieOf_le_iff_subgroupTangent_le]
  refine subgroupTangent_le_of_generate_subgroup H hH hc he _ ?_
  intro i g hg D hD
  change glEquiv 1 (tangentAd g D) ∈ P
  rw [glEquiv_tangentAd]
  exact hp i g hg _ (glEquiv_mem_lieOf.mpr hD)

theorem conj_sub_mem_lieOf_commutator {g} (hg : g ∈ G)
    {x} (hx : x ∈ lieOf H) :
    g.val * x * (g⁻¹).val - x ∈ lieOf ⁅G, H⁆ := by
  obtain ⟨D, rfl⟩ := (glEquiv (1 : GL n ℂ)).surjective x
  rw [glEquiv_mem_lieOf] at hx
  rw [← glEquiv_tangentAd, ← map_sub, glEquiv_mem_lieOf]
  exact tangentAd_sub_mem_subgroupTangent_commutator hg hx

theorem lieOf_commutator_le_iff_conj (hH : ZClosed (H : Set (GL n ℂ)))
    (hc : ZConnected (H : Set (GL n ℂ))) (hn : H ≤ Subgroup.normalizer (G : Set (GL n ℂ)))
    (P : Submodule ℂ (Matrix n n ℂ)) :
    (lieOf ⁅G, H⁆).toSubmodule ≤ P ↔
      ∀ g ∈ G, ∀ x ∈ lieOf H, g.val * x * (g⁻¹).val - x ∈ P := by
  rw [lieOf_le_iff_subgroupTangent_le, subgroupTangent_commutator_le_iff hH hc hn]
  simp only [(glEquiv (1 : GL n ℂ)).surjective.forall, glEquiv_mem_lieOf,
    Submodule.mem_comap, LinearEquiv.coe_coe, map_sub, glEquiv_tangentAd]

section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem VRegular.diff_mem_iff {X : Type} [Preaffine X] [Affine X]
    (hc : ZConnected (univ : Set X)) {f : X → V}
    (hf : VRegular f) (P : Submodule ℂ V) (a : X) :
    (∀ x, f x - f a ∈ P) ↔ ∀ x, ∀ D : ZTangent x, D.deriv f ∈ P := by
  constructor
  · intro h x D
    have h' := D.deriv_mem P h
    rwa [deriv_sub _ hf vRegular_const, ZTangent.deriv_const, sub_zero] at h'
  · intro h x
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp fun l hl => ?_
    rw [map_sub, sub_eq_zero]
    refine (hf l).eq_of_dmap_zero hc ?_ x a
    intro y
    refine LinearMap.ext fun D => ext_complex ?_
    rw [Regular.dmapTo_eval _ _ _ regular_id, LinearMap.zero_apply, zero_eval]
    rw [show (fun x => id (l (f x))) = (fun x => l (f x)) from rfl, ← dual_deriv D hf]
    exact (Submodule.mem_dualAnnihilator _).mp hl _ (h y D)

variable {ρ : Representation ℂ G V}

theorem CoeffRegular.lieDeriv_rightLie (hr : CoeffRegular ρ)
    (v : V) {g : G} (D : ZTangent g) :
    lieDeriv ρ hr.vRegular (rightLie g D) (ρ g v) = D.deriv (fun x => ρ x v) := by
  obtain ⟨D, rfl⟩ := (rightTriv g).symm.surjective D
  rw [rightLie_eq, LinearEquiv.apply_symm_apply, lieDeriv_tangentLie, deriv_apply _ hr.vRegular,
    rightTriv_symm_apply, dmapTo_deriv _ _ _ (show VRegular _ from hr v)]
  apply deriv_congr
  intro x
  rw [map_mul]
  rfl

theorem ZClosed.rep_diff_mem_iff (hG : ZClosed (G : Set (GL n ℂ)))
    (hc : ZConnected (G : Set (GL n ℂ))) (hr : CoeffRegular ρ)
    (P : Submodule ℂ V) (v : V) :
    (∀ g, ρ g v - v ∈ P) ↔
      ∀ g, ∀ x : lieOf G, lieDeriv ρ hr.vRegular x (ρ g v) ∈ P := by
  have := hG.affine_subgroup
  have h := VRegular.diff_mem_iff hc.univ_subgroup (show VRegular _ from hr v) P 1
  simp only [map_one, Module.End.one_apply] at h
  rw [h]
  refine forall_congr' fun g => ?_
  simp only [(rightLie g).surjective.forall, hr.lieDeriv_rightLie]

end

/-- Adjoint representation on all ambient matrices. -/
def ambientAd (G : Subgroup (GL n ℂ)) :
    Representation ℂ G (Matrix n n ℂ) where
  toFun g := (conjMatrix g.val).toLinearMap
  map_one' := LinearMap.ext fun x => by simp [conjMatrix_apply]
  map_mul' g h := LinearMap.ext fun x => by simp [conjMatrix_apply, mul_assoc]

theorem ambientAd_apply (g : G) (x : Matrix n n ℂ) :
    ambientAd G g x = g.val.val * x * (g.val⁻¹).val := rfl

theorem coeffRegular_ambientAd (G : Subgroup (GL n ℂ)) :
    CoeffRegular (ambientAd G) := by
  intro x
  exact ((vRegular_matIncl G).mul vRegular_const).mul ((vRegular_matIncl G).comp regular_inv)

theorem lieDeriv_ambientAd (x : lieOf G) (y : Matrix n n ℂ) :
    lieDeriv (ambientAd G) (coeffRegular_ambientAd G).vRegular x y = ⁅x.val, y⁆ := by
  obtain ⟨D, rfl⟩ := (tangentLie G).surjective x
  rw [lieDeriv_tangentLie, deriv_apply _ (coeffRegular_ambientAd G).vRegular]
  exact deriv_conj (vRegular_matIncl G) D y

theorem conj_mem_lieOf_of_mapsTo {g : GL n ℂ}
    (h : ∀ a ∈ G, g * a * g⁻¹ ∈ H)
    {x : Matrix n n ℂ} (hx : x ∈ lieOf G) :
    g.val * x * (g⁻¹).val ∈ lieOf H := by
  obtain ⟨D, rfl⟩ := (glEquiv (1 : GL n ℂ)).surjective x
  rw [glEquiv_mem_lieOf] at hx
  rw [← glEquiv_tangentAd, glEquiv_mem_lieOf]
  exact dmapTo_mem_subgroupTangent (regular_const.mulAut_conj regular_id) _
    (fun a => h a) hx

theorem conj_mem_lieOf_of_normalizer {g : GL n ℂ}
    (hg : g ∈ Subgroup.normalizer (H : Set (GL n ℂ)))
    {x : Matrix n n ℂ} (hx : x ∈ lieOf H) :
    g.val * x * (g⁻¹).val ∈ lieOf H :=
  conj_mem_lieOf_of_mapsTo (fun a => (Subgroup.mem_normalizer_iff.mp hg a).mp) hx

theorem repStable_lieOf_of_normalizer
    (hn : G ≤ Subgroup.normalizer (H : Set (GL n ℂ))) :
    RepStable (ambientAd G) (lieOf H).toSubmodule :=
  fun g _ hx => conj_mem_lieOf_of_normalizer (hn g.prop) hx

theorem conj_mapsTo_iff (hG : ZClosed (G : Set (GL n ℂ)))
    (hc : ZConnected (G : Set (GL n ℂ))) (hH : ZClosed (H : Set (GL n ℂ)))
    {g : GL n ℂ} :
    (∀ a ∈ G, g * a * g⁻¹ ∈ H) ↔
      ∀ x ∈ lieOf G, g.val * x * (g⁻¹).val ∈ lieOf H := by
  refine ⟨fun h _ hx => conj_mem_lieOf_of_mapsTo h hx, fun h => ?_⟩
  let f := (MulAut.conj g).toMonoidHom
  have hf : Regular f := regular_const.mulAut_conj regular_id
  change G ≤ H.comap f
  have hz : ZClosed (H.comap f : Set (GL n ℂ)) := hH.preimage hf
  rw [← (subgroupTangent_le_iff hG hz).trans
    (show _ ↔ G ≤ H.comap f by rw [zConnected_iff_zIdentityComponent.mp hc])]
  intro D hD
  rw [mem_subgroupTangent_comap _ hf hH, ← glEquiv_mem_lieOf]
  change glEquiv 1 (tangentAd g D) ∈ _
  rw [glEquiv_tangentAd]
  exact h _ (glEquiv_mem_lieOf.mpr hD)

theorem le_normalizer_iff_repStable (hH : ZClosed (H : Set (GL n ℂ)))
    (hc : ZConnected (H : Set (GL n ℂ))) :
    G ≤ Subgroup.normalizer (H : Set (GL n ℂ)) ↔
      RepStable (ambientAd G) (lieOf H).toSubmodule := by
  refine ⟨repStable_lieOf_of_normalizer, fun h => ?_⟩
  have he (g) (hg : g ∈ G) : ∀ a ∈ H, g * a * g⁻¹ ∈ H :=
    (conj_mapsTo_iff hH hc hH).mpr (fun _ hx => h ⟨_,hg⟩ hx)
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  refine fun a => ⟨he g hg a, fun ha => ?_⟩
  simpa [mul_assoc] using he _ (G.inv_mem hg) _ ha

theorem repStable_ambientAd_iff (hG : ZClosed (G : Set (GL n ℂ)))
    (hc : ZConnected (G : Set (GL n ℂ)))
    (P : Submodule ℂ (Matrix n n ℂ)) :
    RepStable (ambientAd G) P ↔ ∀ x ∈ lieOf G, ∀ y ∈ P, ⁅x,y⁆ ∈ P := by
  rw [hG.repStable_iff_lieDeriv hc (coeffRegular_ambientAd _)]
  simp only [lieDeriv_ambientAd, Subtype.forall]

theorem lie_mem_lieOf_commutator {x y} (hx : x ∈ lieOf G) (hy : y ∈ lieOf H) :
    ⁅x,y⁆ ∈ lieOf ⁅G,H⁆ := by
  obtain ⟨D, rfl⟩ := hx
  have hv : VRegular (fun g => ambientAd G g y) := coeffRegular_ambientAd G y
  have h := D.deriv_mem (lieOf ⁅G,H⁆).toSubmodule (f := fun g => ambientAd G g y - y)
    (fun g => conj_sub_mem_lieOf_commutator g.prop hy)
  rw [deriv_sub _ hv vRegular_const, ZTangent.deriv_const, sub_zero] at h
  change D.deriv (fun g => matIncl G g * y * matIncl G g⁻¹) ∈ _ at h
  rw [deriv_conj (vRegular_matIncl G)] at h
  exact h

theorem lie_mem_lieOf_of_normalizer (hn : G ≤ Subgroup.normalizer (H : Set (GL n ℂ)))
    {x y} (hx : x ∈ lieOf G) (hy : y ∈ lieOf H) :
    ⁅x,y⁆ ∈ lieOf H :=
  lieOf_mono (Subgroup.le_normalizer_iff_commutator_le_right.mp hn)
    (lie_mem_lieOf_commutator hx hy)

theorem lieOf_commutator_le_iff
    (hG : ZClosed (G : Set (GL n ℂ))) (hg : ZConnected (G : Set (GL n ℂ)))
    (hH : ZClosed (H : Set (GL n ℂ))) (hh : ZConnected (H : Set (GL n ℂ)))
    (hn : G ≤ Subgroup.normalizer (H : Set (GL n ℂ)))
    (hn' : H ≤ Subgroup.normalizer (G : Set (GL n ℂ)))
    (P : Submodule ℂ (Matrix n n ℂ)) :
    (lieOf ⁅G, H⁆).toSubmodule ≤ P ↔
      ∀ x ∈ lieOf G, ∀ y ∈ lieOf H, ⁅x, y⁆ ∈ P := by
  refine ⟨fun h _ hx _ hy => h (lie_mem_lieOf_commutator hx hy), fun h => ?_⟩
  rw [lieOf_commutator_le_iff_conj hH hh hn']
  intro g hmem y hy
  refine (hG.rep_diff_mem_iff hg (coeffRegular_ambientAd G) P y).mpr ?_ ⟨g, hmem⟩
  intro a x
  rw [lieDeriv_ambientAd]
  exact h _ x.prop _ (repStable_lieOf_of_normalizer hn a hy)

theorem lieOf_commutator_self_le_iff
    (hG : ZClosed (G : Set (GL n ℂ))) (hg : ZConnected (G : Set (GL n ℂ)))
    (P : Submodule ℂ (Matrix n n ℂ)) :
    (lieOf ⁅G, G⁆).toSubmodule ≤ P ↔
      ∀ x ∈ lieOf G, ∀ y ∈ lieOf G, ⁅x, y⁆ ∈ P :=
  lieOf_commutator_le_iff hG hg hG hg Subgroup.le_normalizer Subgroup.le_normalizer P

theorem lieOf_commutator_self
    (hG : ZClosed (G : Set (GL n ℂ))) (hg : ZConnected (G : Set (GL n ℂ))) :
    (lieOf ⁅G, G⁆).toSubmodule =
      Submodule.span ℂ {z | ∃ x ∈ lieOf G, ∃ y ∈ lieOf G, ⁅x, y⁆ = z} := by
  refine le_antisymm ((lieOf_commutator_self_le_iff hG hg _).mpr
    fun x hx y hy => Submodule.subset_span ⟨x, hx, y, hy, rfl⟩) ?_
  rw [Submodule.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact lie_mem_lieOf_commutator hx hy

/-! ## Discharge -/

theorem TangentTheory.assemblyStep : TangentTheory where
  matrix hG := {
    closed := hG
    finrank_lieOf := hG.finrank_lieOf
    lieOf_le_iff := hG.lieOf_le_iff
    lieOf_bot_iff := hG.lieOf_bot_iff
    lieOf_inf := hG.lieOf_inf
    mem_lieOf_preimage := hG.mem_lieOf_preimage
    lieOf_le_of_generate := lieOf_le_of_generate
    repStable hc _ hr P := (hG.repStable_iff_lieDeriv hc hr P).mpr
    mem_lieOf_subgroupCenter := hG.mem_lieOf_subgroupCenter
    fixed hc _ hr v := (hG.fixed_iff_lieDeriv hc hr v).mpr }
  finrank_tangent := finrank_tangent_group
  dmap_surjective f hf hs := Regular.surjective_dmapTo_of_surjective f hf hs _
  dmap_injective_iff := Regular.injective_dmapTo_iff
  eq_of_dmap := Regular.eq_of_dmapTo
  exists_zOpen hf x hs := by
    obtain ⟨s, ho, hx, hi⟩ := hf.exists_zOpen_mem_of_surjective_dmap (zSmoothAt_group x) hs
    exact ⟨s, ho, ⟨_,hx⟩, hi⟩

/-! ## Integrating Lie subalgebras

`lieSubgroup L` is right adjoint to taking Lie algebras of connected groups.
It integrates all nilpotent elements and integral semisimple elements (cocharacter
derivatives) of `L`. Thus any Lie subalgebra generated by those is algebraic.
-/

theorem lieOf_iSup {ι : Type*} (H : ι → Subgroup (GL n ℂ))
    (hH : ∀ i, ZClosed (H i : Set (GL n ℂ)))
    (hc : ∀ i, ZConnected (H i : Set (GL n ℂ))) :
    lieOf (⨆ i, H i) = ⨆ i, lieOf (H i) := by
  let P := ⨆ i, lieOf (H i)
  have hle (i) : lieOf (H i) ≤ P := le_iSup (fun i => lieOf (H i)) i
  let f : GL n ℂ →* (⊤ : Subgroup (GL n ℂ)) :=
    (MonoidHom.id _).codRestrict _ (fun _ => trivial)
  have hs : (⨆ i, H i) ≤ (subspaceStab (ambientAd ⊤) P.toSubmodule).comap f := by
    refine iSup_le fun i g hg y hy => ?_
    exact (repStable_ambientAd_iff (hH i) (hc i) P.toSubmodule).mpr
      (fun _ hx _ => P.lie_mem (hle i hx)) ⟨g,hg⟩ hy
  refine le_antisymm (lieOf_le_of_generate H hH hc ?_ P.toSubmodule
    (fun i _ hg _ hx => hs hg _ (hle i hx)))
    (iSup_le fun i => lieOf_mono (le_iSup H i))
  rw [← zSubgroupClosure_closure, ← Subgroup.iSup_eq_closure]
  exact (zClosed_iSup_connected hH hc).zSubgroupClosure_eq

variable (L : LieSubalgebra ℂ (Matrix n n ℂ))

def lieSubgroup : Subgroup (GL n ℂ) :=
  ⨆ G : {G : Subgroup (GL n ℂ) // ZClosed (G : Set (GL n ℂ)) ∧
    ZConnected (G : Set (GL n ℂ)) ∧ lieOf G ≤ L}, G.val

theorem zClosed_lieSubgroup : ZClosed (lieSubgroup L : Set (GL n ℂ)) :=
  zClosed_iSup_connected (fun G => G.prop.1) (fun G => G.prop.2.1)

theorem zConnected_lieSubgroup : ZConnected (lieSubgroup L : Set (GL n ℂ)) :=
  zConnected_iSup (fun G => G.prop.2.1)

theorem lieOf_lieSubgroup_le : lieOf (lieSubgroup L) ≤ L := by
  rw [lieSubgroup, lieOf_iSup]
  · exact iSup_le fun G => G.prop.2.2
  · exact fun G => G.prop.1
  · exact fun G => G.prop.2.1

theorem le_lieSubgroup_iff (hG : ZClosed (G : Set (GL n ℂ)))
    (hc : ZConnected (G : Set (GL n ℂ))) :
    G ≤ lieSubgroup L ↔ lieOf G ≤ L :=
  ⟨fun h => (lieOf_mono h).trans (lieOf_lieSubgroup_le L),
   fun h => le_iSup_of_le (i := ⟨G, hG, hc, h⟩) le_rfl⟩

theorem lieSubgroup_le (hG : ZClosed (G : Set (GL n ℂ)))
    (h : L ≤ lieOf G) : lieSubgroup L ≤ G := by
  have hz := (zClosed_lieSubgroup L).lieOf_le_iff hG
  rw [zConnected_iff_zIdentityComponent.mp (zConnected_lieSubgroup L)] at hz
  exact hz.mp ((lieOf_lieSubgroup_le L).trans h)

theorem lieSubgroup_mono : Monotone (lieSubgroup (n := n)) :=
  fun L _ h => (le_lieSubgroup_iff _ (zClosed_lieSubgroup L) (zConnected_lieSubgroup L)).mpr
    ((lieOf_lieSubgroup_le L).trans h)

theorem lieSubgroup_lieOf (hG : ZClosed (G : Set (GL n ℂ))) :
    lieSubgroup (lieOf G) = zIdentityComponent G := by
  have hc := (zIrreducible_zIdentityComponent G).zConnected
  refine le_antisymm (lieSubgroup_le _ hG.zIdentityComponent (lieOf_component G).ge)
    ((le_lieSubgroup_iff _ hG.zIdentityComponent hc).mpr (lieOf_component G).le)

theorem range_le_lieSubgroup {X : Type} [Group X] [Preaffine X]
    [RegularMul X] [RegularInv X] [Affine X]
    (hc : ZConnected (univ : Set X)) (f : X →* GL n ℂ) (hf : Regular f)
    (h : ∀ D : ZTangent (1 : X), D.deriv (fun x => (f x).val) ∈ L) :
    f.range ≤ lieSubgroup L := by
  let := TangentTheory.assemblyStep
  rw [le_lieSubgroup_iff _ hf.zClosed_monoidHom_range (hf.zConnected_monoidHom_range hc)]
  intro x hx
  obtain ⟨D, rfl⟩ := (mem_lieOf_range f hf).mp hx
  exact h D

theorem cochar_mem_lieSubgroup (f : ℂˣ →* GL n ℂ) (hf : Regular f)
    (h : cocharDeriv f ∈ L) (t : ℂˣ) :
    f t ∈ lieSubgroup L := by
  refine range_le_lieSubgroup _ zIrreducible_univ_units.zConnected f hf ?_ ⟨t,rfl⟩
  intro D
  rw [D.eq_smul_unitsDir, smul_deriv]
  exact L.smul_mem _ h

theorem cocharDeriv_mem_lieOf_lieSubgroup (f : ℂˣ →* GL n ℂ) (hf : Regular f)
    (h : cocharDeriv f ∈ L) :
    cocharDeriv f ∈ lieOf (lieSubgroup L) :=
  deriv_mem_lieOf hf (cochar_mem_lieSubgroup L f hf h) (map_one f) unitsDir

theorem nilExp_mem_lieSubgroup_iff {x : Matrix n n ℂ} (hx : IsNilpotent x) :
    nilExp x ∈ lieSubgroup L ↔ x ∈ L := by
  refine ⟨fun h => lieOf_lieSubgroup_le L
    ((zClosed_lieSubgroup L).mem_lieOf_of_nilExp_mem hx h), fun h => ?_⟩
  refine range_le_lieSubgroup _ zIrreducible_univ_additive.zConnected (nilExpHom x hx)
    (regular_nilExpHom hx) ?_ ⟨_, nilExpHom_ofAdd_one hx⟩
  intro D
  rw [D.eq_smul_additiveDir, smul_deriv]
  apply L.smul_mem
  change additiveDeriv _ ∈ L
  rwa [additiveDeriv_nilExpHom]

theorem mem_lieOf_lieSubgroup_of_nilpotent {x : Matrix n n ℂ}
    (hx : IsNilpotent x) (h : x ∈ L) :
    x ∈ lieOf (lieSubgroup L) :=
  (zClosed_lieSubgroup L).mem_lieOf_of_nilExp_mem hx
    ((nilExp_mem_lieSubgroup_iff _ hx).mpr h)

theorem lieOf_lieSubgroup_of_nilpotent (h : ∀ x ∈ L, IsNilpotent x) :
    lieOf (lieSubgroup L) = L :=
  le_antisymm (lieOf_lieSubgroup_le L) fun x hx =>
    mem_lieOf_lieSubgroup_of_nilpotent L (h x hx) hx

end OAI.NumberTheory.Transcendence.Groups
