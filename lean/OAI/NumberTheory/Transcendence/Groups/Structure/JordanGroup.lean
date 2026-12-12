module

public import OAI.NumberTheory.Transcendence.Groups.Torus.Split
public import OAI.NumberTheory.Transcendence.Groups.Structure.SSDiagonal
public import OAI.NumberTheory.Transcendence.Groups.Lie.Generate
import OAI.NumberTheory.Transcendence.Groups.Group.Coordinates
import OAI.NumberTheory.Transcendence.Groups.Affine.Fiber
import OAI.NumberTheory.Transcendence.Groups.RSys.SubGroup
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.GroupTheory.NoncommCoprod
import OAI.NumberTheory.Transcendence.Groups.RSys.Joint

/-!
# Jordan decomposition in linear algebraic groups

Jordan decomposition in closed groups, and Lie algebra structure through
commutative subgroups. In particular a Lie element trace orthogonal to all
cocharacters must be nilpotent, by positivity on tori.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Set Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {G H : Subgroup (GL n ℂ)}

/-! ## Diagonalizable groups of matrices -/

lemma isSS_of_basis {A : Matrix n n ℂ} (b : Basis n ℂ (n → ℂ))
    (d : n → ℂ) (h : ∀ i, A *ᵥ b i = d i • b i) :
    IsSS A := by
  let e := Matrix.toLinAlgEquiv'.trans (LinearMap.toMatrixAlgEquiv b)
  have he : e A = diagonal d := by
    ext i j
    change (LinearMap.toMatrix b b (Matrix.toLin' A)) i j = _
    simp [LinearMap.toMatrix_apply, h, diagonal_apply, Finsupp.single_apply]
    split <;> simp_all [eq_comm]
  obtain ⟨p,hp,hz⟩ := isSS_iff_exists_annihilator.mp (isSS_diagonal d)
  refine isSS_iff_exists_annihilator.mpr ⟨p,hp,e.injective ?_⟩
  rw [← Polynomial.aeval_algHom_apply, he, hz, map_zero]

lemma Diagonalizable.isSS (hd : Diagonalizable G) {g} (hg : g ∈ G) :
    IsSS g.val := by
  obtain ⟨b,χ,-,he,-⟩ := hd.weight_basis
  exact isSS_of_basis _ _ (he ⟨g,hg⟩)

lemma Diagonalizable.isSS_lie (hd : Diagonalizable G) {x} (hx : x ∈ lieOf G) :
    IsSS x := by
  obtain ⟨b,χ,-,-,he⟩ := hd.weight_basis
  exact isSS_of_basis _ _ (he ⟨x,hx⟩)

lemma diagonalizable_zSubgroupClosure {s : Set (GL n ℂ)}
    (hs : ∀ g ∈ s, IsSS g.val) (hc : ∀ g ∈ s, ∀ h ∈ s, Commute g h) :
    Diagonalizable (zSubgroupClosure s) := by
  let f (g : s) : Module.End ℂ (n → ℂ) := Matrix.toLinAlgEquiv' g.val.val
  have hi :=
    Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute f
      (fun g h _ =>
        ((hc g.val g.prop h.val h.prop).map (Units.coeHom _)).map Matrix.toLinAlgEquiv')
      (fun _ => Module.End.iSup_maxGenEigenspace_eq_top _)
  rw [diagonalizable_iff_split, SplitWeights, ← top_le_iff]
  rw [← hi]
  refine iSup_le (fun d v hv => ?_)
  have he (g : s) : g.val.val *ᵥ v = d g • v := by
    have hh := iInf_le (fun i => (f i).maxGenEigenspace (d i)) g hv
    have hs' : (f g).IsSemisimple := hs g.val g.prop
    rw [hs'.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at hh
    exact Module.End.mem_eigenspace_iff.mp hh
  have hz : zSubgroupClosure s ≤ glSubStabilizer (ℂ ∙ v) := by
    rw [zSubgroupClosure_le_iff (zClosed_glSubStabilizer _)]
    intro g hg
    apply mem_glSubStabilizer.mpr
    intro x hx
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [mulVec_smul, he ⟨g,hg⟩, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  have hs : RepStable (tautRep (zSubgroupClosure s)) (ℂ ∙ v) :=
    fun g => mem_glSubStabilizer.mp (hz g.prop)
  obtain ⟨χ,hχ⟩ := (repStable_span_singleton _).mp hs
  exact Submodule.mem_iSup_of_mem χ hχ

lemma diagonalizable_iff_isSS :
    Diagonalizable G ↔ (∀ g ∈ G, IsSS g.val) ∧ (∀ g ∈ G, ∀ h ∈ G, Commute g h) :=
  ⟨fun h => ⟨fun _ hg => h.isSS hg,
    fun g hg k hk => (h.commute ⟨g,hg⟩ ⟨k,hk⟩).map G.subtype⟩,
   fun ⟨hs,hc⟩ => (diagonalizable_zSubgroupClosure hs hc).subgroup_GL
     (subset_zSubgroupClosure _)⟩

lemma IsSS.diagonalizable_closure {g : GL n ℂ} (hs : IsSS g.val) :
    Diagonalizable (zSubgroupClosure ({g} : Set (GL n ℂ))) := by
  apply diagonalizable_zSubgroupClosure
  · simpa
  · simp

lemma ZClosed.map_isSS (hG : ZClosed (G : Set (GL n ℂ)))
    (f : G →* GL m ℂ) (hf : Regular f) {g : G} (hs : IsSS g.val.val) :
    IsSS (f g).val := by
  have hle : zSubgroupClosure ({g.val} : Set (GL n ℂ)) ≤ G :=
    zSubgroupClosure_minimal (singleton_subset_iff.mpr g.prop) hG
  let i := Subgroup.inclusion hle
  have hd := hs.diagonalizable_closure.range_GL (f.comp i)
    (hf.comp (regular_subgroup_inclusion hle))
  exact hd.isSS ⟨⟨g.val, subset_zSubgroupClosure _ rfl⟩, rfl⟩

private lemma map_ssPart_GL (f : GL n ℂ →* GL m ℂ) (hf : Regular f) (g : GL n ℂ) :
    f (ssPart g) = ssPart (f g) := by
  let f' := f.comp (⊤ : Subgroup (GL n ℂ)).subtype
  have hr : Regular f' := hf.comp regular_subtype_val
  have hz : ZClosed (SetLike.coe (⊤ : Subgroup (GL n ℂ))) := zClosed_univ
  exact (jordan_unique
    (hz.map_isSS f' hr (g := ⟨_, trivial⟩) (isSS_ssPart g))
    (hz.map_isUnip f' hr (g := ⟨_, trivial⟩) (isUnip_uPart g))
    ((commute_parts g).map f)
    ((map_mul f ..).symm.trans (congrArg f (ssPart_mul_uPart g)))).1.symm

lemma ssPart_mem_span (g : GL n ℂ) :
    (ssPart g).val ∈ Submodule.span ℂ (range (fun i : ℕ => g.val ^ i)) := by
  let e := Matrix.toLinAlgEquiv' (R := ℂ) (n := n)
  obtain ⟨N,hNm,S,hSm,hN,hS,h⟩ := End.exists_isNilpotent_isSemisimple (f := e g.val)
  have hc₁ : Commute N S :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute hSm
      (Algebra.commute_of_mem_adjoin_singleton_of_commute hNm (.refl _)).symm
  have hc₂ := ((commute_ssPart g).map (Units.coeHom _)).sub_left (.refl _)
  have he : S = e (ssPart g).val :=
    (End.isNilpotent_isSemisimple_unique hN hS ((isNilpotent_sub_ssPart g).map e)
      (isSS_ssPart g) hc₁ (hc₂.map e)
      (by rw [← h]; simp [e])).2
  have hz : S ∈ (Algebra.adjoin ℂ {g.val}).map e.toAlgHom := by
    rwa [← Algebra.adjoin_image, image_singleton]
  obtain ⟨x,hx,hx'⟩ := hz
  change x ∈ Algebra.adjoin ℂ {g.val} at hx
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span,
    ← Submonoid.powers_eq_closure] at hx
  rwa [← e.injective (hx'.trans he)]

private lemma ssPart_coeff (g : GL n ℂ) (u v : n → ℂ)
    (h : ∀ i : ℕ, v ⬝ᵥ (g.val ^ i *ᵥ u) = 0) :
    v ⬝ᵥ ((ssPart g).val *ᵥ u) = 0 := by
  suffices ∀ x ∈ Submodule.span ℂ (range (fun i : ℕ => g.val ^ i)), v ⬝ᵥ (x *ᵥ u) = 0 from
    this _ (ssPart_mem_span g)
  intro x hx
  induction hx using Submodule.span_induction with
  | mem _ hx => obtain ⟨i,rfl⟩ := hx; exact h i
  | zero => simp
  | add _ _ _ _ hx hy => rw [add_mulVec, dotProduct_add, hx, hy, add_zero]
  | smul _ _ _ hx => rw [smul_mulVec, dotProduct_smul, hx, smul_zero]

/-- Semisimple part belongs to any closed subgroup containing an element.
Indeed it belongs to the closure of the natural powers: under any
representation of GL, its image belongs to the span of their images. -/
lemma ssPart_mem_zClosure (g : GL n ℂ) :
    ssPart g ∈ zClosure (range (fun i : ℕ => g ^ i)) := by
  rw [mem_zClosure_iff]
  intro f h
  obtain ⟨e,u,v,hf⟩ := (regular_iff.mpr f.prop).exists_coeff
  rw [hf, map_ssPart_GL _ e.regular_eval]
  refine ssPart_coeff _ _ _ (fun i => ?_)
  rw [← Units.val_pow_eq_pow_val, ← map_pow, ← hf]
  exact h _ ⟨_,rfl⟩

lemma ZClosed.ssPart_mem (hG : ZClosed (G : Set (GL n ℂ))) {g} (hg : g ∈ G) :
    ssPart g ∈ G :=
  zClosure_minimal (range_subset_iff.mpr (fun i => G.pow_mem hg i)) hG (ssPart_mem_zClosure g)

lemma ZClosed.uPart_mem (hG : ZClosed (G : Set (GL n ℂ))) {g} (hg : g ∈ G) :
    uPart g ∈ G :=
  G.mul_mem (G.inv_mem (hG.ssPart_mem hg)) hg

/-! ## Unipotent groups -/

attribute [local instance] TangentTheory.assemblyStep

lemma ZClosed.unip_mem_component (hG : ZClosed (G : Set (GL n ℂ)))
    {g} (hg : g ∈ G) (hu : IsUnip g) :
    g ∈ Groups.zIdentityComponent G := by
  rw [← hG.zIdentityComponent.lieAPI.nilLog_mem_iff hu, lieOf_component]
  exact hG.nilLog_mem hg hu

lemma Unipotent.connected (h : Unipotent G) (hG : ZClosed (G : Set (GL n ℂ))) :
    ZConnected (G : Set (GL n ℂ)) :=
  zConnected_iff_zIdentityComponent.mpr
    (le_antisymm (zIdentityComponent_le G) (fun _ hg => hG.unip_mem_component hg (h hg)))

private lemma lieOf_dim (hG : ZClosed (G : Set (GL n ℂ))) :
    ZIrreducible (lieOf G : Set (Matrix n n ℂ)) ∧
    zdim (lieOf G : Set (Matrix n n ℂ)) = zdim (G : Set (GL n ℂ)) := by
  let e := (finBasis ℂ (lieOf G)).equivFun.symm
  let f := (lieOf G).toSubmodule.subtype.comp e.toLinearMap
  have hf : Regular f :=
    vRegular_matrix.mp (regular_id'.vPi.map f)
  have he : (lieOf G : Set (Matrix n n ℂ)) = f '' univ := by
    rw [image_univ]
    rw [show (f : _ → _) = Subtype.val ∘ e from rfl,
      range_comp, e.surjective.range_eq, image_univ, Subtype.range_val]
  rw [he, hf.zdim_image_of_injective (Subtype.val_injective.comp e.injective),
    zdim_univ_pi_complex, Nat.card_fin]
  exact ⟨zIrreducible_univ_pi_complex.image hf, hG.lieAPI.finrank_lieOf⟩

lemma Unipotent.lie_nilpotent (h : Unipotent G) (hG : ZClosed (G : Set (GL n ℂ)))
    {x} (hx : x ∈ lieOf G) : IsNilpotent x := by
  have he := (regular_id'.toNilLog).zdim_image_of_injOn hG.zConstructible
    (LeftInvOn.injOn (f₁' := nilExp) (fun _ hg => nilExp_nilLog (h hg)))
  have hcl := (lieOf_dim hG).1.subset_zClosure_of_zdim_le
    (image_subset_iff.mpr (fun _ hg => hG.nilLog_mem hg (h hg)))
    ((show (G : Set (GL n ℂ)).Nonempty from ⟨1,G.one_mem⟩).image _)
    (((lieOf_dim hG).2.trans he.symm).le)
  have hi : nilLog '' (G : Set (GL n ℂ)) ⊆ {x | IsNilpotent x} :=
    image_subset_iff.mpr (fun _ hg => isNilpotent_nilLog (h hg))
  exact zClosure_minimal hi zClosed_nilpotent (hcl hx)

lemma unipotent_of_lie_nilpotent (hG : ZClosed (G : Set (GL n ℂ)))
    (hc : ZConnected (G : Set (GL n ℂ))) (h : ∀ x ∈ lieOf G, IsNilpotent x) :
    Unipotent G := by
  have hd : zdim (lieOf G : Set (Matrix n n ℂ)) ≤
      zdim ((G : Set (GL n ℂ)) ∩ {g | IsUnip g}) := by
    refine le_trans (zdim_mono ?_) (regular_id'.toNilLog.zdim_image_le)
    intro x hx
    exact ⟨nilExp x, ⟨hG.lieAPI.nilExp_mem (h x hx) hx,
      isUnip_nilExp x⟩, nilLog_nilExp (h x hx)⟩
  rw [(lieOf_dim hG).2] at hd
  have he := hc.zIrreducible_subgroup.eq_of_zdim_le (hG.inter zClosed_isUnip)
    ⟨1,G.one_mem,isUnip_one⟩ inter_subset_left hd
  exact fun _ hg => (he.ge hg).2

lemma Unipotent.zSubgroupClosure (h : Unipotent G) :
    Unipotent (Groups.zSubgroupClosure (G : Set (GL n ℂ))) := by
  intro g hg
  rw [mem_zSubgroupClosure] at hg
  exact zClosure_minimal (show (G : Set (GL n ℂ)) ⊆ {g | IsUnip g} from @h)
    zClosed_isUnip hg

lemma IsUnip.mul {g h : GL n ℂ} (hg : IsUnip g) (hh : IsUnip h) (hc : Commute g h) :
    IsUnip (g * h) := by
  have h₁ : Commute g.val h.val := hc.map (Units.coeHom _)
  have h₂ : Commute (g.val - 1) h.val := h₁.sub_left (Commute.one_left _)
  have h₃ : Commute ((g.val - 1) * h.val) (h.val - 1) :=
    (h₂.mul_left (.refl _)).sub_right (.one_right _)
  simpa [IsUnip, sub_mul, ← add_sub_assoc] using h₃.isNilpotent_add (h₂.isNilpotent_mul_right hg) hh

lemma IsUnip.inv {g : GL n ℂ} (hg : IsUnip g) : IsUnip g⁻¹ := by
  have hc : Commute g.val (g⁻¹).val := by
    change _ = _
    rw [Units.mul_inv, Units.inv_mul]
  have hh := (hc.sub_left (Commute.one_left _)).isNilpotent_mul_right hg
  rw [sub_mul, Units.mul_inv, one_mul] at hh
  simpa only [IsUnip, neg_sub] using hh.neg

section Commute

variable (hc : ∀ g ∈ G, ∀ h ∈ H, Commute g h)
include hc

lemma commute_lieOf {x y} (hx : x ∈ lieOf G) (hy : y ∈ lieOf H) : Commute x y := by
  have h : ⁅G,H⁆ = ⊥ :=
    Subgroup.commutator_eq_bot_iff_le_centralizer.mpr (fun g hg h hh => (hc g hg h hh).symm)
  have hh := lie_mem_lieOf_commutator hx hy
  rw [h, lieOf_bot] at hh
  exact sub_eq_zero.mp hh

private def mult : G × H →* GL n ℂ :=
  G.subtype.noncommCoprod H.subtype (fun g h => hc g g.prop h h.prop)

private lemma regular_mult : Regular (mult hc) :=
  regular_fst.subtype_val.mul regular_snd.subtype_val

private lemma range_mult : (mult hc).range = G ⊔ H := by
  exact (MonoidHom.noncommCoprod_range G.subtype H.subtype
    (fun g h => hc g g.prop h h.prop)).trans
    (congrArg₂ (· ⊔ ·) G.range_subtype H.range_subtype)

lemma lieOf_sup_of_commute (hG : ZClosed (G : Set (GL n ℂ)))
    (hH : ZClosed (H : Set (GL n ℂ))) :
    (lieOf (G ⊔ H)).toSubmodule = (lieOf G).toSubmodule ⊔ (lieOf H).toSubmodule := by
  have := hG.affine_subgroup
  have := hH.affine_subgroup
  refine le_antisymm ?_ (sup_le (lieOf_mono le_sup_left) (lieOf_mono le_sup_right))
  rw [← range_mult hc]
  intro x hx
  obtain ⟨D,rfl⟩ := (mem_lieOf_range _ (regular_mult hc)).mp hx
  change D.deriv (fun z => z.1.val.val * z.2.val.val) ∈ _
  rw [D.deriv_mul regular_fst.subtype_val.units_val.vMatrix regular_snd.subtype_val.units_val.vMatrix]
  simp only [Prod.fst_one, Prod.snd_one, OneMemClass.coe_one, Units.val_one, mul_one, one_mul]
  exact Submodule.add_mem_sup
    (deriv_mem_lieOf regular_fst.subtype_val (fun z => z.1.prop) rfl D)
    (deriv_mem_lieOf regular_snd.subtype_val (fun z => z.2.prop) rfl D)

lemma IsTorus.sup (hg : IsTorus G) (hh : IsTorus H) : IsTorus (G ⊔ H) := by
  have := hg.closed.affine_subgroup
  have := hh.closed.affine_subgroup
  rw [← range_mult hc]
  refine IsTorus.range' ?_ (hg.diagonalizable.prod hh.diagonalizable) _ (regular_mult hc)
  exact univ_prod_univ ▸ hg.connected.univ_subgroup.prod hh.connected.univ_subgroup

end Commute

lemma component_torus (hG : ZClosed (G : Set (GL n ℂ))) (hd : Diagonalizable G) :
    IsTorus (zIdentityComponent G) :=
  ⟨hG.zIdentityComponent, zConnected_zIdentityComponent G,
    hd.subgroup_GL (zIdentityComponent_le _)⟩

lemma split_commutative (hG : ZClosed (G : Set (GL n ℂ)))
    (hc : ∀ g ∈ G, ∀ h ∈ G, Commute g h) :
    ∃ S U : Subgroup (GL n ℂ), ZClosed (S : Set (GL n ℂ)) ∧ Diagonalizable S ∧
      ZClosed (U : Set (GL n ℂ)) ∧ Unipotent U ∧ S ⊔ U = G := by
  let s := {g : GL n ℂ | g ∈ G ∧ IsSS g.val}
  let U : Subgroup (GL n ℂ) :=
    { carrier := (G : Set (GL n ℂ)) ∩ {g | IsUnip g}
      one_mem' := ⟨G.one_mem, isUnip_one⟩
      mul_mem' := fun ha hb =>
        ⟨G.mul_mem ha.1 hb.1, IsUnip.mul ha.2 hb.2 (hc _ ha.1 _ hb.1)⟩
      inv_mem' := fun ha => ⟨G.inv_mem ha.1, IsUnip.inv ha.2⟩ }
  refine ⟨_, U, zClosed_zSubgroupClosure s,
    diagonalizable_zSubgroupClosure (fun _ hg => hg.2)
      (fun _ hg _ hh => hc _ hg.1 _ hh.1),
    hG.inter zClosed_isUnip, (fun _ hg => hg.2), ?_⟩
  refine le_antisymm (sup_le (zSubgroupClosure_minimal (fun _ hg => hg.1) hG)
    (fun _ hg => hg.1)) (fun g hg => ?_)
  rw [← ssPart_mul_uPart g]
  exact mul_mem
    (Subgroup.mem_sup_left (subset_zSubgroupClosure s ⟨hG.ssPart_mem hg,isSS_ssPart g⟩))
    (Subgroup.mem_sup_right ⟨hG.uPart_mem hg,isUnip_uPart _⟩)

/-- Every Lie element is tangent to a commutative subgroup. -/
lemma exists_commutative_of_lie (hG : ZClosed (G : Set (GL n ℂ))) {x} (hx : x ∈ lieOf G) :
    ∃ H ≤ G, ZClosed (H : Set (GL n ℂ)) ∧ (∀ g ∈ H, ∀ h ∈ H, Commute g h) ∧ x ∈ lieOf H := by
  let s := {g : GL n ℂ | Commute x g.val}
  have hs : (Subgroup.centralizer s : Set (GL n ℂ)) ⊆ s := by
    intro g hg
    obtain ⟨a,ha⟩ := x.finite_spectrum.exists_notMem
    obtain ⟨u,hu⟩ := spectrum.notMem_iff.mp ha
    have hc z : Commute (algebraMap ℂ (Matrix n n ℂ) a) z := Algebra.commutes ..
    have hm : u ∈ s := by
      change Commute x u.val
      rw [hu]
      exact (hc _).symm.sub_right (.refl _)
    have hu' : Commute u.val g.val := congrArg Units.val (hg u hm)
    have h := (hc _).sub_left hu'
    rw [hu, sub_sub_cancel] at h
    exact h
  refine ⟨G ⊓ Subgroup.centralizer s, inf_le_left, hG.inter (zClosed_centralizer _),
    (fun g hg _ hh => hh.2 g (hs hg.2)), ?_⟩
  rw [hG.lieAPI.lieOf_inf (zClosed_centralizer _)]
  refine ⟨hx,(mem_lieOf_centralizer _ _).mpr ?_⟩
  intro g hg
  rw [← (show Commute x g.val from hg).eq, mul_assoc, Units.mul_inv, mul_one]

/-- Jordan decomposition in the Lie algebra: semisimple part in a torus. -/
lemma exists_lie_parts (hG : ZClosed (G : Set (GL n ℂ))) {x} (hx : x ∈ lieOf G) :
    ∃ T ≤ G, IsTorus T ∧
      ∃ y ∈ lieOf T, ∃ z ∈ lieOf G, IsNilpotent z ∧ (∀ t ∈ lieOf T, Commute t z) ∧
        y + z = x := by
  obtain ⟨H,hH,hHz,hc,hh⟩ := exists_commutative_of_lie hG hx
  obtain ⟨S,U,hs,hd,hu,huni,rfl⟩ := split_commutative hHz hc
  have hc' : ∀ g ∈ S, ∀ h ∈ U, Commute g h :=
    fun _ hg _ hh => hc _ (Subgroup.mem_sup_left hg) _ (Subgroup.mem_sup_right hh)
  change x ∈ (lieOf (S ⊔ U)).toSubmodule at hh
  rw [lieOf_sup_of_commute hc' hs hu] at hh
  obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp hh
  refine ⟨_, (zIdentityComponent_le S).trans (le_sup_left.trans hH), component_torus hs hd, ?_⟩
  rw [lieOf_component]
  exact ⟨y,hy,z,lieOf_mono (le_sup_right.trans hH) hz,huni.lie_nilpotent hu hz,
    fun _ ht => commute_lieOf hc' ht hz,he⟩

def toralSpan (G : Subgroup (GL n ℂ)) : Submodule ℂ (Matrix n n ℂ) :=
  Submodule.span ℂ {x | ∃ f : ℂˣ →* GL n ℂ, Regular f ∧ (∀ t, f t ∈ G) ∧ cocharDeriv f = x}

lemma toralSpan_le {P : Submodule ℂ (Matrix n n ℂ)} :
    toralSpan G ≤ P ↔ ∀ f : ℂˣ →* GL n ℂ, Regular f → (∀ t, f t ∈ G) → cocharDeriv f ∈ P := by
  rw [toralSpan, Submodule.span_le]
  refine ⟨fun h f hf hm => h ⟨f,hf,hm,rfl⟩, fun h => ?_⟩
  rintro _ ⟨f,hf,hm,rfl⟩
  exact h f hf hm

lemma cocharDeriv_mem_toralSpan (f : ℂˣ →* GL n ℂ) (hf : Regular f) (h : ∀ t, f t ∈ G) :
    cocharDeriv f ∈ toralSpan G :=
  toralSpan_le.mp le_rfl f hf h

lemma cocharLie_mem_toralSpan (f : ℂˣ →* G) (hf : Regular f) :
    (cocharLie f hf).val ∈ toralSpan G := by
  rw [coe_cocharLie]
  exact cocharDeriv_mem_toralSpan (G.subtype.comp f) hf.subtype_val (fun t => (f t).prop)

lemma toralSpan_le_lieOf (G : Subgroup (GL n ℂ)) :
    toralSpan G ≤ (lieOf G).toSubmodule :=
  toralSpan_le.mpr cocharDeriv_mem

lemma toralSpan_mono (h : G ≤ H) : toralSpan G ≤ toralSpan H :=
  toralSpan_le.mpr (fun f hf hm => cocharDeriv_mem_toralSpan f hf (fun t => h (hm t)))

lemma IsTorus.toralSpan_eq (h : IsTorus G) :
    toralSpan G = (lieOf G).toSubmodule := by
  refine le_antisymm (toralSpan_le_lieOf G) (h.le_of_cochar _ fun x hx => ?_)
  obtain ⟨f,hf,hm,rfl⟩ := h.mem_cocharacters.mp hx
  exact cocharDeriv_mem_toralSpan f hf hm

lemma IsTorus.le_toralSpan (h : IsTorus H) (hle : H ≤ G) :
    (lieOf H).toSubmodule ≤ toralSpan G :=
  h.toralSpan_eq ▸ toralSpan_mono hle

lemma nilpotent_of_trace_toralSpan (hG : ZClosed (G : Set (GL n ℂ)))
    {x} (hx : x ∈ lieOf G)
    (ht : ∀ t ∈ toralSpan G, (x * t).trace = 0) :
    IsNilpotent x := by
  obtain ⟨T,hle,hT,y,hy,z,hz,hn,hc,rfl⟩ := exists_lie_parts hG hx
  suffices y = 0 by rwa [this, zero_add]
  refine hT.trace_ext hy (fun t ht' => ?_)
  have h := ht t (hT.le_toralSpan hle ht')
  rwa [add_mul, trace_add,
    (isNilpotent_trace_of_isNilpotent ((hc _ ht').symm.isNilpotent_mul_right hn)).eq_zero,
    add_zero] at h

lemma lie_span (hG : ZClosed (G : Set (GL n ℂ)))
    (P : Submodule ℂ (Matrix n n ℂ))
    (ha : ∀ f : ℂˣ →* GL n ℂ, Regular f → (∀ t, f t ∈ G) → cocharDeriv f ∈ P)
    (hb : ∀ f : Multiplicative ℂ →* GL n ℂ, Regular f → (∀ t, f t ∈ G) → additiveDeriv f ∈ P) :
    (lieOf G).toSubmodule ≤ P := by
  intro x hx
  obtain ⟨T,hle,hT,y,hy,z,hz,hn,-,rfl⟩ := exists_lie_parts hG hx
  refine P.add_mem (toralSpan_le.mpr ha (hT.le_toralSpan hle hy)) ?_
  rw [← additiveDeriv_nilExpHom hn]
  exact hb _ (regular_nilExpHom hn)
    (fun _ => hG.nilExp_smul_mem_of_mem hn (hG.lieAPI.nilExp_mem hn hz) _)

/-! ## Conjugation neighborhoods -/

section

variable {X Y : Type} [Preaffine X] [Preaffine Y]

lemma PrincipalChart.formallySmooth {j : Y → X} {d : X → ℂ}
    [Algebra.FormallySmooth ℂ (coords X)] (hj : PrincipalChart j d) :
    Algebra.FormallySmooth ℂ (coords Y) := by
  let := hj.regular.pullAlgebra
  have hl : IsLocalization.Away hj.regular_d.coord (coords Y) := hj.isLocalization
  have hs : Algebra.FormallySmooth (coords X) (coords Y) :=
    Algebra.FormallySmooth.of_isLocalization (Submonoid.powers hj.regular_d.coord)
  exact Algebra.FormallySmooth.comp ℂ (coords X) (coords Y)

/-- Open mapping at a submersion, on a smooth affine source. -/
lemma Regular.zOpen_nhd_of_dmap [Affine X] [Affine Y]
    [Algebra.FormallySmooth ℂ (coords X)] {f : X → Y} (hf : Regular f)
    (x : X) (h : Function.Surjective (hf.dmap x)) {s : Set X}
    (hs : ZOpen s) (hx : x ∈ s) :
    ∃ u : Set Y, ZOpen u ∧ f x ∈ u ∧ u ⊆ f '' s := by
  obtain ⟨a,ha,ha'⟩ := hs.exists_coord hx
  have hj := (regular_coord a).principalChart
  have := hj.affine
  have := hj.formallySmooth
  obtain ⟨z,rfl⟩ := hj.range.ge ha
  obtain ⟨u,ho,huz,hu⟩ := (hf.comp hj.regular).exists_zOpen_mem_of_surjective_dmap
    (zSmoothAt_of_affineSmooth z) (h.comp (hj.dmapTo_bijective rfl).2)
  refine ⟨u,ho,huz,hu.trans ?_⟩
  rintro _ ⟨w,rfl⟩
  exact ⟨_,ha' (hj.ne_zero w), rfl⟩

end

lemma split_at_ss {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hG : ZClosed (G : Set (GL n ℂ))) {ρ : Representation ℂ G V} (hr : CoeffRegular ρ)
    (z : G) (hz : IsSS z.val.val) (x : V) :
    ∃ u v, ρ z v = v ∧ u + v - ρ z u = x := by
  let S := zSubgroupClosure ({z.val} : Set (GL n ℂ))
  have hs : S ≤ G := zSubgroupClosure_minimal (singleton_subset_iff.mpr z.prop) hG
  have hw := hz.diagonalizable_closure.split (hr.comp (regular_subgroup_inclusion hs))
  let z' : S := ⟨_, subset_zSubgroupClosure _ (mem_singleton z.val)⟩
  induction x using hw.induction with
  | weight χ x hx =>
    have he : ρ z x = (χ z' : ℂ) • x := hx z'
    by_cases h : 1 = (χ z' : ℂ)
    · exact ⟨0,x, by rw [he, ← h, one_smul], by simp⟩
    · refine ⟨(1 - (χ z' : ℂ))⁻¹ • x, 0, map_zero _, ?_⟩
      have aux : x - (χ z' : ℂ) • x = (1 - (χ z' : ℂ)) • x := by rw [sub_smul, one_smul]
      rw [add_zero, map_smul, ← smul_sub, he, aux, inv_smul_smul₀ (sub_ne_zero.mpr h)]
  | add x y hx hy =>
    obtain ⟨u,v,hv,rfl⟩ := hx
    obtain ⟨w,t,ht,rfl⟩ := hy
    exact ⟨u+w,v+t, by rw [map_add,hv,ht], by rw [map_add]; abel⟩

/-- Conjugation from a subgroup is open at a semisimple point if the Lie algebra
contains infinitesimal centralizer. -/
lemma exists_zOpen_conj (hG : ZClosed (G : Set (GL n ℂ))) (hH : ZClosed (H : Set (GL n ℂ)))
    (hle : H ≤ G) (z : H) (hz : IsSS z.val.val)
    (hc : ∀ x ∈ lieOf G, z.val.val * x * (z.val⁻¹).val = x → x ∈ lieOf H)
    {s : Set H} (hs : ZOpen s) (hm : z ∈ s) :
    ∃ u : Set G, ZOpen u ∧ Subgroup.inclusion hle z ∈ u ∧
      ∀ y ∈ u, ∃ g ∈ G, ∃ t ∈ s, g * t.val * g⁻¹ = y.val := by
  have := hG.affine_subgroup
  have := hH.affine_subgroup
  have := smooth_group (G × H)
  let j := Subgroup.inclusion hle
  have hj : Regular j := regular_subgroup_inclusion hle
  let f (p : G × H) := p.1 * j p.2 * p.1⁻¹
  have hf : Regular f := (regular_fst.mul (hj.comp' regular_snd)).mul regular_fst.inv
  suffices hd : Function.Surjective (hf.dmap (1,z)) by
    obtain ⟨u,ho,hz,hu⟩ := hf.zOpen_nhd_of_dmap _ hd (hs.preimage regular_snd) hm
    refine ⟨u,ho,by simpa [f,j] using hz, fun y hy => ?_⟩
    obtain ⟨⟨g,t⟩,ht,rfl⟩ := hu hy
    exact ⟨_,g.prop,t,ht,rfl⟩
  intro E
  obtain ⟨x,y,hy,hxy⟩ := split_at_ss hG coeffRegular_adjointRep (j z) hz (rightLie _ E)
  rw [adjointRep_apply] at hy hxy
  have hyp := congrArg Subtype.val hy
  rw [coe_lieConj] at hyp
  let y' : lieOf H := ⟨_, hc _ y.prop hyp⟩
  have he : lieMap j hj y' = y := by
    apply Subtype.ext
    rw [coe_lieMap_inclusion]
  obtain ⟨D,hD⟩ := (ZTangent.prodEquiv ((1 : G),z)).surjective
    ((rightLie _).symm x, (rightLie _).symm y')
  have hxD : tangentLie G (regular_fst.dlog (_,z) D) = x := by
    rw [regular_fst.dlog_eq rfl, ← rightLie_eq]
    exact (rightLie _).eq_symm_apply.mp (congrArg Prod.fst hD)
  have hyD : tangentLie G ((hj.comp' regular_snd).dlog (_,z) D) = y := by
    rw [hj.dlog_monoidHom_comp regular_snd, ← lieMap_tangentLie, ← he]
    congr 1
    rw [regular_snd.dlog_eq rfl, ← rightLie_eq]
    exact (rightLie _).eq_symm_apply.mp (congrArg Prod.snd hD)
  refine ⟨D,(rightLie _).injective ?_⟩
  rw [← hxy, rightLie_eq, ← hf.dlog_eq rfl]
  rw [(regular_fst.mul (hj.comp' regular_snd)).dlog_mul regular_fst.inv,
    regular_fst.dlog_mul (hj.comp' regular_snd), regular_fst.dlog_inv]
  simp only [one_mul, inv_one, tangentAd_one, map_add, map_neg, ← lieConj_tangentLie,
    LinearMap.id_apply, hxD, hyD, sub_eq_add_neg]

open Polynomial

private lemma regular_aeval_matrix (p : ℂ[X]) :
    Regular (fun x : Matrix n n ℂ => aeval x p) := by
  induction p using Polynomial.induction_on with
  | C a => simp_rw [aeval_C]; exact regular_const
  | add _ _ h k => simp_rw [map_add]; exact h.add k
  | monomial _ _ h =>
    simp_rw [pow_succ, ← mul_assoc]
    exact (h.mul regular_id').congr (fun t => by simp only [map_mul, aeval_X])

private lemma exists_divdiff (z : Matrix n n ℂ) (p : ℂ[X]) :
    ∃ q : Matrix n n ℂ → Matrix n n ℂ,
      Regular q ∧ q z = aeval z (derivative p) ∧
      ∀ t, Commute z t → q t * (t - z) = aeval t p - aeval z p := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨fun _ => 0, regular_const, by simp, by simp⟩
  | add p r h k =>
    obtain ⟨q,hq,hz,h⟩ := h
    obtain ⟨u,hu,hu',k⟩ := k
    exact ⟨_,hq.add hu, by rw [hz, hu', map_add, map_add], fun t ht => by
      rw [add_mul, h _ ht, k _ ht, map_add, map_add]; abel⟩
  | monomial i a h =>
    rw [pow_succ, ← mul_assoc]
    generalize C a * X ^ i = p at *
    obtain ⟨q,hq,hz,h⟩ := h
    refine ⟨fun t => q t * t + aeval z p, (hq.mul regular_id').add regular_const,
      by dsimp only; rw [hz, derivative_mul, derivative_X, mul_one, map_add, map_mul, aeval_X],
      fun t ht => ?_⟩
    dsimp only
    have hc : Commute (t-z) t := (Commute.refl _).sub_left ht
    rw [add_mul, mul_assoc, ← hc.eq, ← mul_assoc, h _ ht, sub_mul, mul_sub,
      map_mul, map_mul, aeval_X, aeval_X]
    abel

private lemma isolate_squarefree {z : Matrix n n ℂ} {p : ℂ[X]} (hp : Squarefree p)
    (hz : aeval z p = 0) :
    ∃ s, ZOpen s ∧ z ∈ s ∧ ∀ t ∈ s, Commute z t → aeval t p = 0 → t = z := by
  obtain ⟨q,hq,hd,h⟩ := exists_divdiff z p
  have hu : IsUnit (q z) := by
    obtain ⟨a,b,hab⟩ := PerfectField.separable_iff_squarefree.mpr hp
    rw [mul_comm b] at hab
    have he := congrArg (aeval z) hab
    rw [map_add, map_mul, hz, mul_zero, zero_add, map_mul, ← hd, map_one] at he
    exact IsUnit.of_mul_eq_one _ he
  refine ⟨{t | (q t).det ≠ 0}, ((hq.matrix_det).zClosed_eq (regular_const (y := 0))).compl,
    ((isUnit_iff_isUnit_det _).mp hu).ne_zero, fun t ht hc he => ?_⟩
  have hu' : IsUnit (q t) := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht)
  exact sub_eq_zero.mp (hu'.mul_right_eq_zero.mp (by rw [h _ hc, he, hz, sub_zero]))

private lemma aeval_conj (g : GL n ℂ) (z : GL n ℂ) (p : ℂ[X]) :
    aeval (g * z * g⁻¹).val p = 0 ↔ aeval z.val p = 0 := by
  change aeval (conjMatrix g z.val) p = 0 ↔ _
  rw [aeval_algHom_apply, map_eq_zero_iff _ (conjMatrix _).injective]

lemma orbit_closed_of_ss (hG : ZClosed (G : Set (GL n ℂ)))
    {x} (hx : x ∈ G) (hs : IsSS x.val) :
    ZClosed ((fun g => g * x * g⁻¹) '' (G : Set (GL n ℂ))) := by
  let s := (fun g => g * x * g⁻¹) '' (G : Set (GL n ℂ))
  have hsub : s ⊆ G :=
    image_subset_iff.mpr fun g hg => G.mul_mem (G.mul_mem hg hx) (G.inv_mem hg)
  obtain ⟨p,hp,hpx⟩ := isSS_iff_exists_annihilator.mp hs
  have hpol : zClosure s ⊆ {y | aeval y.val p = 0} :=
    zClosure_minimal (image_subset_iff.mpr fun _ _ => (aeval_conj ..).mpr hpx)
      (((regular_aeval_matrix p).comp regular_units_val).zClosed_eq regular_const)
  suffices zClosure s ⊆ s by
    change ZClosed s
    rw [← Subset.antisymm this subset_zClosure]
    exact zClosed_zClosure
  intro z hz
  have hzG : z ∈ G := zClosure_minimal hsub hG hz
  let C := G ⊓ Subgroup.centralizer ({z} : Set (GL n ℂ))
  have hC := hG.inter (zClosed_centralizer ({z} : Set (GL n ℂ)))
  let z' : C := ⟨z,hzG,by rintro _ (rfl : _ = z); rfl⟩
  obtain ⟨r,hr,hrz,hr'⟩ := isolate_squarefree hp (hpol hz)
  obtain ⟨u,hu,hzu,hconj⟩ := exists_zOpen_conj hG hC inf_le_left z'
    (isSS_iff_exists_annihilator.mpr ⟨_,hp,hpol hz⟩)
    (fun y hy he => by
      rw [hG.lieAPI.lieOf_inf (zClosed_centralizer _)]
      refine ⟨hy,(mem_lieOf_centralizer ..).mpr ?_⟩
      rintro _ (rfl : _ = z); exact he)
    (hr.preimage regular_subtype_val.units_val) hrz
  have hcl : (⟨z,hzG⟩ : G) ∈ zClosure (Subtype.val ⁻¹' s) :=
    (zClosure_subtype_preimage hsub).ge hz
  obtain ⟨y,hyu,g,hg,hgy⟩ := (@mem_closure_iff _ (zariski G) _ _).mp hcl u hu hzu
  obtain ⟨k,hk,t,ht,hkt⟩ := hconj y hyu
  have he := hgy.trans hkt.symm
  have htz : t.val = z := by
    apply Units.ext
    apply hr' _ ht
    · exact congrArg Units.val (t.prop.2 z (mem_singleton _))
    · rwa [← aeval_conj k, ← he, aeval_conj]
  refine ⟨k⁻¹ * g, G.mul_mem (G.inv_mem hk) hg, ?_⟩
  rw [htz] at he
  change (MulAut.conj (k⁻¹ * g)) x = z
  rw [map_mul, map_inv]
  exact (MulAut.conj k).symm_apply_eq.mpr he

end OAI.NumberTheory.Transcendence.Groups
