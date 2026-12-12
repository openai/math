module

public import OAI.NumberTheory.Transcendence.Groups.Structure.Radical
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Complete reducibility

If the unipotent radical is trivial, every finite dimensional representation
is completely reducible. Passing to the image group reduces the argument to a
Casimir operator construction with nondegenerate trace form.

Further results on reductive groups and Lie algebras.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Set Module

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TangentTheory.assemblyStep

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {G H : Subgroup (GL n ℂ)}

namespace Casimir

/-- Choose a matrix trace frame in the Lie algebra. -/
lemma frame (hG : ZClosed (G : Set (GL n ℂ))) (hb : unipotentRadical G = ⊥) :
    ∃ x y : Fin (finrank ℂ (lieOf G)) → Matrix n n ℂ,
      (∀ i, x i ∈ lieOf G) ∧ (∀ i, y i ∈ lieOf G) ∧ (∀ i, (x i * y i).trace = 1) ∧
      ∀ z ∈ lieOf G, ∑ i, (y i * z).trace • x i = z := by
  let t : lieOf G →ₗ[ℂ] Dual ℂ (lieOf G) :=
    (matTraceTest _).comp (lieOf G).toSubmodule.subtype
  have hi : Function.Injective t := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    refine Subtype.ext (Radical.trace_ext hG hb x.prop (fun y hy => ?_))
    exact DFunLike.congr_fun hx ⟨y,hy⟩
  have hs : Function.Surjective t :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).mp hi
  let b := finBasis ℂ (lieOf G)
  choose d hd using fun i => hs (b.coord i)
  have he (i) (z : lieOf G) : ((d i).val * z.val).trace = b.repr z i :=
    DFunLike.congr_fun (hd i) z
  refine ⟨fun i => (b i).val, fun i => (d i).val, fun i => (b i).prop, fun i => (d i).prop,
    fun i => ?_, fun z hz => ?_⟩
  · rw [trace_mul_comm, he]
    simp
  · let z' : lieOf G := ⟨z, hz⟩
    change ∑ i, ((d i).val * z'.val).trace • (b i).val = z'.val
    simp only [he]
    simpa only [map_sum, map_smul] using!
      congrArg (lieOf G).toSubmodule.subtype (b.sum_repr z')

lemma commute {ι : Type*} [Fintype ι] (x y : ι → Matrix n n ℂ)
    (hy : ∀ i, y i ∈ lieOf G)
    (h : ∀ z ∈ lieOf G, ∑ i, (y i * z).trace • x i = z)
    (g : G) : Commute (∑ i, x i * y i) g.val.val := by
  have st := repStable_lieOf_of_normalizer (G := G) Subgroup.le_normalizer
  have aux (g : G) : ambientAd G g (∑ i, x i * y i) = ∑ i, y i * x i := by
    let a := ambientAd G g
    have ha (i j) : (y j * a (y i)).trace = (y i * ambientAd G g⁻¹ (y j)).trace := by
      rw [trace_mul_comm, trace_ambientAd_mul]
    have hc (j) : ∑ i, (y j * a (y i)).trace • a (x i) = y j := by
      simp only [ha, ← map_smul, ← map_sum, h _ (st _ (hy j))]
      exact Representation.self_inv_apply _ _ _
    calc
      _ = ∑ i, a (x i) * a (y i) := by
        rw [map_sum]
        exact Finset.sum_congr rfl (fun i _ => map_mul (conjMatrix g.val) _ _)
      _ = ∑ i, ∑ j, ((y j * a (y i)).trace • a (x i)) * x j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [smul_mul_assoc, ← mul_smul_comm, ← Finset.mul_sum]
        rw [h _ (st _ (hy i))]
      _ = _ := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, hc]
  have he := (aux 1).trans (aux g).symm
  rw [map_one, Module.End.one_apply, ambientAd_apply] at he
  show _ * _ = _
  nth_rw 1 [he]
  rw [mul_assoc, Units.inv_mul, mul_one]

lemma eigenvalue (A : Matrix n n ℂ) (h : A.trace ≠ 0) :
    ∃ μ ≠ 0, End.HasEigenvalue (toLin' A) μ := by
  rw [← trace_toLin'_eq, End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)] at h
  by_contra! he
  refine h (Multiset.sum_eq_zero fun μ hμ => ?_)
  by_contra hn
  exact he μ hn ((End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    (Polynomial.isRoot_of_mem_roots hμ))

end Casimir

lemma lieDeriv_mem_of_fixedMod {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ρ : Representation ℂ G V}
    (hr : CoeffRegular ρ) {P : Submodule ℂ V} {v} (hv : v ∈ fixedMod ρ P)
    (x : lieOf G) : lieDeriv ρ hr.vRegular x v ∈ P := by
  rw [lieDeriv_apply]
  have h := ((tangentLie G).symm x).deriv_mem P ((mem_fixedMod _ _).mp hv)
  rwa [ZTangent.deriv_sub _ (hr v) vRegular_const, ZTangent.deriv_const, sub_zero] at h

lemma lie_mem_of_fixedMod {P : Submodule ℂ (n → ℂ)} {v}
    (hv : v ∈ fixedMod (tautRep G) P) {x} (hx : x ∈ lieOf G) : x *ᵥ v ∈ P := by
  have h := lieDeriv_mem_of_fixedMod (coeffRegular_taut _) hv ⟨_,hx⟩
  rw [lieDeriv_taut] at h
  exact h

lemma Casimir.cut (hG : ZClosed (G : Set (GL n ℂ))) (hb : unipotentRadical G = ⊥)
    (s : AffineSubspace ℂ (n → ℂ)) (hne : (s : Set (n → ℂ)).Nonempty)
    (hs : ∀ g, MapsTo (tautRep G g) s s) :
    (∃ v ∈ s, ∀ g, tautRep G g v = v) ∨
      ∃ P : Submodule ℂ (n → ℂ), RepStable (tautRep G) P ∧ P ≠ ⊤ ∧ ∃ v ∈ P, v ∈ s := by
  by_cases hd : finrank ℂ (lieOf G) = 0
  · have h : lieOf G = ⊥ :=
      LieSubalgebra.toSubmodule_injective (Submodule.finrank_eq_zero.mp hd)
    have := hG.lieAPI.lieOf_bot_iff.mp h
    exact Or.inl ((reductive_of_finite G).exists_fixed_mem (coeffRegular_taut G) s hne hs)
  obtain ⟨x,y,hx,hy,ht,h⟩ := Casimir.frame hG hb
  let C := ∑ i, x i * y i
  have ht' : C.trace ≠ 0 := by simp [C, trace_sum, ht, hd]
  obtain ⟨μ, hμ, he⟩ := Casimir.eigenvalue C ht'
  obtain ⟨v,hv⟩ := he.exists_hasEigenvector
  right
  refine cut_of_end s hne (toLin' C) ?_ ?_ μ hμ v hv.2 hv.apply_eq_smul
  · exact fun g => (Casimir.commute x y hy h g).map toLinAlgEquiv'
  intro v hv
  have hfix : v ∈ fixedMod (tautRep G) s.direction :=
    (mem_fixedMod _ _).mpr fun g => AffineSubspace.vsub_mem_direction (hs g hv) hv
  change (∑ i, x i * y i) *ᵥ v ∈ _
  rw [sum_mulVec]
  apply sum_mem
  intro i _
  rw [← mulVec_mulVec]
  exact lie_mem_of_fixedMod ((repStable_direction s hne hs).le_fixedMod
    (lie_mem_of_fixedMod hfix (hy i))) (hx i)

/-- A matrix group with trivial unipotent radical is reductive. -/
theorem reductive_of_radical_bot (hG : ZClosed (G : Set (GL n ℂ)))
    (hb : unipotentRadical G = ⊥) : Reductive G := by
  have := hG.affine_subgroup
  apply reductive_of_cut
  intro V _ _ _ ρ hr s hne hs
  let b := finBasis ℂ V
  let f := repMatrix ρ b
  let e := b.equivFun
  have hf := hr.regular_repMatrix b
  have he (g : G) (v : V) : tautRep f.range (f.rangeRestrict g) (e v) = e (ρ g v) :=
    toRep_repMatrix ρ b g v
  let t := s.map e.toLinearMap.toAffineMap
  have ht : ∀ g, MapsTo (tautRep f.range g) t t := by
    intro y z hz
    obtain ⟨g,rfl⟩ := f.rangeRestrict_surjective y
    obtain ⟨v,hv,rfl⟩ := hz
    exact ⟨_, hs g hv, (he g v).symm⟩
  rcases Casimir.cut hf.zClosed_monoidHom_range (Radical.bot_range hG hb f hf)
    t (hne.image _) ht with ⟨_,⟨v,hv,rfl⟩,h⟩ | ⟨P,hp,h',_,hv,⟨v,hs',rfl⟩⟩
  · exact Or.inl ⟨v, hv, fun g => e.injective ((he g v).symm.trans (h _))⟩
  · refine Or.inr ⟨P.comap e.toLinearMap, ?_, ?_, v, hv, hs'⟩
    · intro g x hx
      change e (ρ g x) ∈ P
      rw [← he]
      exact hp _ hx
    · intro hc
      refine h' (eq_top_iff.mpr fun x _ => ?_)
      obtain ⟨y,rfl⟩ := e.surjective x
      exact Submodule.mem_comap.mp (hc.ge (Submodule.mem_top (x := y)))

section Criteria

variable (hG : ZClosed (G : Set (GL n ℂ)))
include hG

theorem reductive_iff_radical_bot : Reductive G ↔ unipotentRadical G = ⊥ :=
  ⟨Radical.bot_of_reductive hG, reductive_of_radical_bot hG⟩

theorem reductive_iff_taut : Reductive G ↔ (tautRep G).IsSemisimpleRepresentation :=
  ⟨fun h => h.ssRep (coeffRegular_taut _),
    fun h => reductive_of_radical_bot hG (Radical.bot_of_semisimple hG h)⟩

theorem reductive_of_complement {K : Type} [Field K] [Algebra K ℂ]
    (hK : DefinedOver K (G : Set (GL n ℂ)))
    (h : ∀ W : Submodule ℂ (n → ℂ), DefinedOver K (W : Set (n → ℂ)) →
      (∀ g ∈ G, ∀ v ∈ W, g.val *ᵥ v ∈ W) →
      ∃ W', IsCompl W W' ∧ (∀ g ∈ G, ∀ v ∈ W', g.val *ᵥ v ∈ W')) :
    Reductive G := by
  apply reductive_of_radical_bot hG
  apply Radical.bot_of_complement hG hK
  intro W hW hs
  obtain ⟨W',hc,hs'⟩ := h W hW (fun _ hg _ hv => hs ⟨_,hg⟩ hv)
  exact ⟨W', fun g _ => hs' _ g.prop _, hc⟩

theorem reductive_range_iff (f : G →* GL m ℂ) (hf : Regular f) :
    Reductive f.range ↔ ∀ g : G, g.val ∈ unipotentRadical G → f g = 1 := by
  have := hG.affine_subgroup
  rw [reductive_iff_radical_bot hf.zClosed_monoidHom_range, Radical.bot_range_iff hG f hf]

theorem ssRep_iff_radical {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ρ : Representation ℂ G V} (hr : CoeffRegular ρ) :
    ρ.IsSemisimpleRepresentation ↔
      ∀ g : G, g.val ∈ unipotentRadical G → ρ g = 1 := by
  have := hG.affine_subgroup
  have hm := hr.regular_repMatrix (finBasis ℂ V)
  rw [← ssRep_taut_repMatrix ρ (finBasis ℂ V), ← reductive_iff_taut hm.zClosed_monoidHom_range,
    reductive_range_iff hG _ hm]
  simp only [repMatrix_eq_one]

theorem reductive_iff_component : Reductive G ↔ Reductive (zIdentityComponent G) := by
  rw [reductive_iff_radical_bot hG, reductive_iff_radical_bot hG.zIdentityComponent,
    Radical.component hG]

theorem reductive_normal (hr : Reductive G)
    (hH : ZClosed (H : Set (GL n ℂ))) (h : H ≤ G)
    (hn : G ≤ Subgroup.normalizer (H : Set (GL n ℂ))) :
    Reductive H := by
  rw [reductive_iff_radical_bot hH, Radical.normal_subgroup hG hH h hn,
    Radical.bot_of_reductive hG hr, inf_bot_eq]

theorem reductive_iff_trace_ext :
    Reductive G ↔ ∀ x ∈ lieOf G, (∀ y ∈ lieOf G, (x * y).trace = 0) → x = 0 := by
  rw [reductive_iff_radical_bot hG]
  refine ⟨fun hb _ => Radical.trace_ext hG hb, fun h => eq_bot_iff.mpr ?_⟩
  rw [(Radical.closed hG).lieAPI.le_iff_lieOf_le (Radical.connected hG)
    zClosed_subgroup_bot, lieOf_bot]
  intro x hx
  obtain ⟨hx, htr⟩ := (Radical.mem_lie_radical_iff hG).mp hx
  exact h x hx htr

end Criteria

lemma Reductive.exists_fixed_mod' {X : Type} [Group X] [Preaffine X] (h : Reductive X)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ X V} (hr : CoeffRegular ρ) (P : Submodule ℂ V)
    (v : V) (hv : ∀ g, ρ g v - v ∈ P) : ∃ w, v - w ∈ P ∧ ∀ g, ρ g w = w := by
  let Q := ⨅ g, P.comap (ρ g)
  have hm (x) : x ∈ Q ↔ ∀ g, ρ g x ∈ P := Submodule.mem_iInf _
  have hq : RepStable ρ Q := by
    intro g x hx
    rw [hm] at hx ⊢
    intro a
    rw [← Module.End.mul_apply, ← map_mul]
    exact hx _
  have he (g) : ρ g v - v ∈ Q := by
    rw [hm]
    intro a
    rw [map_sub, ← Module.End.mul_apply, ← map_mul,
      ← sub_sub_sub_cancel_right (ρ (a*g) v) (ρ a v) v]
    exact P.sub_mem (hv _) (hv _)
  obtain ⟨w,hw,hw'⟩ := h.exists_fixed_mod hr hq v he
  exact ⟨w, by simpa using neg_mem ((hm _).mp hw 1), hw'⟩

def fixedCentralizer (G H : Subgroup (GL n ℂ)) :=
  G ⊓ Subgroup.centralizer (H : Set (GL n ℂ))

section Centralizer
variable (hG : ZClosed (G : Set (GL n ℂ)))
include hG

lemma closed_fixedCentralizer (H : Subgroup (GL n ℂ)) :
    ZClosed (fixedCentralizer G H : Set (GL n ℂ)) :=
  hG.inf (zClosed_centralizer _)

lemma mem_lieOf_fixedCentralizer {x} :
    x ∈ lieOf (fixedCentralizer G H) ↔ x ∈ lieOf G ∧ ∀ g, ambientAd H g x = x := by
  rw [fixedCentralizer, hG.lieAPI.lieOf_inf (zClosed_centralizer _),
    LieSubalgebra.mem_inf, mem_lieOf_centralizer]
  simp only [Subtype.forall, ambientAd_apply]
  rfl

lemma exists_lieOf_fixedCentralizer (hh : Reductive H)
    (hn : H ≤ Subgroup.normalizer (G : Set (GL n ℂ)))
    (P : Submodule ℂ (Matrix n n ℂ)) {x} (hx : x ∈ lieOf G)
    (h : ∀ g, ambientAd H g x - x ∈ P) :
    ∃ y ∈ lieOf (fixedCentralizer G H), x - y ∈ P := by
  obtain ⟨y, hy, he⟩ := hh.exists_fixed_mod' (coeffRegular_ambientAd H)
    (P ⊓ (lieOf G).toSubmodule) x
    (fun g => ⟨h g, sub_mem (repStable_lieOf_of_normalizer hn g hx) hx⟩)
  refine ⟨y, (mem_lieOf_fixedCentralizer hG).mpr ⟨?_, he⟩, hy.1⟩
  simpa using (lieOf G).sub_mem hx hy.2

lemma reductive_fixedCentralizer (hg : Reductive G) (hh : Reductive H)
    (hn : H ≤ Subgroup.normalizer (G : Set (GL n ℂ))) :
    Reductive (fixedCentralizer G H) := by
  rw [reductive_iff_trace_ext hG] at hg
  rw [reductive_iff_trace_ext (closed_fixedCentralizer hG H)]
  intro x hx ht
  obtain ⟨hx, hx'⟩ := (mem_lieOf_fixedCentralizer hG).mp hx
  apply hg x hx
  intro y hy
  let P := LinearMap.ker ((traceLinearMap n ℂ ℂ).comp (LinearMap.mulLeft ℂ x))
  have hm (g) : ambientAd H g y - y ∈ P := by
    show (x * _).trace = 0
    rw [mul_sub, trace_sub, trace_mul_comm x, trace_ambientAd_mul,
      hx', trace_mul_comm, sub_self]
  obtain ⟨z,hz,(he : (x * (y - z)).trace = 0)⟩ :=
    exists_lieOf_fixedCentralizer hG hh hn P hy hm
  rwa [mul_sub, trace_sub, ht z hz, sub_zero] at he

omit hG in
lemma mem_sup_of_le_normalizer {X : Type*} [Group X] {G H : Subgroup X}
    (hn : G ≤ Subgroup.normalizer (H : Set X)) {x} :
    x ∈ G ⊔ H ↔ ∃ g ∈ G, ∃ h ∈ H, g * h = x := by
  change x ∈ ((G ⊔ H : Subgroup X) : Set X) ↔ _
  rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ hn]
  rfl

lemma mul_fixedCentralizer (hc : ZConnected (G : Set (GL n ℂ)))
    (hh : Reductive H) (hn : H ≤ Subgroup.normalizer (G : Set (GL n ℂ)))
    {g} (hg : g ∈ G) :
    ∃ s ∈ zIdentityComponent (fixedCentralizer G H), ∃ t ∈ ⁅H,G⁆, s * t = g := by
  let C := zIdentityComponent (fixedCentralizer G H)
  have hm : C ≤ Subgroup.normalizer (SetLike.coe ⁅H,G⁆) :=
    ((zIdentityComponent_le _).trans inf_le_left).trans
      (Subgroup.normalizer_commutator_ge_right H G)
  suffices G ≤ C ⊔ ⁅H,G⁆ from (mem_sup_of_le_normalizer hm).mp (this hg)
  rw [hG.lieAPI.le_iff_lieOf_le hc
    ((closed_fixedCentralizer hG H).zIdentityComponent.sup_of_le_normalizer
      (hG.commutator' hc H) hm)]
  intro x hx
  obtain ⟨y,hy,hxy⟩ := exists_lieOf_fixedCentralizer hG hh hn (lieOf ⁅H,G⁆).toSubmodule hx
    (fun h => conj_sub_mem_lieOf_commutator h.prop hx)
  rw [← lieOf_component] at hy
  rw [← sub_add_cancel x y]
  exact add_mem (lieOf_mono le_sup_right hxy) (lieOf_mono le_sup_left hy)

lemma mul_center_commutator (hr : Reductive G) (hc : ZConnected (G : Set (GL n ℂ)))
    {g} (hg : g ∈ G) :
    ∃ z ∈ zIdentityComponent (subgroupCenter G), ∃ x ∈ ⁅G,G⁆, z * x = g :=
  mul_fixedCentralizer hG hc hr Subgroup.le_normalizer hg

lemma diagonalizable_of_commute (hr : Reductive G)
    (hc : ∀ g ∈ G, ∀ h ∈ G, Commute g h) :
    Diagonalizable G := by
  obtain ⟨S,U,_,hd,_,hu,he⟩ := split_commutative hG hc
  have h : U ≤ G := le_sup_right.trans he.le
  have hn : G ≤ Subgroup.centralizer (U : Set (GL n ℂ)) :=
    fun _ hg => Subgroup.mem_centralizer_iff.mpr (fun u huy => hc u (h huy) _ hg)
  have hb := le_unipotentRadical h (hn.trans (Subgroup.centralizer_le_normalizer _)) hu
  rw [Radical.bot_of_reductive hG hr, le_bot_iff] at hb
  rwa [← he, hb, sup_bot_eq]

lemma diagonalizable_center (hr : Reductive G) :
    Diagonalizable (subgroupCenter G) :=
  diagonalizable_of_commute hG.subgroupCenter
    (reductive_fixedCentralizer hG hr hr Subgroup.le_normalizer)
    (fun _ hg _ hh => (mem_subgroupCenter.mp hh).2 _ hg.1)

lemma isSS_of_mem_center (hr : Reductive G) {g} (hg : g ∈ subgroupCenter G) :
    IsSS g.val :=
  (diagonalizable_center hG hr).isSS hg

end Centralizer

/-! ## Fixed points on affine spaces -/

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}

section
variable [FiniteDimensional ℂ V]

/-- On an invariant affine space, if there is a point fixed by the unipotent
radical then there is one fixed by the whole group. -/
lemma exists_fixed_of_radical (hG : ZClosed (G : Set (GL n ℂ)))
    (hr : CoeffRegular ρ) (s : AffineSubspace ℂ V)
    (hs : ∀ g, MapsTo (ρ g) s s)
    {v} (hv : v ∈ s)
    (hu : ∀ g : G, g.val ∈ unipotentRadical G → ρ g v = v) :
    ∃ w ∈ s, ∀ g, ρ g w = w := by
  let P := fixedMod (ρ.comp (Subgroup.inclusion (unipotentRadical_le G))) ⊥
  have hp : RepStable ρ P :=
    repStable_fixedMod _ (Radical.normal hG) (repStable_bot _)
  have hm : v ∈ P := (mem_fixedMod_bot _).mpr fun g => hu _ g.prop
  have hss := (ssRep_iff_radical hG (hr.sub P hp)).mpr (fun g hg => LinearMap.ext fun x =>
    Subtype.ext ((mem_fixedMod_bot _).mp x.prop ⟨_, hg⟩))
  obtain ⟨w,hw,he⟩ := ssRep_exists_fixed_mem hss (s.comap P.subtype.toAffineMap)
    ⟨⟨v,hm⟩, hv⟩ (fun g _ hx => hs g hx)
  exact ⟨w.val,hw,fun g => congrArg Subtype.val (he g)⟩

lemma exists_fixedMod_of_radical (hG : ZClosed (G : Set (GL n ℂ)))
    (hr : CoeffRegular ρ) (s : AffineSubspace ℂ V)
    (hs : ∀ g, MapsTo (ρ g) s s)
    {P} (hp : RepStable ρ P) {v} (hv : v ∈ s)
    (hu : ∀ g : G, g.val ∈ unipotentRadical G → ρ g v - v ∈ P) :
    ∃ w ∈ s, w ∈ fixedMod ρ P := by
  let t := s.map P.mkQ.toAffineMap
  have ht : ∀ g, MapsTo ((ρ.quotient P hp.le_comap) g) t t := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨ρ g x, hs g hx, rfl⟩
  obtain ⟨_,⟨w,hw,rfl⟩,he⟩ := exists_fixed_of_radical hG (hr.quotient P hp) t ht
    ⟨v,hv,rfl⟩ (fun g hg => (Submodule.Quotient.eq P).mpr (hu g hg))
  exact ⟨w,hw,(mem_fixedMod_quot hp).mpr he⟩

end

/-! ## Reduction step for the Levi theorem -/

/-- A closed subgroup full modulo the radical and containing conjugates of all
reductive subgroups (more generally images of reductive groups). -/
structure IsLeviFull (G H : Subgroup (GL n ℂ)) : Prop where
  le : H ≤ G
  closed : ZClosed (H : Set (GL n ℂ))
  sup : H ⊔ unipotentRadical G = G
  conj {X : Type} [Group X] [Preaffine X] (hx : Reductive X)
    (f : X →* GL n ℂ) (hf : Regular f) (hm : ∀ x, f x ∈ G) :
    ∃ u ∈ unipotentRadical G, ∀ x, u * f x * u⁻¹ ∈ H

section Stabilizer
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def repStabilizer (ρ : Representation ℂ G V) (v : V) :=
  relComap ρ.toHomUnits (MulAction.stabilizer _ v)

variable {ρ : Representation ℂ G V} {v : V}

lemma mem_repStabilizer (g : G) :
    g.val ∈ repStabilizer ρ v ↔ ρ g v = v := mem_relComap _ g

lemma repStabilizer_le : repStabilizer ρ v ≤ G := relComap_le _ _

lemma closed_repStabilizer (hG : ZClosed (G : Set (GL n ℂ)))
    (hr : CoeffRegular ρ) (v : V) :
    ZClosed (repStabilizer ρ v : Set (GL n ℂ)) :=
  hG.map_subtype ((hr.orbit v).zClosed_eq vRegular_const)

variable [FiniteDimensional ℂ V]

lemma leviFull_repStabilizer (hG : ZClosed (G : Set (GL n ℂ)))
    (hr : CoeffRegular ρ) (P : Submodule ℂ V)
    (hv : v ∈ fixedMod ρ P)
    (hu : ∀ z ∈ P, ∃ u : G, u.val ∈ unipotentRadical G ∧ ρ u v - v = z) :
    IsLeviFull G (repStabilizer ρ v) where
  le := repStabilizer_le
  closed := closed_repStabilizer hG hr v
  sup := by
    refine le_antisymm (sup_le repStabilizer_le (unipotentRadical_le G)) ?_
    intro x hx
    let g : G := ⟨x,hx⟩
    obtain ⟨u,hm,he⟩ := hu _ ((mem_fixedMod _ _).mp hv g)
    have hs : u.val⁻¹ * x ∈ repStabilizer ρ v := by
      apply (mem_repStabilizer (u⁻¹ * g)).mpr
      rw [map_mul, End.mul_apply, ← sub_left_inj.mp he, Representation.inv_self_apply]
    rw [← mul_inv_cancel_left u.val x]
    exact mul_mem (Subgroup.mem_sup_right hm) (Subgroup.mem_sup_left hs)
  conj hx f hf hm := by
    let i := f.codRestrict G hm
    obtain ⟨w,hw,hw'⟩ := hx.exists_fixed_mod' (hr.comp (f := i) (hf.subtype_mk hm)) P v
      (fun x => (mem_fixedMod _ _).mp hv (i x))
    obtain ⟨u,h',he⟩ := hu (w - v) (by simpa using P.neg_mem hw)
    refine ⟨u.val⁻¹, inv_mem h', fun x => ?_⟩
    rw [inv_inv]
    apply (mem_repStabilizer (u⁻¹ * i x * u)).mpr
    rw [map_mul, map_mul, End.mul_apply, End.mul_apply]
    have hv' : ρ u v = w := sub_left_inj.mp he
    rw [hv', show ρ (i x) w = w from hw' x, ← hv', Representation.inv_self_apply]

/-- Version modulo a submodule, with strictness if the orbit is nontrivial. -/
lemma exists_leviFull_mod (hG : ZClosed (G : Set (GL n ℂ)))
    (hr : CoeffRegular ρ) {P Q : Submodule ℂ V}
    (hq : RepStable ρ Q) (hv : v ∈ fixedMod ρ P)
    (hu : ∀ z ∈ P, ∃ u : G, u.val ∈ unipotentRadical G ∧ ρ u v - v - z ∈ Q)
    (hne : ¬ P ≤ Q) :
    ∃ H, IsLeviFull G H ∧ H < G ∧ ∀ g : G, g.val ∈ H ↔ ρ g v - v ∈ Q := by
  let τ := ρ.quotient Q hq.le_comap
  let v' := Q.mkQ v
  let H := repStabilizer τ v'
  have ht (g : G) : τ g v' - v' = Q.mkQ (ρ g v - v) := by rw [map_sub]; rfl
  have hm (g : G) : g.val ∈ H ↔ ρ g v - v ∈ Q := by
    rw [show H = repStabilizer τ v' from rfl, mem_repStabilizer]
    exact Submodule.Quotient.eq _
  refine ⟨H, ?_, lt_of_le_not_ge repStabilizer_le ?_, hm⟩
  · refine leviFull_repStabilizer hG (hr.quotient Q hq) (P.map Q.mkQ) ?_ ?_
    · rw [mem_fixedMod]
      intro g
      exact ⟨_, (mem_fixedMod _ _).mp hv g, (ht g).symm⟩
    · rintro _ ⟨z,hz,rfl⟩
      obtain ⟨u,h',he⟩ := hu _ hz
      exact ⟨u, h', (ht u).trans ((Submodule.Quotient.eq Q).mpr he)⟩
  · intro h
    apply hne
    intro z hz
    obtain ⟨u,_,he⟩ := hu _ hz
    simpa using Q.sub_mem ((hm u).mp (h u.prop)) he

end Stabilizer

lemma lieOf_sup_of_le_normalizer (hG : ZClosed (G : Set (GL n ℂ)))
    (hH : ZClosed (H : Set (GL n ℂ)))
    (hn : G ≤ Subgroup.normalizer (H : Set (GL n ℂ))) :
    (lieOf (G ⊔ H)).toSubmodule = (lieOf G).toSubmodule ⊔ (lieOf H).toSubmodule := by
  have := hG.affine_subgroup
  have := hH.affine_subgroup
  have h₁ : Regular (fun p : G × H => p.1.val) := regular_fst.subtype_val
  have h₂ : Regular (fun p : G × H => p.2.val) := regular_snd.subtype_val
  have he : range (fun p : G × H => p.1.val * p.2.val) = SetLike.coe (G ⊔ H) := by
    ext x
    rw [SetLike.mem_coe, mem_sup_of_le_normalizer hn]
    exact ⟨by rintro ⟨⟨g,h⟩,rfl⟩; exact ⟨_,g.prop,_,h.prop,rfl⟩,
      by rintro ⟨g,hg,h,hh,rfl⟩; exact ⟨⟨⟨_,hg⟩,⟨_,hh⟩⟩,rfl⟩⟩
  obtain ⟨p,hp⟩ := (h₁.mul h₂).exists_range_dlog he
  refine le_antisymm ?_ (sup_le (lieOf_mono le_sup_left) (lieOf_mono le_sup_right))
  rw [lieOf_le_iff_subgroupTangent_le, ← hp]
  rintro _ ⟨D,rfl⟩
  rw [Submodule.mem_comap, LinearEquiv.coe_coe]
  rw [h₁.dlog_mul h₂, map_add, glEquiv_tangentAd]
  exact Submodule.add_mem_sup
    (glEquiv_mem_lieOf.mpr (h₁.dlog_mem (fun q => q.1.prop) D))
    (conj_mem_lieOf_of_normalizer (hn p.1.prop)
      (glEquiv_mem_lieOf.mpr (h₂.dlog_mem (fun q => q.2.prop) D)))

namespace Radical

lemma of_sup (hG : ZClosed (G : Set (GL n ℂ)))
    (hH : ZClosed (H : Set (GL n ℂ))) (he : H ⊔ unipotentRadical G = G) :
    unipotentRadical H = H ⊓ unipotentRadical G := by
  have h : H ≤ G := le_sup_left.trans he.le
  have hl := lieOf_sup_of_le_normalizer hH (closed hG) (h.trans (normal hG))
  rw [he] at hl
  refine le_antisymm (le_inf (unipotentRadical_le H) ?_) (inf_le hG h)
  rw [(closed hH).lieAPI.le_iff_lieOf_le (connected hH) (closed hG)]
  intro x hx
  rw [mem_lie_radical_iff hH] at hx
  have hx' := lieOf_mono h hx.1
  refine (mem_lie_radical_iff hG).mpr ⟨hx', fun y hy => ?_⟩
  obtain ⟨z,hz,t,ht,rfl⟩ := Submodule.mem_sup.mp (hl.le hy)
  rw [mul_add, trace_add, hx.2 z hz, zero_add, trace_mul_comm]
  exact ((mem_lie_radical_iff hG).mp ht).2 x hx'

end Radical

namespace IsLeviFull

lemma refl (hG : ZClosed (G : Set (GL n ℂ))) : IsLeviFull G G where
  le := le_rfl
  closed := hG
  sup := sup_of_le_left (unipotentRadical_le G)
  conj _ _ _ hm := ⟨1, one_mem _, fun x => by simpa using hm x⟩

lemma trans (hG : ZClosed (G : Set (GL n ℂ))) (h : IsLeviFull G H)
    {L} (h' : IsLeviFull H L) : IsLeviFull G L := by
  have hu : unipotentRadical H ≤ unipotentRadical G := by
    rw [Radical.of_sup hG h.closed h.sup]
    exact inf_le_right
  refine ⟨h'.le.trans h.le, h'.closed, ?_, ?_⟩
  · rw [← sup_of_le_right hu, ← sup_assoc, h'.sup, h.sup]
  · intro X _ _ hx f hf hm
    obtain ⟨u,hu',hm'⟩ := h.conj hx f hf hm
    obtain ⟨v,hv,hm''⟩ := h'.conj hx ((MulAut.conj u).toMonoidHom.comp f)
      (regular_const.mulAut_conj hf) hm'
    refine ⟨v * u, mul_mem (hu hv) hu', fun x => ?_⟩
    simpa [mul_assoc] using hm'' x

lemma isLevi (hG : ZClosed (G : Set (GL n ℂ))) (h : IsLeviFull G H)
    (hr : Reductive H) : IsLevi G H where
  le := h.le
  closed := h.closed
  reductive := hr
  disjoint := by
    rw [disjoint_iff, ← Radical.of_sup hG h.closed h.sup]
    exact Radical.bot_of_reductive h.closed hr
  mul _ hg := (mem_sup_of_le_normalizer (h.le.trans (Radical.normal hG))).mp (h.sup.ge hg)

lemma conj_into (h : IsLeviFull G H)
    {L : Subgroup (GL n ℂ)} (hr : Reductive L) (hle : L ≤ G) :
    ∃ u ∈ unipotentRadical G, ∀ x ∈ L, u * x * u⁻¹ ∈ H := by
  obtain ⟨u,hu,hm⟩ := h.conj hr L.subtype regular_subtype_val (fun x => hle x.prop)
  exact ⟨u,hu,fun _ hx => hm ⟨_, hx⟩⟩

lemma of_isLevi (hG : ZClosed (G : Set (GL n ℂ))) (h : IsLeviFull G H)
    (hr : Reductive H) {L} (h' : IsLevi G L) : IsLeviFull G L := by
  refine ⟨h'.le,h'.closed,?_,?_⟩
  · exact le_antisymm (sup_le h'.le (unipotentRadical_le G))
      (fun _ hg => (mem_sup_of_le_normalizer (h'.le.trans (Radical.normal hG))).mpr (h'.mul _ hg))
  intro X _ _ hx f hf hm
  obtain ⟨u,hu,hu'⟩ := h.conj_into h'.reductive h'.le
  obtain ⟨v,hv,hv'⟩ := h.conj hx f hf hm
  have hw := mul_mem (inv_mem hu) hv
  refine ⟨u⁻¹ * v, hw, fun x => ?_⟩
  have hw' := unipotentRadical_le G hw
  obtain ⟨l,hl,n,hn,he⟩ := h'.mul _ (mul_mem (mul_mem hw' (hm x)) (inv_mem hw'))
  have hm' : u * n * u⁻¹ ∈ H := by
    have hs := mul_mem (inv_mem (hu' l hl)) (hv' x)
    rw [show u * n * u⁻¹ = (u * l * u⁻¹)⁻¹ * (v * f x * v⁻¹) by
      rw [eq_inv_mul_iff_mul_eq.mpr he]
      group]
    exact hs
  have he' := Subgroup.disjoint_def.mp (h.isLevi hG hr).disjoint hm'
    (mul_mem (mul_mem hu hn) (inv_mem hu))
  have : n = 1 := by simpa [mul_assoc] using congrArg (fun z => u⁻¹ * z * u) he'
  rwa [← he, this, mul_one]

end IsLeviFull

end OAI.NumberTheory.Transcendence.Groups
