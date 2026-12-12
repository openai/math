module

public import OAI.NumberTheory.Transcendence.Groups.Structure.JordanGroup
public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.Algebra.Lie.Engel

/-!
# Unipotent radical

We identify the Lie algebra of the unipotent radical of a closed matrix
group: it equals the radical of the trace pairing on its Lie algebra.
Moreover, modulo that radical the Lie algebra is spanned by cocharacter
derivatives. This also gives functoriality under quotients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Set Module

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TangentTheory.assemblyStep

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {G H : Subgroup (GL n ℂ)}

/-! ## Trace orthogonality from Engel's theorem -/

lemma nilpotent_module (L : LieSubalgebra ℂ (Matrix n n ℂ))
    (h : ∀ x ∈ L, IsNilpotent x) : LieModule.IsNilpotent L (n → ℂ) := by
  rw [LieModule.isNilpotent_iff_forall (R := ℂ)]
  intro x
  exact (h _ x.prop).map toLinAlgEquiv'

/-- A Lie algebra of nilpotents is trace orthogonal to its normalizer.
Indeed all such products strictly lower the Engel filtration. -/
lemma nilpotent_mul_normalizer (L : LieSubalgebra ℂ (Matrix n n ℂ))
    (h : ∀ x ∈ L, IsNilpotent x) {x y} (hx : x ∈ L)
    (hy : ∀ z ∈ L, ⁅y, z⁆ ∈ L) : IsNilpotent (x * y) := by
  let U := (⊥ : LieSubmodule ℂ L (n → ℂ))
  have stable (k : ℕ) (v : n → ℂ) (hv : v ∈ U.ucs k) : y *ᵥ v ∈ U.ucs k := by
    induction k generalizing v with
    | zero => simp [U, show v = 0 from hv]
    | succ k ih =>
      rw [LieSubmodule.ucs_succ, LieSubmodule.mem_normalizer] at hv ⊢
      intro z
      have he : ⁅z, y *ᵥ v⁆ = y *ᵥ ⁅z, v⁆ - ⁅y, z.val⁆ *ᵥ v := by
        change z.val *ᵥ _ = y *ᵥ (z.val *ᵥ v) - (y * z.val - z.val * y) *ᵥ v
        rw [mulVec_mulVec, mulVec_mulVec, sub_mulVec, sub_sub_cancel]
      rw [he]
      exact sub_mem (ih _ (hv z)) (hv ⟨_, hy _ z.prop⟩)
  have kill (k : ℕ) (v : n → ℂ) (hv : v ∈ U.ucs k) :
      (x * y) ^ k *ᵥ v = 0 := by
    induction k generalizing v with
    | zero => simp [show v = 0 from hv]
    | succ k ih =>
      rw [pow_succ, ← mulVec_mulVec, ← mulVec_mulVec v]
      have h' := stable _ _ hv
      rw [LieSubmodule.ucs_succ, LieSubmodule.mem_normalizer] at h'
      exact ih _ (h' ⟨x, hx⟩)
  obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff_exists_ucs_eq_top ℂ).mp (nilpotent_module L h)
  exact ⟨k, ext_of_mulVec_single fun i => by
    rw [zero_mulVec]
    apply kill
    exact hk.ge (LieSubmodule.mem_top _)⟩

section Trace
variable (V W : Submodule ℂ (Matrix n n ℂ))

def matTraceTest : Matrix n n ℂ →ₗ[ℂ] Dual ℂ V :=
  V.subtype.dualMap ∘ₗ (LinearMap.mul ℂ _).compr₂ (traceLinearMap n ℂ ℂ)

lemma matTraceTest_apply (x : Matrix n n ℂ) (y : V) :
    matTraceTest V x y = (x * y.val).trace := rfl

def tracePerp : Submodule ℂ (Matrix n n ℂ) := LinearMap.ker (matTraceTest V)

lemma mem_tracePerp {x} : x ∈ tracePerp V ↔ ∀ y ∈ V, (x * y).trace = 0 := by
  rw [tracePerp, LinearMap.mem_ker, LinearMap.ext_iff]
  exact Subtype.forall

lemma exists_sub_mem_tracePerp (x : Matrix n n ℂ)
    (h : ∀ y ∈ V, y ∈ tracePerp W → (y * x).trace = 0) :
    ∃ z ∈ W, x - z ∈ tracePerp V := by
  have hm : matTraceTest V x ∈ W.map (matTraceTest V) := by
    apply Subspace.dualCoannihilator_dualAnnihilator_eq.le
    rw [Submodule.mem_dualAnnihilator]
    intro y hy
    rw [matTraceTest_apply, trace_mul_comm]
    refine h _ y.prop ((mem_tracePerp W).mpr fun z hz => ?_)
    rw [trace_mul_comm]
    exact (Submodule.mem_dualCoannihilator y).mp hy _ ⟨z, hz, rfl⟩
  obtain ⟨z, hz, he⟩ := hm
  exact ⟨z, hz, by rw [tracePerp, LinearMap.mem_ker, map_sub, he, sub_self]⟩
end Trace

lemma RepStable.bracket_mem {V : Submodule ℂ (Matrix n n ℂ)}
    (h : RepStable (ambientAd G) V) {x y} (hx : x ∈ lieOf G) (hy : y ∈ V) :
    ⁅x, y⁆ ∈ V := by
  rw [← lieDeriv_ambientAd ⟨x,hx⟩]
  exact h.lieDeriv_mem _ _ hy

lemma trace_ambientAd_mul (g : G) (x y : Matrix n n ℂ) :
    (ambientAd G g x * y).trace = (x * ambientAd G g⁻¹ y).trace := by
  rw [ambientAd_apply, ambientAd_apply, Subgroup.coe_inv, inv_inv, ← mul_assoc x,
    trace_mul_comm _ g.val.val]
  simp only [mul_assoc]

lemma RepStable.tracePerp {V : Submodule ℂ (Matrix n n ℂ)}
    (h : RepStable (ambientAd G) V) : RepStable (ambientAd G) (tracePerp V) := by
  intro g x hx
  rw [mem_tracePerp] at hx ⊢
  intro y hy
  rw [trace_ambientAd_mul]
  exact hx _ (h _ hy)

lemma repStable_toralSpan (hn : G ≤ Subgroup.normalizer (H : Set (GL n ℂ))) :
    RepStable (ambientAd G) (toralSpan H) := by
  intro g
  show toralSpan H ≤ (toralSpan H).comap (ambientAd G g)
  rw [toralSpan_le]
  intro f hf hm
  rw [Submodule.mem_comap, ambientAd_apply, ← cocharDeriv_conj hf]
  exact cocharDeriv_mem_toralSpan ((MulAut.conj g.val).toMonoidHom.comp f)
    (regular_const.mulAut_conj hf)
    (fun t => (Subgroup.mem_normalizer_iff.mp (hn g.prop) _).mp (hm t))

/-! ## The radical -/

def radSpace (G : Subgroup (GL n ℂ)) : Submodule ℂ (Matrix n n ℂ) :=
  (lieOf G).toSubmodule ⊓ tracePerp (toralSpan G)

lemma mem_radSpace {x} :
    x ∈ radSpace G ↔ x ∈ lieOf G ∧ ∀ t ∈ toralSpan G, (x * t).trace = 0 := by
  rw [← mem_tracePerp]
  rfl

lemma repStable_radSpace (hn : G ≤ Subgroup.normalizer (H : Set (GL n ℂ))) :
    RepStable (ambientAd G) (radSpace H) :=
  (repStable_lieOf_of_normalizer hn).inf (repStable_toralSpan hn).tracePerp

lemma lie_mem_radSpace {x y} (hx : x ∈ lieOf G) (hy : y ∈ radSpace G) :
    ⁅x,y⁆ ∈ radSpace G :=
  (repStable_radSpace Subgroup.le_normalizer).bracket_mem hx hy

def radLie (G : Subgroup (GL n ℂ)) : LieSubalgebra ℂ (Matrix n n ℂ) where
  toSubmodule := radSpace G
  lie_mem' hx hy := lie_mem_radSpace hx.1 hy

lemma le_radLie_of_nilpotent (L : LieSubalgebra ℂ (Matrix n n ℂ))
    (hle : L ≤ lieOf G)
    (hn : ∀ x ∈ lieOf G, ∀ y ∈ L, ⁅x,y⁆ ∈ L)
    (hu : ∀ x ∈ L, IsNilpotent x) : L ≤ radLie G := by
  intro x hx
  refine mem_radSpace.mpr ⟨hle hx, fun t ht => ?_⟩
  exact (isNilpotent_trace_of_isNilpotent
    (nilpotent_mul_normalizer L hu hx (hn t (toralSpan_le_lieOf G ht)))).eq_zero

namespace Radical

variable (hG : ZClosed (G : Set (GL n ℂ)))
include hG

lemma nilpotent (x) (hx : x ∈ radLie G) : IsNilpotent x :=
  nilpotent_of_trace_toralSpan hG hx.1 (mem_radSpace.mp hx).2

lemma trace_zero {x y} (hx : x ∈ radLie G) (hy : y ∈ lieOf G) :
    (x * y).trace = 0 :=
  (isNilpotent_trace_of_isNilpotent (nilpotent_mul_normalizer (radLie G)
    (nilpotent hG) hx (fun _ hz => lie_mem_radSpace hy hz))).eq_zero

lemma lie_subgroup : lieOf (lieSubgroup (radLie G)) = radLie G :=
  lieOf_lieSubgroup_of_nilpotent _ (nilpotent hG)

lemma normalizer_subgroup (h : H ≤ Subgroup.normalizer (G : Set (GL n ℂ))) :
    H ≤ Subgroup.normalizer (lieSubgroup (radLie G) : Set (GL n ℂ)) := by
  rw [le_normalizer_iff_repStable (zClosed_lieSubgroup _) (zConnected_lieSubgroup _),
    lie_subgroup hG]
  exact repStable_radSpace h

lemma unipotent_subgroup : Unipotent (lieSubgroup (radLie G)) := by
  apply unipotent_of_lie_nilpotent (zClosed_lieSubgroup _) (zConnected_lieSubgroup _)
  rw [lie_subgroup hG]
  exact nilpotent hG

lemma eq_subgroup : unipotentRadical G = lieSubgroup (radLie G) := by
  refine le_antisymm ?_ (le_unipotentRadical (lieSubgroup_le _ hG (fun _ hx => hx.1))
    (normalizer_subgroup hG Subgroup.le_normalizer) (unipotent_subgroup hG))
  apply sSup_le
  rintro H ⟨hle, hn, hu⟩
  apply le_trans (show H ≤ zSubgroupClosure (H : Set (GL n ℂ)) from subset_zSubgroupClosure _)
  rw [le_lieSubgroup_iff _ (zClosed_zSubgroupClosure _)
    (hu.zSubgroupClosure.connected (zClosed_zSubgroupClosure _))]
  exact le_radLie_of_nilpotent _ (lieOf_mono ((zSubgroupClosure_le_iff hG).mpr hle))
    (fun _ hx _ hy => lie_mem_lieOf_of_normalizer
      (hn.trans (normalizer_le_normalizer_zSubgroupClosure _)) hx hy)
    (fun _ hx => hu.zSubgroupClosure.lie_nilpotent (zClosed_zSubgroupClosure _) hx)

lemma lie_radical : lieOf (unipotentRadical G) = radLie G := by
  rw [eq_subgroup hG, lie_subgroup hG]

lemma mem_lie_radical_iff {x} :
    x ∈ lieOf (unipotentRadical G) ↔ x ∈ lieOf G ∧ ∀ y ∈ lieOf G, (x * y).trace = 0 := by
  rw [lie_radical hG]
  exact ⟨fun hx => ⟨hx.1, fun _ => trace_zero hG hx⟩,
    fun h => mem_radSpace.mpr ⟨h.1, fun _ ht => h.2 _ (toralSpan_le_lieOf G ht)⟩⟩

lemma sup_radical :
    toralSpan G ⊔ (lieOf (unipotentRadical G)).toSubmodule = (lieOf G).toSubmodule := by
  rw [lie_radical hG]
  refine le_antisymm (sup_le (toralSpan_le_lieOf G) (fun _ hx => hx.1)) ?_
  intro x hx
  obtain ⟨z, hz, hz'⟩ := exists_sub_mem_tracePerp (toralSpan G) (toralSpan G) x
    (fun _ hy hy' => trace_zero hG ⟨toralSpan_le_lieOf G hy, hy'⟩ hx)
  exact Submodule.mem_sup.mpr ⟨z, hz, x - z, ⟨sub_mem hx (toralSpan_le_lieOf G hz), hz'⟩,
    add_sub_cancel _ _⟩

lemma closed : ZClosed (unipotentRadical G : Set (GL n ℂ)) := by
  rw [eq_subgroup hG]
  exact zClosed_lieSubgroup _

lemma unipotent : Unipotent (unipotentRadical G) := by
  rw [eq_subgroup hG]
  exact unipotent_subgroup hG

lemma connected : ZConnected (unipotentRadical G : Set (GL n ℂ)) :=
  (unipotent hG).connected (closed hG)

lemma normalizer (h : H ≤ Subgroup.normalizer (G : Set (GL n ℂ))) :
    H ≤ Subgroup.normalizer (unipotentRadical G : Set (GL n ℂ)) := by
  rw [eq_subgroup hG]
  exact normalizer_subgroup hG h

lemma normal : G ≤ Subgroup.normalizer (unipotentRadical G : Set (GL n ℂ)) :=
  normalizer hG Subgroup.le_normalizer

lemma inf_le (h : H ≤ G) :
    H ⊓ unipotentRadical G ≤ unipotentRadical H :=
  le_unipotentRadical inf_le_left
    ((le_inf Subgroup.le_normalizer (h.trans (normal hG))).trans
      Subgroup.inf_normalizer_le_normalizer_inf)
    (fun _ hx => unipotent hG hx.2)

lemma normal_subgroup (hH : ZClosed (H : Set (GL n ℂ))) (h : H ≤ G)
    (hn : G ≤ Subgroup.normalizer (H : Set (GL n ℂ))) :
    unipotentRadical H = H ⊓ unipotentRadical G :=
  le_antisymm (le_inf (unipotentRadical_le H) (le_unipotentRadical
    ((unipotentRadical_le H).trans h) (normalizer hH hn) (unipotent hH)))
    (inf_le hG h)

lemma le_component : unipotentRadical G ≤ zIdentityComponent G :=
  fun _ hx => hG.unip_mem_component (unipotentRadical_le G hx) (unipotent hG hx)

lemma component : unipotentRadical (zIdentityComponent G) = unipotentRadical G := by
  rw [normal_subgroup hG hG.zIdentityComponent (zIdentityComponent_le G)
      (le_normalizer_zIdentityComponent G), inf_of_le_right (le_component hG)]

lemma twist_le (σ : GalC) :
    twist σ (unipotentRadical G) ≤ unipotentRadical (twist σ G) := by
  apply le_unipotentRadical (twist_subgroup_mono _ (unipotentRadical_le G))
  · rw [coe_twist_subgroup, ← twist_normalizer]
    exact twist_subgroup_mono _ (normal hG)
  · rintro _ ⟨x, hx, rfl⟩
    exact twist_isUnip _ (unipotent hG hx)

lemma twist_eq (σ : GalC) :
    twist σ (unipotentRadical G) = unipotentRadical (twist σ G) := by
  refine le_antisymm (twist_le hG σ) ?_
  have h : ZClosed ((twist σ G : Subgroup _) : Set (GL n ℂ)) := hG.image_twist σ
  simpa only [twist_twist_symm, twist_symm_twist] using
    twist_subgroup_mono σ (twist_le h σ.symm)

lemma definedOver {K : Type} [Field K] [Algebra K ℂ]
    (h : DefinedOver K (G : Set (GL n ℂ))) :
    DefinedOver K (unipotentRadical G : Set (GL n ℂ)) := by
  intro σ hs x hx
  have he := (twist_mem_twist σ).mpr hx
  rwa [twist_eq hG, h.twist_subgroup hs] at he

end Radical

/-! ## Images and preimages

Convenience API for using a homomorphism defined on a subgroup,
while presenting subgroups in the ambient group.
-/

section Relative
variable {X Y : Type} [Group X] [Group Y] {G H : Subgroup X} {K : Subgroup Y}
  (f : G →* Y)

/-- Relative image (of the intersection with the domain of definition). -/
def relMap (H : Subgroup X) : Subgroup Y := (H.subgroupOf G).map f

/-- Relative preimage. -/
def relComap (K : Subgroup Y) : Subgroup X := (K.comap f).map G.subtype

lemma mem_relMap {y} :
    y ∈ relMap f H ↔ ∃ g : G, g.val ∈ H ∧ f g = y := Iff.rfl

lemma relMap_mono : Monotone (relMap f) :=
  fun _ _ h => Subgroup.map_mono (Subgroup.comap_mono h)

lemma relComap_mono : Monotone (relComap f) :=
  fun _ _ h => Subgroup.map_mono (Subgroup.comap_mono h)

lemma relComap_le (K : Subgroup Y) : relComap f K ≤ G :=
  Subgroup.map_subtype_le _

lemma mem_relComap (g : G) :
    g.val ∈ relComap f K ↔ f g ∈ K := by
  refine ⟨?_, fun h => ⟨g, h, rfl⟩⟩
  rintro ⟨g', h, e⟩
  rw [← show g' = g from Subtype.ext e]
  exact h

lemma relComap_subgroupOf (K : Subgroup Y) : (relComap f K).subgroupOf G = K.comap f :=
  Subgroup.ext (mem_relComap f)

lemma relMap_self : relMap f G = f.range := by
  simp [relMap, MonoidHom.range_eq_map]

lemma relMap_le_range (H : Subgroup X) : relMap f H ≤ f.range := by
  rintro _ ⟨g, -, rfl⟩
  exact ⟨g,rfl⟩

lemma relMap_le_iff (h : H ≤ G) :
    relMap f H ≤ K ↔ H ≤ relComap f K := by
  rw [relMap, Subgroup.map_le_iff_le_comap, ← relComap_subgroupOf]
  exact ⟨fun hk _ hx => @hk ⟨_, h hx⟩ hx, fun hk _ hx => hk hx⟩

lemma relMap_relComap_eq (h : K ≤ f.range) : relMap f (relComap f K) = K := by
  rw [relMap, relComap_subgroupOf, Subgroup.map_comap_eq_self h]

lemma range_comp_inclusion (h : H ≤ G) :
    (f.comp (Subgroup.inclusion h)).range = relMap f H := by
  rw [MonoidHom.range_comp, Subgroup.inclusion_range]
  rfl

lemma relMap_comp_inclusion (h : H ≤ G) {U} (hu : U ≤ H) :
    relMap (f.comp (Subgroup.inclusion h)) U = relMap f U := by
  rw [← range_comp_inclusion _ hu, ← range_comp_inclusion _ (hu.trans h)]
  rfl

lemma relComap_comp_inclusion (h : H ≤ G) (K : Subgroup Y) :
    relComap (f.comp (Subgroup.inclusion h)) K = H ⊓ relComap f K := by
  ext x
  by_cases hx : x ∈ H
  · rw [Subgroup.mem_inf, and_iff_right hx, mem_relComap _ ⟨_,hx⟩,
      mem_relComap f ⟨_, h hx⟩]
    rfl
  exact iff_of_false (fun e => hx (relComap_le _ _ e)) (fun e => hx e.1)

lemma relMap_normal (h : G ≤ Subgroup.normalizer (H : Set X)) :
    f.range ≤ Subgroup.normalizer (relMap f H : Set Y) := by
  rintro _ ⟨g, rfl⟩
  exact Subgroup.le_normalizer_map f
    ⟨g, Subgroup.le_normalizer_comap G.subtype (h g.prop), rfl⟩

lemma relComap_normal (h : f.range ≤ Subgroup.normalizer (K : Set Y)) :
    G ≤ Subgroup.normalizer (relComap f K : Set X) := by
  intro g hg
  exact Subgroup.le_normalizer_map G.subtype
    ⟨⟨g,hg⟩, Subgroup.le_normalizer_comap f (h ⟨_, rfl⟩), rfl⟩

variable {f} [Preaffine X] [Preaffine Y]

lemma Regular.relComap_closed (hf : Regular f)
    (hG : ZClosed (G : Set X)) (hK : ZClosed (K : Set Y)) :
    ZClosed (relComap f K : Set X) :=
  hG.map_subtype (hK.comap hf)

lemma Regular.relMap_connected (hf : Regular f) (h : H ≤ G)
    (hH : ZConnected (H : Set X)) : ZConnected (relMap f H : Set Y) :=
  (hH.subgroupOf h).map hf

variable [Affine X] [ZFiniteType Y] [ZSeparated Y] [RegularMul Y] [RegularInv Y]

lemma Regular.relMap_closed (hf : Regular f)
    (hG : ZClosed (G : Set X)) (hH : ZClosed (H : Set X)) :
    ZClosed (relMap f H : Set Y) := by
  have := hG.affine_subgroup
  exact (hH.subgroupOf G).map hf

lemma Regular.relMap_component [RegularMul X] [RegularInv X]
    (hf : Regular f) (h : H ≤ G) (hH : ZClosed (H : Set X)) :
    relMap f (zIdentityComponent H) = zIdentityComponent (relMap f H) := by
  have hu : Regular (f.comp (Subgroup.inclusion h)) :=
    hf.comp (regular_subgroup_inclusion _)
  rw [← relMap_comp_inclusion f h (zIdentityComponent_le H),
    ← range_comp_inclusion _ h]
  exact hu.map_zIdentityComponent_range hH

end Relative

lemma isSS_cochar (c : ℂˣ →* GL n ℂ) (hc : Regular c) (t : ℂˣ) :
    IsSS (c t).val := by
  have hd : Diagonalizable c.range := diagonalizable_units.range_GL c hc
  exact hd.isSS ⟨t, rfl⟩

namespace Radical

variable (hG : ZClosed (G : Set (GL n ℂ)))
include hG

lemma component_le (hH : ZClosed (H : Set (GL n ℂ)))
    (h : unipotentRadical G ≤ H)
    (hc : ∀ c : ℂˣ →* GL n ℂ, Regular c → (∀ t, c t ∈ G) → ∀ t, c t ∈ H) :
    zIdentityComponent G ≤ H := by
  rw [← hG.lieAPI.lieOf_le_iff hH]
  show (lieOf G).toSubmodule ≤ (lieOf H).toSubmodule
  rw [← sup_radical hG, sup_le_iff, toralSpan_le]
  exact ⟨fun c hr hm => toralSpan_le_lieOf H
    (cocharDeriv_mem_toralSpan c hr (hc c hr hm)), lieOf_mono h⟩

variable (f : G →* GL m ℂ) (hf : Regular f)
include hf

lemma map_le : relMap f (unipotentRadical G) ≤ unipotentRadical f.range := by
  apply le_unipotentRadical (relMap_le_range _ _) (relMap_normal _ (normal hG))
  rintro _ ⟨g, hg, rfl⟩
  exact hG.map_isUnip f hf (unipotent hG hg)

lemma radical_range :
    unipotentRadical f.range = relMap f (unipotentRadical G) := by
  have := hG.affine_subgroup
  have hz := hf.zClosed_monoidHom_range
  let H := relComap f (unipotentRadical f.range)
  have hH := hf.relComap_closed hG (closed hz)
  have hle : H ≤ G := relComap_le _ _
  have he : relMap f (zIdentityComponent H) = unipotentRadical f.range := by
    rw [hf.relMap_component hle hH, relMap_relComap_eq _ (unipotentRadical_le _)]
    exact zConnected_iff_zIdentityComponent.mp (connected hz)
  refine le_antisymm ?_ (map_le hG f hf)
  rw [← he, relMap_le_iff _ ((zIdentityComponent_le H).trans hle)]
  apply component_le hH
    (hf.relComap_closed hG (hf.relMap_closed hG (closed hG)))
  · rw [← relMap_le_iff _ ((unipotentRadical_le _).trans hle),
      normal_subgroup hG hH hle (relComap_normal _ (normal hz))]
    exact relMap_mono _ inf_le_right
  · intro c hc hm t
    let g : G := ⟨c t, hle (hm t)⟩
    have hu : IsUnip (f g) := unipotent hz ((mem_relComap _ g).mp (hm t))
    have hs := hG.map_isSS f hf (g := g) (isSS_cochar c hc t)
    rw [mem_relComap _ g, hu.eq_one_of_isSS hs]
    exact one_mem _

end Radical

/-! ## Invariants of unipotent groups -/

lemma Unipotent.exists_fixed_taut (hu : Unipotent G)
    (hG : ZClosed (G : Set (GL n ℂ))) [Nontrivial (n → ℂ)] :
    ∃ v ≠ 0, ∀ g, tautRep G g v = v := by
  have := nilpotent_module (lieOf G) (fun _ hx => hu.lie_nilpotent hG hx)
  have := LieModule.nontrivial_max_triv_of_isNilpotent ℂ (lieOf G) (n → ℂ)
  obtain ⟨v, hv⟩ := exists_ne (0 : LieModule.maxTrivSubmodule ℂ (lieOf G) (n → ℂ))
  refine ⟨v.val, fun e => hv (Subtype.ext e),
    hG.lieAPI.fixed (hu.connected hG) (coeffRegular_taut G) _ (fun x => ?_)⟩
  rw [lieDeriv_taut]
  exact (LieModule.mem_maxTrivSubmodule _ _ _ _).mp v.prop x

lemma Unipotent.range (hu : Unipotent G) (hG : ZClosed (G : Set (GL n ℂ)))
    (f : G →* GL m ℂ) (hf : Regular f) : Unipotent f.range := by
  rintro _ ⟨g, rfl⟩
  exact hG.map_isUnip f hf (hu g.prop)

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

lemma Unipotent.exists_fixed (hu : Unipotent G)
    (hG : ZClosed (G : Set (GL n ℂ)))
    [FiniteDimensional ℂ V] [Nontrivial V]
    {ρ : Representation ℂ G V} (hr : CoeffRegular ρ) :
    ∃ v ≠ 0, ∀ g, ρ g v = v := by
  let b := finBasis ℂ V
  have hm := hr.regular_repMatrix b
  have := b.equivFun.injective.nontrivial
  have := hG.affine_subgroup
  obtain ⟨x, hx, hx'⟩ := (hu.range hG _ hm).exists_fixed_taut hm.zClosed_monoidHom_range
  obtain ⟨v,rfl⟩ := b.equivFun.surjective x
  refine ⟨v, fun e => hx (by rw [e, map_zero]), fun g => b.equivFun.injective ?_⟩
  rw [← toRep_repMatrix]
  exact hx' ⟨_, g, rfl⟩

section FixedMod
variable {X : Type*} [Monoid X] (ρ : Representation ℂ X V) (P : Submodule ℂ V)

/-- Second invariants: vectors fixed modulo a given submodule.
For `P = ⊥` this is the invariants. -/
def fixedMod : Submodule ℂ V := ⨅ g : X, P.comap (ρ g - LinearMap.id)

lemma mem_fixedMod {v} : v ∈ fixedMod ρ P ↔ ∀ g, ρ g v - v ∈ P :=
  Submodule.mem_iInf _

lemma mem_fixedMod_bot {v} : v ∈ fixedMod ρ ⊥ ↔ ∀ g, ρ g v = v := by
  simp [mem_fixedMod, sub_eq_zero]

lemma fixedMod_bot : fixedMod ρ ⊥ = charWeight ρ 1 := by
  ext v
  simp [mem_fixedMod_bot, mem_charWeight]

variable {ρ P}

lemma RepStable.le_fixedMod (hp : RepStable ρ P) : P ≤ fixedMod ρ P :=
  fun _ hx => (mem_fixedMod _ _).mpr (fun g => P.sub_mem (hp g hx) hx)

lemma mem_fixedMod_quot (hp : RepStable ρ P) {v} :
    v ∈ fixedMod ρ P ↔ ∀ g, (ρ.quotient P hp.le_comap) g (P.mkQ v) = P.mkQ v := by
  rw [mem_fixedMod]
  exact forall_congr' fun _ => (Submodule.Quotient.eq P).symm

end FixedMod

lemma repStable_fixedMod {X : Type*} [Group X] {G H : Subgroup X}
    (hle : H ≤ G) (hn : G ≤ Subgroup.normalizer (H : Set X))
    {ρ : Representation ℂ G V} {P} (hp : RepStable ρ P) :
    RepStable ρ (fixedMod (ρ.comp (Subgroup.inclusion hle)) P) := by
  let i := Subgroup.inclusion hle
  intro g v hv
  rw [mem_fixedMod] at hv ⊢
  intro h
  let y : H := ⟨_, (Subgroup.mem_normalizer_iff.mp (hn (g⁻¹).prop) _).mp h.prop⟩
  have he : i h * g = g * i y := by
    apply Subtype.ext
    simp [i, y, mul_assoc]
  change ρ (i h) (ρ g v) - ρ g v ∈ P
  rw [← Module.End.mul_apply, ← map_mul, he, map_mul, Module.End.mul_apply, ← map_sub]
  exact hp g (hv y)

section
variable [FiniteDimensional ℂ V] {ρ : Representation ℂ G V} {P : Submodule ℂ V}

lemma Unipotent.lt_fixedMod (hu : Unipotent G) (hG : ZClosed (G : Set (GL n ℂ)))
    (hr : CoeffRegular ρ) (hp : RepStable ρ P) (h : P ≠ ⊤) :
    P < fixedMod ρ P := by
  have := Submodule.Quotient.nontrivial_iff.mpr h
  obtain ⟨v, hv, hv'⟩ := hu.exists_fixed hG (hr.quotient P hp)
  obtain ⟨x,rfl⟩ := P.mkQ_surjective v
  exact lt_of_le_not_ge hp.le_fixedMod fun e =>
    hv ((Submodule.Quotient.mk_eq_zero P).mpr (e ((mem_fixedMod_quot hp).mpr hv')))

lemma Unipotent.eq_bot_of_disjoint (hu : Unipotent G) (hG : ZClosed (G : Set (GL n ℂ)))
    (hr : CoeffRegular ρ) (hp : RepStable ρ P)
    (hd : Disjoint (fixedMod ρ ⊥) P) : P = ⊥ := by
  by_contra h
  have := Submodule.nontrivial_iff_ne_bot.mpr h
  obtain ⟨v, hv, hv'⟩ := hu.exists_fixed hG (hr.sub P hp)
  have hm : v.val ∈ fixedMod ρ ⊥ :=
    (mem_fixedMod_bot ρ).mpr fun g => congrArg Subtype.val (hv' g)
  exact hv (Subtype.ext (Submodule.disjoint_def.mp hd _ hm v.prop))

/-- A unipotent group acts trivially if the invariant space has a stable complement. -/
lemma Unipotent.trivial_of_complement (hu : Unipotent G) (hG : ZClosed (G : Set (GL n ℂ)))
    (hr : CoeffRegular ρ) (hp : RepStable ρ P) (hd : IsCompl (fixedMod ρ ⊥) P)
    (g : G) : ρ g = 1 := by
  have he := hd.sup_eq_top
  rw [hu.eq_bot_of_disjoint hG hr hp hd.disjoint, sup_bot_eq] at he
  exact LinearMap.ext fun v => (mem_fixedMod_bot ρ).mp (by rw [he]; trivial) g

end

variable {K : Type} [Field K] [Algebra K ℂ]

lemma DefinedOver.taut_fixedMod (h : DefinedOver K (G : Set (GL n ℂ)))
    {P : Submodule ℂ (n → ℂ)} (hp : DefinedOver K (P : Set (n → ℂ))) :
    DefinedOver K (fixedMod (tautRep G) P : Set (n → ℂ)) := by
  intro σ hs v hv
  apply (mem_fixedMod _ _).mpr
  intro g
  have he : twist σ.symm g.val.val *ᵥ v - v ∈ P :=
    (mem_fixedMod _ _).mp hv ⟨_, h _ hs.symm g.prop⟩
  rw [tautRep_apply]
  simpa only [twist_sub, twist_matrix_mulVec, twist_twist_symm] using! hp σ hs he

namespace Radical

variable (hG : ZClosed (G : Set (GL n ℂ)))
include hG

theorem bot_of_complement (hK : DefinedOver K (G : Set (GL n ℂ)))
    (h : ∀ W : Submodule ℂ (n → ℂ), DefinedOver K (W : Set (n → ℂ)) →
      RepStable (tautRep G) W →
      ∃ W', RepStable (tautRep G) W' ∧ IsCompl W W') :
    unipotentRadical G = ⊥ := by
  have hb : DefinedOver K (SetLike.coe (⊥ : Submodule ℂ (n → ℂ))) := by
    intro σ _ v hv
    rw [show v = 0 from hv, twist_zero]
    exact zero_mem _
  obtain ⟨W', h', hc⟩ := h _ ((definedOver hG hK).taut_fixedMod hb)
    (repStable_fixedMod (unipotentRadical_le G) (normal hG) (repStable_bot _))
  have hp : RepStable (tautRep (unipotentRadical G)) W' :=
    h'.comp (Subgroup.inclusion (unipotentRadical_le G))
  refine eq_bot_iff.mpr fun g hg => ?_
  have he : (⟨g, hg⟩ : unipotentRadical G) = 1 := by
    apply tautRep_injective
    rw [map_one]
    exact (unipotent hG).trivial_of_complement (closed hG) (coeffRegular_taut _) hp hc _
  exact congrArg Subtype.val he

theorem bot_of_semisimple (hs : (tautRep G).IsSemisimpleRepresentation) :
    unipotentRadical G = ⊥ :=
  bot_of_complement hG (definedOver_complex _) (fun W _ => ssRep_iff.mp hs W)

theorem bot_of_reductive (hr : Reductive G) : unipotentRadical G = ⊥ :=
  bot_of_semisimple hG (hr.ssRep (coeffRegular_taut G))

theorem trace_ext (hb : unipotentRadical G = ⊥)
    {x} (hx : x ∈ lieOf G) (h : ∀ y ∈ lieOf G, (x * y).trace = 0) :
    x = 0 := by
  have hm := (mem_lie_radical_iff hG).mpr ⟨hx, h⟩
  rw [hb, lieOf_bot] at hm
  exact hm

theorem lie_span (hb : unipotentRadical G = ⊥) :
    (lieOf G).toSubmodule = toralSpan G := by
  rw [← sup_radical hG, hb, lieOf_bot]
  exact sup_bot_eq _

theorem bot_range_iff (f : G →* GL m ℂ) (hf : Regular f) :
    unipotentRadical f.range = ⊥ ↔ ∀ g : G, g.val ∈ unipotentRadical G → f g = 1 := by
  rw [radical_range hG f hf, relMap, ← le_bot_iff, Subgroup.map_le_iff_le_comap]
  exact ⟨fun h g hg => @h g hg, fun h g hg => h g hg⟩

theorem bot_range (hb : unipotentRadical G = ⊥)
    (f : G →* GL m ℂ) (hf : Regular f) :
    unipotentRadical f.range = ⊥ := by
  rw [bot_range_iff hG f hf, hb]
  intro g hg
  rw [show g = 1 from Subtype.ext hg, map_one]

end Radical

lemma ZTangent.eval_zero_of_finite {X : Type} [Preaffine X] {x : X} (D : ZTangent x)
    {f : X → ℂ} (hf : Regular f) (h : (range f).Finite) :
    D.eval f = 0 := by
  have hs := ((zClosed_of_finite (h.sdiff (t := {f x}))).preimage hf).compl
  apply Eq.trans _ (D.eval_const (f x))
  refine D.eval_eq_of_local hf regular_const hs (fun e => e.2 rfl) ?_
  intro y hy
  by_contra e
  exact hy ⟨⟨y,rfl⟩, e⟩

lemma zero_on_lie_of_finite (l : Dual ℂ (Matrix n n ℂ))
    (h : (range fun g : G => l g.val.val).Finite) {x} (hx : x ∈ lieOf G) :
    l x = 0 := by
  obtain ⟨D, rfl⟩ := hx
  exact (D.dual_deriv (vRegular_matIncl G) l).trans
    (D.eval_zero_of_finite (vRegular_matIncl G l) h)

lemma Radical.eq_component_of_finite_trace (hG : ZClosed (G : Set (GL n ℂ)))
    (h : (range fun g : G => g.val.val.trace).Finite) :
    unipotentRadical G = zIdentityComponent G := by
  refine le_antisymm (Radical.le_component hG)
    ((hG.lieAPI.lieOf_le_iff (Radical.closed hG)).mp ?_)
  intro x hx
  rw [Radical.mem_lie_radical_iff hG]
  refine ⟨hx, fun y hy => ?_⟩
  refine zero_on_lie_of_finite
    ((traceLinearMap _ _ _).comp (LinearMap.mulLeft ℂ x)) ?_ hy
  refine (finite_singleton (0 : ℂ)).subset ?_
  rintro _ ⟨g, rfl⟩
  exact zero_on_lie_of_finite
    ((traceLinearMap _ _ _).comp (LinearMap.mulRight ℂ g.val.val))
    (h.subset (by rintro _ ⟨z, rfl⟩; exact ⟨z * g, rfl⟩)) hx

lemma finite_of_trace (hG : ZClosed (G : Set (GL n ℂ))) (hr : Reductive G)
    (h : (range fun g : G => g.val.val.trace).Finite) : Finite G := by
  apply hG.lieAPI.lieOf_bot_iff.mp
  rw [← lieOf_component, ← Radical.eq_component_of_finite_trace hG h,
    Radical.bot_of_reductive hG hr, lieOf_bot]

end OAI.NumberTheory.Transcendence.Groups
