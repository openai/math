module

public import OAI.NumberTheory.Transcendence.Groups.Lie.Cochar
public import OAI.NumberTheory.Transcendence.Groups.Tangent.Rank
public import OAI.NumberTheory.Transcendence.Groups.Group.Image
public import OAI.NumberTheory.Transcendence.Groups.Affine.Null
public import OAI.NumberTheory.Transcendence.Groups.Tangent.Radical
import OAI.NumberTheory.Transcendence.Groups.Motion.Power

/-!
# Lie algebras via invariant vector fields

The tangent subspace of a subgroup of an affine group, preimages and intersections.
Proof via preservation of differential ideals under radical.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set Function

section

variable {X Y : Type} [Preaffine X] [Preaffine Y]

/-! ## Invariant vector fields -/

def coordCurry (a : coords (X × Y)) (x : X) : coords Y :=
  ((regular_const (y := x)).prodMk regular_id').pull a

theorem vRegular_coordCurry (a : coords (X × Y)) : VRegular (coordCurry a) := by
  induction a using coords_prod_induction with
  | mul b c =>
    exact (vRegular_const (v := c)).smul (regular_coord b)
  | add b c hb hc => exact hb.add hc

theorem Regular.eval_slice {f : X × Y → ℂ} (hf : Regular f)
    {y : Y} (D : ZTangent y) :
    Regular (fun x => D.eval fun z => f (x, z)) :=
  (vRegular_coordCurry hf.coord (ZTangent.toDual D)).congr fun _ =>
    ZTangent.toDual_apply _ _

variable [Group X] [Group Y]

namespace ZTangent

variable [RegularMul X]

/-- Extend to the left-invariant field. -/
def leftAt (D : ZTangent (1 : X)) (g : X) : ZTangent g :=
  ((regular_const (y := g)).mul regular_id').dmapTo (mul_one g) D

theorem leftAt_one (D : ZTangent (1 : X)) : D.leftAt 1 = D := by
  unfold leftAt
  rw [Regular.dmapTo_of_id _ one_mul]; rfl

theorem leftAt_eval (D : ZTangent (1 : X)) (g : X) {a : X → ℂ} (ha : Regular a) :
    (D.leftAt g).eval a = D.eval fun x => a (g * x) :=
  Regular.dmapTo_eval _ _ _ ha

def leftField (D : ZTangent (1 : X)) : Derivation ℂ (coords X) (coords X) where
  toFun a :=
    (show Regular (fun g => toDual (D.leftAt g) a) from
      (((regular_coord a).comp' regular_mul).eval_slice D).congr fun g =>
        ((toDual_apply _ _).trans (leftAt_eval D g (regular_coord a))).symm).coord
  map_add' a b := Subtype.ext (funext fun g => map_add (toDual (D.leftAt g)) a b)
  map_smul' c a := Subtype.ext (funext fun g => map_smul (toDual (D.leftAt g)) c a)
  map_one_eq_zero' := Subtype.ext (funext fun g => toDual_one (D.leftAt g))
  leibniz' a b := Subtype.ext (funext fun g => by
    change toDual (D.leftAt g) (a * b) =
      a.val g * toDual (D.leftAt g) b + b.val g * toDual (D.leftAt g) a
    rw [toDual_mul]; ring)

theorem leftField_val (D : ZTangent (1 : X)) (a : coords X) (g : X) :
    (D.leftField a).val g = toDual (D.leftAt g) a := rfl

theorem leftField_eval (D : ZTangent (1 : X)) (a : coords X) (g : X) :
    (D.leftField a).val g = D.eval fun x => a.val (g * x) :=
  (toDual_apply (D.leftAt g) a).trans (leftAt_eval D g (regular_coord a))

theorem leftField_pull [RegularMul Y] (f : X →* Y) (hf : Regular f)
    (D : ZTangent (1 : X)) (a : coords Y) :
    D.leftField (hf.pull a) = hf.pull ((hf.dmapTo (map_one f) D).leftField a) := by
  refine Subtype.ext (funext fun g => ?_)
  rw [leftField_eval, Regular.pull_apply, leftField_eval]
  rw [hf.dmapTo_eval _ _ ((regular_coord a).comp' (regular_const.mul regular_id'))]
  exact D.eval_congr fun x => by rw [Regular.pull_apply, map_mul]

end ZTangent

/-! ## Subgroup tangents -/

open ZTangent

/-- Tangent subspace of a subgroup. -/
def subgroupTangent (H : Subgroup X) : Submodule ℂ (ZTangent (1 : X)) :=
  (regular_subtype_val.dmapTo (show (1 : H).val = 1 from rfl)).range

variable {G H : Subgroup X}

theorem mem_subgroupTangent_iff {D : ZTangent (1 : X)} :
    D ∈ subgroupTangent H ↔
      ∀ a ∈ vanishingIdeal (H : Set X), toDual D a = 0 := by
  rw [subgroupTangent, zInducing_subtype_val.mem_range_dmapTo_iff]
  constructor
  · intro h a ha
    rw [toDual_apply]
    exact h _ (regular_coord a) (fun x => mem_vanishingIdeal.mp ha _ x.prop)
  · intro h a ha hz
    exact (toDual_apply D ha.coord).symm.trans (h _ (mem_vanishingIdeal.mpr fun _ hx => hz ⟨_, hx⟩))

theorem subgroupTangent_mono (h : G ≤ H) :
    subgroupTangent G ≤ subgroupTangent H := by
  intro D hD
  rw [mem_subgroupTangent_iff] at hD ⊢
  exact fun a ha => hD a (mem_vanishingIdeal.mpr fun _ hx => mem_vanishingIdeal.mp ha _ (h hx))

theorem dmapTo_mem_subgroupTangent
    {f : X → Y} (hf : Regular f) (e : f 1 = 1) {K : Subgroup Y}
    (hm : MapsTo f (H : Set X) (K : Set Y)) {D : ZTangent (1 : X)}
    (hD : D ∈ subgroupTangent H) :
    hf.dmapTo e D ∈ subgroupTangent K := by
  rw [mem_subgroupTangent_iff] at hD ⊢
  exact fun a ha => hD (hf.pull a) (mem_vanishingIdeal.mpr fun _ hx => mem_vanishingIdeal.mp ha _ (hm hx))

@[simp] theorem subgroupTangent_top : subgroupTangent (⊤ : Subgroup X) = ⊤ := by
  refine top_unique fun D _ => mem_subgroupTangent_iff.mpr fun a ha => ?_
  have h0 : a = 0 := Subtype.ext (funext fun x => mem_vanishingIdeal.mp ha x trivial)
  rw [h0, map_zero]

@[simp] theorem subgroupTangent_bot : subgroupTangent (⊥ : Subgroup X) = ⊥ := by
  rw [subgroupTangent, LinearMap.range_eq_bot]
  exact Regular.dmapTo_of_const _ (fun x => x.prop)

theorem dmapTo_mem_subgroupTangent_of_range
    {f : X → Y} (hf : Regular f) (e : f 1 = 1) {K : Subgroup Y}
    (hm : ∀ x, f x ∈ K) (D : ZTangent (1 : X)) :
    hf.dmapTo e D ∈ subgroupTangent K :=
  dmapTo_mem_subgroupTangent (H := ⊤) hf e (fun x _ => hm x) (by simp)

variable [RegularMul X]

theorem mem_subgroupTangent_iff_mapsTo {D : ZTangent (1 : X)} :
    D ∈ subgroupTangent H ↔
      MapsTo D.leftField (vanishingIdeal (H : Set X)) (vanishingIdeal (H : Set X)) := by
  rw [mem_subgroupTangent_iff]
  constructor
  · intro h a ha
    refine mem_vanishingIdeal.mpr fun g hg => ?_
    rw [leftField_val]
    exact h (((regular_const (y := g)).mul regular_id').pull a)
      (mem_vanishingIdeal.mpr fun x hx => mem_vanishingIdeal.mp ha _ (H.mul_mem hg hx))
  · intro h a ha
    have he := mem_vanishingIdeal.mp (h ha) 1 H.one_mem
    rwa [leftField_val, leftAt_one] at he

variable [Affine X]

/-- Detect membership via any system of differential equations defining the subgroup. -/
theorem mem_subgroupTangent_of_equations (H : Subgroup X) (S : Set (coords X))
    (hs : ∀ g, g ∈ H ↔ ∀ a ∈ S, a.val g = 0)
    {D : ZTangent (1 : X)}
    (hd : MapsTo D.leftField S (Ideal.span S)) :
    D ∈ subgroupTangent H := by
  have he : (H : Set X) = zeroLocus (Ideal.span S) := by
    ext g
    rw [SetLike.mem_coe, hs, mem_zeroLocus]
    exact (Ideal.span_le (s := S) (I := RingHom.ker (point g))).symm
  rw [mem_subgroupTangent_iff_mapsTo, he, vanishingIdeal_zeroLocus]
  apply Derivation.mapsTo_radical
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx => exact hd hx
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x hx ih =>
    rw [smul_eq_mul, Derivation.leibniz]
    exact add_mem (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_right _ _ hx)

theorem mem_subgroupTangent_comap [RegularMul Y]
    (f : X →* Y) (hf : Regular f) {K : Subgroup Y} (hK : ZClosed (K : Set Y))
    {D : ZTangent (1 : X)} :
    D ∈ subgroupTangent (K.comap f) ↔ hf.dmapTo (map_one f) D ∈ subgroupTangent K := by
  refine ⟨dmapTo_mem_subgroupTangent hf _ (fun _ h => h), fun h => ?_⟩
  apply mem_subgroupTangent_of_equations _ (hf.pull '' vanishingIdeal (K : Set Y))
  · intro g
    rw [forall_mem_image]
    change f g ∈ (K : Set Y) ↔ _
    conv_lhs => rw [← hK.zClosure_eq, ← zeroLocus_vanishingIdeal, mem_zeroLocus]
    rfl
  · rintro _ ⟨a, ha, rfl⟩
    rw [leftField_pull]
    exact Ideal.subset_span ⟨_, mem_subgroupTangent_iff_mapsTo.mp h ha, rfl⟩

theorem subgroupTangent_iInf {ι : Sort*} (G : ι → Subgroup X)
    (h : ∀ i, ZClosed (G i : Set X)) :
    subgroupTangent (⨅ i, G i) = ⨅ i, subgroupTangent (G i) := by
  refine le_antisymm (le_iInf fun i => subgroupTangent_mono (iInf_le G i)) (fun D hD => ?_)
  apply mem_subgroupTangent_of_equations _ (⋃ i, (vanishingIdeal (G i : Set X) : Set _))
  · intro g
    rw [Subgroup.mem_iInf]
    conv_rhs =>
      simp only [mem_iUnion, forall_exists_index]
      rw [forall_comm]
    refine forall_congr' fun i => ?_
    change g ∈ (G i : Set X) ↔ _
    conv_lhs => rw [← (h i).zClosure_eq, ← zeroLocus_vanishingIdeal, mem_zeroLocus]
    rfl
  · intro a ha
    obtain ⟨i, hi⟩ := mem_iUnion.mp ha
    exact Ideal.subset_span (mem_iUnion_of_mem i
      (mem_subgroupTangent_iff_mapsTo.mp (Submodule.mem_iInf _ |>.mp hD i) hi))

theorem subgroupTangent_inf (hG : ZClosed (G : Set X)) (hH : ZClosed (H : Set X)) :
    subgroupTangent (G ⊓ H) = subgroupTangent G ⊓ subgroupTangent H := by
  simpa [iInf_bool_eq] using subgroupTangent_iInf (fun i : Bool => cond i G H)
    (by rintro (_ | _) <;> assumption)

theorem finrank_subgroupTangent (h : ZClosed (H : Set X)) :
    Module.finrank ℂ (subgroupTangent H) = zdim (H : Set X) := by
  have := h.affine_subgroup
  rw [subgroupTangent, LinearMap.finrank_range_of_inj (zInducing_subtype_val.dmapTo_injective _),
    finrank_tangent_group]
  exact zdim_univ_subtype (s := (H : Set X))

theorem subgroupTangent_eq_bot_iff (h : ZClosed (H : Set X)) :
    subgroupTangent H = ⊥ ↔ Finite H := by
  rw [← Submodule.finrank_eq_zero, finrank_subgroupTangent h, zdim_eq_zero_iff]
  rfl

variable [RegularInv X]

theorem subgroupTangent_component (H : Subgroup X) :
    subgroupTangent (zIdentityComponent H) = subgroupTangent H := by
  refine le_antisymm (subgroupTangent_mono (zIdentityComponent_le _)) ?_
  rintro _ ⟨D, rfl⟩
  let K := (zIdentityComponent H).subgroupOf H
  obtain ⟨E, rfl⟩ := ((zOpen_zIdentityComponent H).bijective_dmap_val (1 : K)).2 D
  exact dmapTo_mem_subgroupTangent_of_range regular_subtype_val.subtype_val rfl
    (fun x => x.prop) E

theorem subgroupTangent_le_iff (hG : ZClosed (G : Set X)) (hH : ZClosed (H : Set X)) :
    subgroupTangent G ≤ subgroupTangent H ↔ zIdentityComponent G ≤ H := by
  rw [← subgroupTangent_component G]
  refine ⟨fun h => ?_, subgroupTangent_mono⟩
  have hk := hG.zIdentityComponent
  have hi : ZClosed (SetLike.coe <| zIdentityComponent G ⊓ H) := hk.inter hH
  have he := (zIrreducible_zIdentityComponent G).eq_of_zdim_le hi ⟨1, one_mem _⟩
    (show zIdentityComponent G ⊓ H ≤ zIdentityComponent G from inf_le_left) (by
      rw [← finrank_subgroupTangent hk, ← finrank_subgroupTangent hi,
        subgroupTangent_inf hk hH, inf_eq_left.mpr h])
  exact inf_eq_left.mp (SetLike.coe_injective he)

theorem eq_top_of_subgroupTangent (h : ZClosed (H : Set X))
    (hc : ZConnected (univ : Set X)) (ht : subgroupTangent H = ⊤) : H = ⊤ := by
  have hg : ZClosed ((⊤ : Subgroup X) : Set X) := zClosed_univ
  have he := (subgroupTangent_le_iff hg h).mp (by rw [ht]; exact le_top)
  rw [zConnected_iff_zIdentityComponent.mp hc] at he
  exact top_unique he

/-! ## Homomorphisms -/

variable [RegularMul Y] [ZSeparated Y]

omit [RegularInv X] in
theorem subgroupTangent_ker (f : X →* Y) (hf : Regular f) :
    subgroupTangent f.ker = LinearMap.ker (hf.dmapTo (map_one f)) := by
  ext D
  change D ∈ subgroupTangent ((⊥ : Subgroup Y).comap f) ↔ _
  rw [mem_subgroupTangent_comap f hf zClosed_subgroup_bot, subgroupTangent_bot]
  rfl

omit [RegularInv X] in
theorem Regular.injective_dmapTo_iff (f : X →* Y) (hf : Regular f) :
    Injective (hf.dmapTo (map_one f)) ↔ Finite f.ker := by
  rw [← LinearMap.ker_eq_bot, ← subgroupTangent_ker, subgroupTangent_eq_bot_iff hf.zClosed_ker]

omit [RegularInv X] in
theorem mem_subgroupTangent_eqLocus (f g : X →* Y) (hf : Regular f) (hg : Regular g)
    (D : ZTangent (1 : X)) :
    D ∈ subgroupTangent (f.eqLocus g) ↔
      hf.dmapTo (map_one f) D = hg.dmapTo (map_one g) D := by
  constructor
  · rintro ⟨E, rfl⟩
    rw [Regular.dmapTo_dmapTo, Regular.dmapTo_dmapTo]
    exact LinearMap.congr_fun (Regular.dmapTo_congr _ _ _ _ (fun x => x.prop)) _
  intro h
  let K := (MonoidHom.fst Y Y).eqLocus (MonoidHom.snd Y Y)
  have hK : ZClosed (K : Set (Y × Y)) := regular_fst.zClosed_eq regular_snd
  apply (mem_subgroupTangent_comap (f.prod g) (hf.prodMk hg) hK).mpr
  suffices (hf.prodMk hg).dmapTo (congrArg₂ Prod.mk (map_one f) (map_one g)) D =
      (hf.prodMk hf).dmapTo (congrArg₂ Prod.mk (map_one f) (map_one f)) D from
    this ▸ dmapTo_mem_subgroupTangent_of_range (hf.prodMk hf)
      (congrArg₂ Prod.mk (map_one f) (map_one f)) (fun _ => rfl) D
  rw [hf.dmapTo_pair hg (map_one f) (map_one g), hf.dmapTo_pair hf (map_one f) (map_one f), h]

theorem Regular.eq_of_dmapTo (hc : ZConnected (univ : Set X))
    (f g : X →* Y) (hf : Regular f) (hg : Regular g)
    (h : hf.dmapTo (map_one f) = hg.dmapTo (map_one g)) :
    f = g := by
  have he : f.eqLocus g = ⊤ :=
    eq_top_of_subgroupTangent (hf.zClosed_eq hg) hc
      (top_unique fun D _ => (mem_subgroupTangent_eqLocus _ _ hf hg D).mpr (by rw [h]))
  exact MonoidHom.ext fun x => show x ∈ f.eqLocus g by rw [he]; trivial

omit [RegularInv X] in
theorem mem_subgroupTangent_centralizer {s : Set X} {D : ZTangent (1 : X)} :
    D ∈ subgroupTangent (Subgroup.centralizer s) ↔ ∀ g ∈ s, tangentAd g D = D := by
  let K (g : X) := (MulAut.conj g).toMonoidHom.eqLocus (MonoidHom.id X)
  have hK (g : X) : Regular (MulAut.conj g).toMonoidHom :=
    (regular_const.mul regular_id').mul regular_const
  have he : Subgroup.centralizer s = ⨅ g : s, K g := by
    ext x
    rw [Subgroup.mem_iInf, Subgroup.mem_centralizer_iff]
    change _ ↔ ∀ g : s, g.val * x * g.val⁻¹ = x
    simp only [mul_inv_eq_iff_eq_mul, Subtype.forall]
  rw [he, subgroupTangent_iInf (fun g : s => K g) (fun g => (hK g).zClosed_eq regular_id),
    Submodule.mem_iInf, Subtype.forall]
  refine forall_congr' fun g => forall_congr' fun _ => ?_
  exact mem_subgroupTangent_eqLocus _ (MonoidHom.id X) (hK g) regular_id D

end

/-! ## Exactness for matrix Lie algebras -/

attribute [local instance 100] LieRing.ofAssociativeRing

open Matrix ZTangent

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable {G H : Subgroup (GL n ℂ)}
theorem glEquiv_dmapTo {X : Type} [Preaffine X] {x : X}
    {f : X → GL n ℂ} (hf : Regular f) {g : GL n ℂ} (e : f x = g) (D : ZTangent x) :
    glEquiv g (hf.dmapTo e D) = D.deriv (fun z => (f z).val) :=
  dmapTo_deriv D hf e (vRegular_matrix.mpr regular_units_val)

theorem glEquiv_mem_lieOf {D : ZTangent (1 : GL n ℂ)} :
    glEquiv 1 D ∈ lieOf G ↔ D ∈ subgroupTangent G := by
  rw [mem_lieOf, subgroupTangent, LinearMap.mem_range]
  refine exists_congr fun E => ?_
  rw [← (glEquiv (1 : GL n ℂ)).injective.eq_iff, glEquiv_dmapTo]
  rfl

theorem lieOf_le_iff_subgroupTangent :
    lieOf G ≤ lieOf H ↔ subgroupTangent G ≤ subgroupTangent H := by
  change (∀ ⦃x⦄, x ∈ lieOf G → x ∈ lieOf H) ↔ _
  simp only [(glEquiv (1 : GL n ℂ)).surjective.forall, glEquiv_mem_lieOf]
  rfl

theorem tangentMat_mem_lieOf_map (K : Subgroup G) (D : ZTangent (1 : G)) :
    tangentMat _ D ∈ lieOf (K.map G.subtype) ↔ D ∈ subgroupTangent K := by
  rw [mem_lieOf]
  constructor
  · rintro ⟨E, h⟩
    let f (x : K.map G.subtype) : G :=
      ⟨x.val, by obtain ⟨y, _, he⟩ := x.prop; rw [← he]; exact y.prop⟩
    have hf : Regular f := regular_subtype_val.subtype_mk _
    have he : f 1 = 1 := rfl
    have hd : hf.dmapTo he E = D :=
      tangentMat_injective _ ((tangentMat_dmapTo hf he E).trans h)
    rw [← hd]
    refine dmapTo_mem_subgroupTangent_of_range hf he (fun x => ?_) E
    obtain ⟨y, hy, hxy⟩ := x.prop
    rwa [← show y = f x from Subtype.ext hxy]
  · rintro ⟨E, rfl⟩
    rw [tangentMat_dmapTo]
    exact deriv_mem_lieOf (G := K.map G.subtype) regular_subtype_val.subtype_val
      (fun x => ⟨x, x.prop, rfl⟩) rfl E

theorem mem_lieOf_centralizer (s : Set (GL n ℂ)) (x : Matrix n n ℂ) :
    x ∈ lieOf (Subgroup.centralizer s) ↔
      ∀ g ∈ s, g.val * x * (g⁻¹).val = x := by
  obtain ⟨D, rfl⟩ := (glEquiv (1 : GL n ℂ)).surjective x
  rw [glEquiv_mem_lieOf, mem_subgroupTangent_centralizer]
  refine forall_congr' fun g => forall_congr' fun _ => ?_
  let p : GL n ℂ →* Matrix n n ℂ := Units.coeHom _
  have hp : VRegular p := vRegular_matrix.mpr regular_units_val
  have he : glEquiv 1 (tangentAd g D) = g.val * glEquiv 1 D * (g⁻¹).val :=
    deriv_tangentAd hp g D
  rw [← he, EmbeddingLike.apply_eq_iff_eq]

namespace ZClosed

variable (hG : ZClosed (G : Set (GL n ℂ)))
include hG

theorem finrank_lieOf :
    Module.finrank ℂ (lieOf G) = zdim (G : Set (GL n ℂ)) := by
  have := hG.affine_subgroup
  rw [← (tangentLie G).finrank_eq, finrank_tangent_group]
  exact zdim_univ_subtype (s := (G : Set (GL n ℂ)))

theorem lieOf_bot_iff : lieOf G = ⊥ ↔ Finite G := by
  rw [← LieSubalgebra.toSubmodule_inj]
  change (lieOf G).toSubmodule = ⊥ ↔ _
  rw [← Submodule.finrank_eq_zero]
  change Module.finrank ℂ (lieOf G) = 0 ↔ _
  rw [hG.finrank_lieOf, zdim_eq_zero_iff]
  rfl

theorem lieOf_le_iff (hH : ZClosed (H : Set (GL n ℂ))) :
    lieOf G ≤ lieOf H ↔ Groups.zIdentityComponent G ≤ H :=
  lieOf_le_iff_subgroupTangent.trans (subgroupTangent_le_iff hG hH)

theorem lieOf_inf (hH : ZClosed (H : Set (GL n ℂ))) :
    lieOf (G ⊓ H) = lieOf G ⊓ lieOf H := by
  ext x
  obtain ⟨D, rfl⟩ := (glEquiv (1 : GL n ℂ)).surjective x
  rw [LieSubalgebra.mem_inf, glEquiv_mem_lieOf, glEquiv_mem_lieOf, glEquiv_mem_lieOf,
    subgroupTangent_inf hG hH]
  rfl

theorem mem_lieOf_preimage (f : G →* GL m ℂ) (hf : Regular f)
    {H : Subgroup (GL m ℂ)} (hH : ZClosed (H : Set (GL m ℂ))) (x : lieOf G) :
    x.val ∈ lieOf ((H.comap f).map G.subtype) ↔ lieMatrixMap f hf x ∈ lieOf H := by
  have := hG.affine_subgroup
  obtain ⟨D, rfl⟩ := (tangentLie G).surjective x
  rw [lieMatrixMap_tangentLie, ← glEquiv_dmapTo hf (map_one f),
    glEquiv_mem_lieOf, coe_tangentLie, tangentMat_mem_lieOf_map]
  exact mem_subgroupTangent_comap _ hf hH

theorem mem_lieOf_subgroupCenter (x : lieOf G) :
    x.val ∈ lieOf (Groups.subgroupCenter G) ↔ ∀ g, lieConj g x = x := by
  rw [Groups.subgroupCenter, hG.lieOf_inf (zClosed_centralizer _), LieSubalgebra.mem_inf,
    and_iff_right x.prop, mem_lieOf_centralizer, Subtype.forall]
  exact forall_congr' fun g => forall_congr' fun hg => by rw [← Subtype.coe_inj, coe_lieConj]

end ZClosed

/-! ## Representations -/

variable {X : Type} [Group X]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Subspace stabilizer in a representation. -/
def subspaceStab (ρ : Representation ℂ X V) (P : Submodule ℂ V) : Subgroup X where
  carrier := {g | ∀ v ∈ P, ρ g v ∈ P}
  one_mem' v hv := by simpa using hv
  mul_mem' {g h} hg hh v hv := by rw [map_mul]; exact hg _ (hh _ hv)
  inv_mem' {g} hg v hv := by
    have hinv (w : V) : ρ g⁻¹ (ρ g w) = w := by rw [← Module.End.mul_apply, ← map_mul]; simp
    let p : P →ₗ[ℂ] P := (ρ g).restrict hg
    have hp : Injective p := fun _ _ h =>
      Subtype.ext ((show LeftInverse (ρ g⁻¹) (ρ g) from hinv).injective (congrArg Subtype.val h))
    obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective hp ⟨v,hv⟩
    rw [← show ρ g w.val = v from congrArg Subtype.val hw, hinv]
    exact w.prop

variable [Preaffine X] {ρ : Representation ℂ X V}

theorem CoeffRegular.zClosed_subspaceStab (hr : CoeffRegular ρ) (P : Submodule ℂ V) :
    ZClosed (subspaceStab ρ P : Set X) := by
  change ZClosed {g | ∀ v ∈ P, ρ g v ∈ P}
  simp only [ofPred_forall]
  exact zClosed_iInter fun v => zClosed_iInter fun _ => VRegular.zClosed_mem (hr v) P

variable [RegularMul X]

theorem ZTangent.leftField_coeff (hr : CoeffRegular ρ)
    (D : ZTangent (1 : X)) (v : V) (l : Module.Dual ℂ V) :
    D.leftField (hr v l).coord = (hr (D.deriv ρ v) l).coord := by
  refine Subtype.ext (funext fun g => ?_)
  rw [leftField_eval]
  change D.eval (fun x => l (ρ (g * x) v)) = (l.comp (ρ g)) (D.deriv ρ v)
  rw [deriv_apply D hr.vRegular, dual_deriv D (show VRegular _ from hr v)]
  exact D.eval_congr fun x => by rw [map_mul]; rfl

theorem mem_subgroupTangent_stab [Affine X] (hr : CoeffRegular ρ)
    (P : Submodule ℂ V) {D : ZTangent (1 : X)} :
    D ∈ subgroupTangent (subspaceStab ρ P) ↔ ∀ v ∈ P, D.deriv ρ v ∈ P := by
  constructor
  · rintro ⟨E, rfl⟩ v hv
    rw [deriv_apply _ hr.vRegular, dmapTo_deriv _ _ _ (show VRegular _ from hr v)]
    exact E.deriv_mem P (fun g => g.prop v hv)
  intro h
  apply mem_subgroupTangent_of_equations _
    {a | ∃ v ∈ P, ∃ l ∈ P.dualAnnihilator, a = (hr v l).coord}
  · intro g
    simp only [mem_ofPred, forall_exists_index, and_imp]
    constructor
    · rintro hg _ v hv l hl rfl
      exact (Submodule.mem_dualAnnihilator _).mp hl _ (hg v hv)
    · intro he v hv
      exact (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp (fun l hl =>
        he _ v hv l hl rfl)
  · rintro _ ⟨v, hv, l, hl, rfl⟩
    exact Ideal.subset_span ⟨_, h v hv, l, hl, D.leftField_coeff hr v l⟩

theorem ZTangent.leftAt_surjective (g : X) (D : ZTangent g) :
    ∃ E, leftAt E g = D :=
  ⟨((regular_const (y := g⁻¹)).mul regular_id').dmapTo (inv_mul_cancel g) D,
   Regular.dmapTo_leftInverse _ _ _ _ (mul_inv_cancel_left g) D⟩

theorem Regular.eq_of_dmap_zero {Y Z : Type} [Preaffine Y] [Preaffine Z]
    [Affine Y] [ZFiniteType Z] [ZSeparated Z]
    (hc : ZConnected (univ : Set Y)) {f : Y → Z}
    (hf : Regular f) (hz : ∀ y, hf.dmap y = 0) (a b : Y) :
    f a = f b := by
  have : Nonempty Y := ⟨a⟩
  obtain ⟨_, _, ⟨x, hx⟩, hs⟩ := hf.exists_zOpen_zdim_le_rank
  have hh := hs x hx
  rw [hz, LinearMap.range_zero, finrank_bot, Nat.le_zero, zdim_eq_zero_iff] at hh
  have hr := hc.image hf
  rw [image_univ] at hr
  let := zariski Z
  have hm : (range f).Subsingleton :=
    hr.isConnected.isPreconnected.isDiscrete_iff_subsingleton.mp hh.isDiscrete
  exact hm ⟨a, rfl⟩ ⟨b, rfl⟩

variable [Affine X] (hc : ZConnected (univ : Set X))
include hc

theorem eq_of_leftField_zero (a : coords X) (hz : ∀ D : ZTangent (1 : X), D.leftField a = 0)
    (g h : X) : a.val g = a.val h := by
  refine Regular.eq_of_dmap_zero hc (regular_coord a) ?_ g h
  intro x
  refine LinearMap.ext fun D => ext_complex ?_
  obtain ⟨E, rfl⟩ := leftAt_surjective x D
  rw [LinearMap.zero_apply, zero_eval, Regular.dmapTo_eval _ _ _ regular_id]
  change (E.leftAt x).eval a.val = 0
  rw [← toDual_apply, ← leftField_val, hz]
  rfl

theorem fixed_iff_deriv (hr : CoeffRegular ρ) (v : V) :
    (∀ g, ρ g v = v) ↔ ∀ D : ZTangent (1 : X), D.deriv ρ v = 0 := by
  constructor
  · intro h D
    rw [deriv_apply _ hr.vRegular]
    simp_rw [h]
    exact deriv_const _ _
  · intro h g
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro l
    rw [map_sub, sub_eq_zero]
    have he := eq_of_leftField_zero hc (hr v l).coord (fun D => by
      rw [leftField_coeff, h]
      exact Subtype.ext (funext fun g => by
        change l (ρ g 0) = 0; simp)) g 1
    change l (ρ g v) = l (ρ 1 v) at he
    simpa using he

theorem repStable_iff_deriv [RegularInv X] (hr : CoeffRegular ρ) (P : Submodule ℂ V) :
    RepStable ρ P ↔ ∀ D : ZTangent (1 : X), ∀ v ∈ P, D.deriv ρ v ∈ P := by
  constructor
  · intro h D v hv
    rw [deriv_apply _ hr.vRegular]
    exact D.deriv_mem P (fun g => h g hv)
  · intro h g
    have hs : subspaceStab ρ P = ⊤ :=
      eq_top_of_subgroupTangent (hr.zClosed_subspaceStab P) hc
        (top_unique fun D _ => (mem_subgroupTangent_stab hr P).mpr (h D))
    intro v hv
    have : g ∈ subspaceStab ρ P := hs.symm ▸ (show g ∈ (⊤ : Subgroup X) from trivial)
    exact this v hv

omit hc

namespace ZClosed

variable {ρ : Representation ℂ G V} (hG : ZClosed (G : Set (GL n ℂ)))
    (h : ZConnected (G : Set (GL n ℂ)))
include hG h

theorem fixed_iff_lieDeriv (hr : CoeffRegular ρ) (v : V) :
    (∀ g, ρ g v = v) ↔ ∀ x : lieOf G, lieDeriv ρ hr.vRegular x v = 0 := by
  have := hG.affine_subgroup
  rw [fixed_iff_deriv h.univ_subgroup hr]
  simp only [(tangentLie G).surjective.forall, lieDeriv_tangentLie]

theorem repStable_iff_lieDeriv (hr : CoeffRegular ρ) (P : Submodule ℂ V) :
    RepStable ρ P ↔ ∀ x : lieOf G, ∀ v ∈ P, lieDeriv ρ hr.vRegular x v ∈ P := by
  have := hG.affine_subgroup
  rw [repStable_iff_deriv h.univ_subgroup hr]
  simp only [(tangentLie G).surjective.forall, lieDeriv_tangentLie]

end ZClosed

end OAI.NumberTheory.Transcendence.Groups
