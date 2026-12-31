module

public import OAI.NumberTheory.Langlands.SmRep.IndPatch
public import OAI.NumberTheory.Langlands.SmRep.Contraction

/-!
# Tensor products of compact inductions

The projection formula and external tensor product. These are true even
for arbitrary continuous homomorphisms: here one uses that values attainable
by sections are precisely those fixed near the identity for the induced
topology. See also the patching lemma.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

open Topology.Langlands

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

open scoped TensorProduct

section Linear

variable {V W V' W' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']

lemma contractRight_naturality (p : V →ₗ[ℂ] V') (m : W →ₗ[ℂ] ℂ) (t : V ⊗[ℂ] W) :
    contractRight V' m (TensorProduct.map p LinearMap.id t) = p (contractRight V m t) := by
  induction t with
  | tmul => simp
  | add _ _ ha hb => simp only [map_add, ha, hb]

lemma contractLeft_naturality (q : W →ₗ[ℂ] W') (l : V →ₗ[ℂ] ℂ) (t : V ⊗[ℂ] W) :
    contractLeft W' l (TensorProduct.map LinearMap.id q t) = q (contractLeft W l t) := by
  induction t with
  | tmul => simp
  | add _ _ ha hb => simp only [map_add, ha, hb]

private lemma genInv (p : V →ₗ[ℂ] W) :
    ∃ i : W →ₗ[ℂ] V, ∀ x ∈ LinearMap.range p, p (i x) = x := by
  obtain ⟨s,hs⟩ := p.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr p.surjective_rangeRestrict)
  obtain ⟨i,rfl⟩ := s.exists_extend
  refine ⟨i, fun x hx => ?_⟩
  have := DFunLike.congr_fun hs (⟨x,hx⟩ : LinearMap.range p)
  exact congrArg Subtype.val this

lemma tensor_mem_map (p : V →ₗ[ℂ] V') (q : W →ₗ[ℂ] W') (t : V' ⊗[ℂ] W')
    (hv : ∀ m, contractRight V' m t ∈ LinearMap.range p)
    (hw : ∀ l, contractLeft W' l t ∈ LinearMap.range q) :
    ∃ s, TensorProduct.map p q s = t := by
  obtain ⟨i,hi⟩ := genInv p
  obtain ⟨j,hj⟩ := genInv q
  have h : TensorProduct.map (p.comp i) LinearMap.id t = t := by
    apply contractRight_ext
    intro m
    rw [contractRight_naturality]
    exact hi _ (hv m)
  have k : TensorProduct.map LinearMap.id (q.comp j) t = t := by
    apply contractLeft_ext
    intro l
    rw [contractLeft_naturality]
    exact hj _ (hw l)
  refine ⟨TensorProduct.map i j t, ?_⟩
  rw [TensorProduct.map_map]
  have := (congrArg (TensorProduct.map LinearMap.id (q.comp j)) h).trans k
  rwa [TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id] at this

lemma tensor_ext_left {ι : Type} (p : ι → V →ₗ[ℂ] V')
    (hp : ∀ x y, (∀ i, p i x = p i y) → x = y)
    {s t : V ⊗[ℂ] W}
    (h : ∀ i, TensorProduct.map (p i) LinearMap.id s = TensorProduct.map (p i) LinearMap.id t) :
    s = t := by
  apply contractRight_ext
  intro m
  apply hp
  intro i
  rw [← contractRight_naturality, ← contractRight_naturality, h]

lemma tensor_ext_right {ι : Type} (q : ι → W →ₗ[ℂ] W')
    (hq : ∀ x y, (∀ i, q i x = q i y) → x = y)
    {s t : V ⊗[ℂ] W}
    (h : ∀ i, TensorProduct.map LinearMap.id (q i) s = TensorProduct.map LinearMap.id (q i) t) :
    s = t := by
  apply contractLeft_ext
  intro l
  apply hq
  intro i
  rw [← contractLeft_naturality, ← contractLeft_naturality, h]

end Linear

variable [IsTopologicalGroup G]

/-- Construct an intertwiner into induction from its evaluations. -/
def mkHomInd {π : SmRep H} {σ : SmRep G} {f : H →ₜ* G} (e : G → σ →ₗ[ℂ] π)
    (he : ∀ h g t, e (f h * g) t = π.ρ h (e g t))
    (hr : ∀ g a t, e (g * a) t = e g (σ.ρ a t)) :
    σ.Hom (π.ind f) where
  toFun t := π.mkInd f (fun g => e g t) (fun h g => he h g t)
    ((σ.smooth t).mono fun a ha g => by rw [hr, ha])
  map_add' _ _ := π.ext_ind f fun g => map_add (e g) _ _
  map_smul' _ _ := π.ext_ind f fun g => map_smul (e g) _ _
  comm' a t := π.ext_ind f fun g => (hr g a t).symm

section Projection

variable (π : SmRep H) (f : H →ₜ* G) (σ : SmRep G)

def tensorToInd :
    ((π.cind f).tensor σ).Hom ((π.tensor (σ.pull f)).ind f) :=
  mkHomInd (fun g => TensorProduct.map (π.evalCind f g) (σ.ρ g))
    (by
      intro h g t
      change _ = TensorProduct.map (π.ρ h) (σ.ρ (f h)) _
      rw [TensorProduct.map_map]
      congr 2
      · exact LinearMap.ext fun _ => evalCind_mul ..
      · exact LinearMap.ext fun _ => σ.ρ_mul ..)
    (by
      intro g a t
      change _ = TensorProduct.map _ _ (TensorProduct.map _ _ t)
      rw [TensorProduct.map_map]
      congr 2
      exact LinearMap.ext fun _ => σ.ρ_mul ..)

def tensorToCind :
    ((π.cind f).tensor σ).Hom ((π.tensor (σ.pull f)).cind f) :=
  (π.tensorToInd f σ).toCind (by
    intro t
    induction t using TensorProduct.inductionOn with
    | add _ _ ha hb => rw [map_add]; exact Sub.add_mem _ ha hb
    | tmul v w =>
      refine (mem_compactSub _).mpr ((boundedMod_cind v).mono fun g hg e => hg ?_)
      change TensorProduct.map _ _ (v ⊗ₜ[ℂ] w) = _
      rw [TensorProduct.map_tmul, show π.evalCind f g v = 0 from e, TensorProduct.zero_tmul])

lemma eval_tensorToCind (t : (π.cind f).tensor σ) (g : G) :
    (π.tensor (σ.pull f)).evalCind f g (π.tensorToCind f σ t) =
      TensorProduct.map (π.evalCind f g) (σ.ρ g) t := rfl

lemma tensorToCind_injective : Function.Injective (π.tensorToCind f σ) := by
  intro s t h
  apply tensor_ext_left (π.evalCind f) (fun _ _ => π.ext_cind f)
  intro g
  have e := congrArg ((π.tensor (σ.pull f)).evalCind f g) h
  rw [eval_tensorToCind, eval_tensorToCind] at e
  have e' := congrArg (TensorProduct.map LinearMap.id (σ.ρ g⁻¹)) e
  rwa [TensorProduct.map_map, TensorProduct.map_map, LinearMap.id_comp,
    show (σ.ρ g⁻¹).comp (σ.ρ g) = LinearMap.id from LinearMap.ext (σ.ρ_inv_ρ g)] at e'

variable [T2Space G] [TotallyDisconnectedSpace G] [LocallyCompactSpace G]

lemma range_tensor_patchable : Patchable (LinearMap.range (π.tensorToCind f σ).toLinearMap) := by
  intro N hN
  obtain ⟨K,hK,hKN⟩ := exists_isCO_le hN
  refine ⟨K,hK.isOpen,hKN,?_⟩
  rintro x _ ⟨t,rfl⟩
  refine ⟨TensorProduct.map (π.cutCell f x hK.isOpen) LinearMap.id t,
    (π.tensor _).ext_cind f fun g => ?_⟩
  rw [evalCind_cutCell, Hom.coe_toLinearMap, eval_tensorToCind, eval_tensorToCind,
    TensorProduct.map_map, LinearMap.comp_id]
  split
  · next hg =>
      rw [show (π.evalCind f g).comp (π.cutCell f x hK.isOpen) = π.evalCind f g from
        LinearMap.ext fun _ => by rw [LinearMap.comp_apply, evalCind_cutCell, ite_eq_left hg]]
  · next hg =>
      rw [show (π.evalCind f g).comp (π.cutCell f x hK.isOpen) = 0 from
        LinearMap.ext fun _ => by rw [LinearMap.comp_apply, evalCind_cutCell, ite_eq_right hg]; rfl]
      simp

lemma tensorToCind_surjective : Function.Surjective (π.tensorToCind f σ) := by
  intro v
  apply mem_of_patchable (π.range_tensor_patchable f σ)
  intro x
  let t := (π.tensor (σ.pull f)).evalCind f x v
  have h := (range_evalCind (f := f) x t).mp ⟨v,rfl⟩
  have hh : ∀ᶠ a in comap f (𝓝 (1 : G)),
      TensorProduct.map LinearMap.id (σ.ρ (f a)) t = t :=
    (show Tendsto f (comap f (𝓝 (1 : G))) (𝓝 1) from tendsto_comap).eventually
      (((trivial G π).tensor σ).smooth t)
  have h' : ∀ m, contractRight π m t ∈ LinearMap.range (π.evalCind f x) := by
    intro m
    apply (range_evalCind x _).mpr
    filter_upwards [h, hh] with a ha he
    rw [← contractRight_naturality]
    congr 1
    conv_lhs => rw [← he]
    rw [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp]
    exact ha
  obtain ⟨s,hs⟩ := tensor_mem_map _ (σ.ρ x) t h' (fun _ => (σ.ρ_bijective x).surjective _)
  exact ⟨π.tensorToCind f σ s, ⟨s,rfl⟩,hs⟩

/-- Projection formula for compact induction. -/
def cindTensor : ((π.tensor (σ.pull f)).cind f).Iso ((π.cind f).tensor σ) :=
  ((π.tensorToCind f σ).ofBijective
    ⟨π.tensorToCind_injective f σ, π.tensorToCind_surjective f σ⟩).symm

lemma evalCind_cindTensor_symm (t : (π.cind f).tensor σ) (g : G) :
    (π.tensor (σ.pull f)).evalCind f g ((π.cindTensor f σ).symm t) =
      TensorProduct.map (π.evalCind f g) (σ.ρ g) t := rfl

end Projection

section Outer

variable {G' H' : Type} [Group G'] [TopologicalSpace G'] [Group H'] [TopologicalSpace H']
variable (π : SmRep H) (σ : SmRep H') (f : H →ₜ* G) (f' : H' →ₜ* G')

omit [IsTopologicalGroup G] in
lemma indCell_prod (x g : G × G') (K : Subgroup G) (K' : Subgroup G') :
    g ∈ indCell (f.prodMap f') x (K.prod K') ↔
      g.1 ∈ indCell f x.1 K ∧ g.2 ∈ indCell f' x.2 K' := by
  constructor
  · rintro ⟨h,k,hk,rfl⟩
    exact ⟨⟨h.1,k.1,hk.1,rfl⟩, ⟨h.2,k.2,hk.2,rfl⟩⟩
  · rintro ⟨⟨h,k,hk,e⟩,⟨h',k',hk',e'⟩⟩
    exact ⟨(h,h'),(k,k'),⟨hk,hk'⟩,Prod.ext e e'⟩

variable [IsTopologicalGroup G']

omit [IsTopologicalGroup G] [IsTopologicalGroup G'] in
lemma IsCocompact.prodMap {f : H →ₜ* G} {f' : H' →ₜ* G'} (h : IsCocompact f)
    (h' : IsCocompact f') : IsCocompact (f.prodMap f') := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,h'⟩ := h'
  refine ⟨_,hC.prod hD, fun g => ?_⟩
  obtain ⟨a,x,hx,e⟩ := h g.1
  obtain ⟨b,y,hy,e'⟩ := h' g.2
  exact ⟨(a,b),(x,y),⟨hx,hy⟩,Prod.ext e e'⟩

def outerToInd :
    ((π.cind f).outer (σ.cind f')).Hom ((π.outer σ).ind (f.prodMap f')) :=
  mkHomInd (fun g => TensorProduct.map (π.evalCind f g.1) (σ.evalCind f' g.2))
    (by
      intro h g t
      change _ = TensorProduct.map (π.ρ h.1) (σ.ρ h.2) _
      rw [TensorProduct.map_map]
      congr 2
      · exact LinearMap.ext fun _ => evalCind_mul ..
      · exact LinearMap.ext fun _ => evalCind_mul ..)
    (by
      intro g a t
      change _ = TensorProduct.map _ _ (TensorProduct.map _ _ t)
      rw [TensorProduct.map_map]
      rfl)

def outerToCind :
    ((π.cind f).outer (σ.cind f')).Hom ((π.outer σ).cind (f.prodMap f')) :=
  (π.outerToInd σ f f').toCind (by
    intro t
    induction t using TensorProduct.inductionOn with
    | add _ _ ha hb => rw [map_add]; exact Sub.add_mem _ ha hb
    | tmul v w =>
      obtain ⟨C,hC,h⟩ := π.compact_cind f v
      obtain ⟨D,hD,h'⟩ := σ.compact_cind f' w
      refine ⟨_, hC.prod hD, fun g hg => ?_⟩
      change TensorProduct.map _ _ (v ⊗ₜ[ℂ] w) ≠ 0 at hg
      rw [TensorProduct.map_tmul] at hg
      obtain ⟨a,x,hx,e⟩ := h _ (fun e => hg (by rw [e, TensorProduct.zero_tmul]))
      obtain ⟨b,y,hy,e'⟩ := h' _ (fun e => hg (by rw [e, TensorProduct.tmul_zero]))
      exact ⟨(a,b),(x,y),⟨hx,hy⟩,Prod.ext e e'⟩)

lemma eval_outerToCind (t : (π.cind f).outer (σ.cind f')) (g : G × G') :
    (π.outer σ).evalCind (f.prodMap f') g (π.outerToCind σ f f' t) =
      TensorProduct.map (π.evalCind f g.1) (σ.evalCind f' g.2) t := rfl

lemma outerToCind_injective : Function.Injective (π.outerToCind σ f f') := by
  intro s t h
  apply tensor_ext_left (π.evalCind f) (fun _ _ => π.ext_cind f)
  intro g
  apply tensor_ext_right (σ.evalCind f') (fun _ _ => σ.ext_cind f')
  intro g'
  rw [TensorProduct.map_map, TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]
  exact congrArg ((π.outer σ).evalCind _ (g,g')) h

open Classical in
private lemma cut_outer {K : Subgroup G} {K' : Subgroup G'}
    (hK : IsOpen (K : Set G)) (hK' : IsOpen (K' : Set G'))
    (hKp : IsOpen (K.prod K' : Set (G × G'))) (x : G × G')
    (t : (π.cind f).outer (σ.cind f')) :
    π.outerToCind σ f f'
      (TensorProduct.map (π.cutCell f x.1 hK) (σ.cutCell f' x.2 hK') t) =
      (π.outer σ).cutCell (f.prodMap f') x hKp (π.outerToCind σ f f' t) := by
  induction t using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | tmul v w =>
    refine (π.outer σ).ext_cind _ fun g => ?_
    by_cases h : g.1 ∈ indCell f x.1 K <;>
      by_cases h' : g.2 ∈ indCell f' x.2 K' <;>
      simp [evalCind_cutCell, eval_outerToCind, indCell_prod, h, h']

variable [T2Space G] [TotallyDisconnectedSpace G] [LocallyCompactSpace G]
  [T2Space G'] [TotallyDisconnectedSpace G'] [LocallyCompactSpace G']

lemma range_outer_patchable :
    Patchable (LinearMap.range (π.outerToCind σ f f').toLinearMap) := by
  intro N hN
  rw [nhds_prod_eq] at hN
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp hN
  obtain ⟨K,hK,ku⟩ := exists_isCO_le (show U ∈ 𝓝 (1 : G) from hU)
  obtain ⟨K',hK',kv⟩ := exists_isCO_le (show V ∈ 𝓝 (1 : G') from hV)
  refine ⟨K.prod K', hK.isOpen.prod hK'.isOpen, fun _ ha => h ⟨ku ha.1,kv ha.2⟩, ?_⟩
  rintro x _ ⟨t,rfl⟩
  exact ⟨_,cut_outer π σ f f' hK.isOpen hK'.isOpen _ x t⟩

lemma outerToCind_surjective : Function.Surjective (π.outerToCind σ f f') := by
  intro v
  apply mem_of_patchable (π.range_outer_patchable σ f f')
  intro x
  let t := (π.outer σ).evalCind (f.prodMap f') x v
  have h := (range_evalCind (f := f.prodMap f') x t).mp ⟨v,rfl⟩
  refine (tensor_mem_map (π.evalCind f x.1) (σ.evalCind f' x.2) t ?_ ?_).elim
    (fun s hs => ⟨π.outerToCind σ f f' s, ⟨s,rfl⟩,hs⟩)
  · intro m
    apply (range_evalCind x.1 _).mpr
    have lim : Tendsto (fun a => (a,1)) (comap f (𝓝 1)) (comap (f.prodMap f') (𝓝 1)) := by
      rw [tendsto_comap_iff]
      change Tendsto (fun a => (f a, f' 1)) _ _
      rw [map_one]
      exact tendsto_comap.prodMk_nhds tendsto_const_nhds
    filter_upwards [lim.eventually h] with a ha
    change TensorProduct.map (π.ρ a) (σ.ρ 1) t = t at ha
    rw [show σ.ρ 1 = LinearMap.id from σ.ρ.map_one] at ha
    rw [← contractRight_naturality, ha]
  · intro l
    apply (range_evalCind x.2 _).mpr
    have lim : Tendsto (fun b => (1,b)) (comap f' (𝓝 1)) (comap (f.prodMap f') (𝓝 1)) := by
      rw [tendsto_comap_iff]
      change Tendsto (fun b => (f 1, f' b)) _ _
      rw [map_one]
      exact tendsto_const_nhds.prodMk_nhds tendsto_comap
    filter_upwards [lim.eventually h] with b hb
    change TensorProduct.map (π.ρ 1) (σ.ρ b) t = t at hb
    rw [show π.ρ 1 = LinearMap.id from π.ρ.map_one] at hb
    rw [← contractLeft_naturality, hb]

def cindOuter : ((π.outer σ).cind (f.prodMap f')).Iso ((π.cind f).outer (σ.cind f')) :=
  ((π.outerToCind σ f f').ofBijective
    ⟨π.outerToCind_injective σ f f', π.outerToCind_surjective σ f f'⟩).symm

lemma evalCind_cindOuter_symm (t : (π.cind f).outer (σ.cind f')) (g : G × G') :
    (π.outer σ).evalCind (f.prodMap f') g ((π.cindOuter σ f f').symm t) =
      TensorProduct.map (π.evalCind f g.1) (σ.evalCind f' g.2) t := rfl

end Outer

end OAI.NumberTheory.Langlands.SmRep
