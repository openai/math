module

public import OAI.NumberTheory.Transcendence.Arith.LocalCoh.Defs

/-!
# Low-degree exact sequence
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def.LocalEP

open Representation Module Filter Function
open scoped Topology
open Arith Arith.LocalCoh

variable {G : Type} [Group G] [TopologicalSpace G]
variable {k : Type} [Field k]
local notation "Rep" => Representation k G
local infix:25 " ⟶ " => IntertwiningMap

variable
  {L : Type} [AddCommGroup L] [Module k L]
  {M : Type} [AddCommGroup M] [Module k M]
  {N : Type} [AddCommGroup N] [Module k N]
  {ℓ : Representation k G L} {μ : Representation k G M} {ν : Representation k G N}

omit [TopologicalSpace G] in
lemma act (f : ℓ ⟶ μ) (g) (x) : f (ℓ g x) = μ g (f x) :=
  f.isIntertwining ..

section Maps

def zm (f : ℓ ⟶ μ) : Z ℓ →ₗ[k] Z μ where
  toFun x := ⟨fun g => f (x.val g), x.2.1.comp f,
    fun _ _ => by simp only [x.2.2,map_add,act]⟩
  map_add' x y := Subtype.ext (funext fun _ => map_add f _ _)
  map_smul' a x := Subtype.ext (funext fun _ => map_smul f _ _)

lemma zm_apply (f : ℓ ⟶ μ) (x) (g) : (zm f x).val g = f (x.val g) := rfl

lemma inj_zm {f : ℓ ⟶ μ} (h : Injective f) : Injective (zm f) := by
  intro x y e
  exact Subtype.ext (funext fun g => h (congrFun (congrArg Subtype.val e) g))

def zme (e : ℓ.Equiv μ) : Z ℓ ≃ₗ[k] Z μ :=
  LinearEquiv.ofLinearMap (zm e.toIntertwiningMap) (zm e.symm.toIntertwiningMap)
    (LinearMap.ext fun _ => Subtype.ext (funext fun _ => e.apply_symm_apply _))
    (LinearMap.ext fun _ => Subtype.ext (funext fun _ => e.symm_apply_apply _))

omit [TopologicalSpace G] in
lemma d_map (f : ℓ ⟶ μ) (b) (g h) :
    f (d ℓ b g h) = d μ (f ∘ b) g h := by
  simp [d_apply,act]

def z2m (f : ℓ ⟶ μ) : Z2 ℓ →ₗ[k] Z2 μ where
  toFun x := ⟨fun g h => f (x.val g h), x.2.1.comp f, fun _ _ _ => by
    simp only [← act, ← map_add, x.2.2]⟩
  map_add' _ _ := Subtype.ext (funext₂ fun _ _ => map_add f _ _)
  map_smul' _ _ := Subtype.ext (funext₂ fun _ _ => map_smul f _ _)

lemma z2m_apply (f : ℓ ⟶ μ) (x) (g h) :
    (z2m f x).val g h = f (x.val g h) := rfl

def hm₀ (f : ℓ ⟶ μ) : H ℓ →ₗ[k] H μ :=
  (B2 ℓ).mapQ _ (z2m f) (by
    rintro x ⟨b,hb,h⟩
    exact ⟨f ∘ b, hb.comp f, funext₂ fun _ _ => by rw [← d_map, h, z2m_apply]⟩)

lemma hm₀_cls (f : ℓ ⟶ μ) (x) :
    hm₀ f (cls ℓ x) = cls μ (z2m f x) := rfl

def hm : (ℓ ⟶ μ) →ₗ[k] H ℓ →ₗ[k] H μ where
  toFun := hm₀
  map_add' f g := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨x,rfl⟩ := cls_surjective x
    rw [LinearMap.add_apply,hm₀_cls,hm₀_cls,hm₀_cls,← map_add]
    rfl
  map_smul' a f := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨x,rfl⟩ := cls_surjective x
    rw [LinearMap.smul_apply,hm₀_cls,hm₀_cls,← map_smul]
    rfl

lemma hm_cls (f : ℓ ⟶ μ) (x) :
    hm f (cls ℓ x) = cls μ (z2m f x) := rfl

lemma hm_comp (g : μ ⟶ ν) (f : ℓ ⟶ μ) (x) :
    hm (g.comp f) x = hm g (hm f x) := by
  obtain ⟨x,rfl⟩ := cls_surjective x
  rfl

lemma hm_id (x) : hm (IntertwiningMap.id ℓ) x = x := by
  obtain ⟨x,rfl⟩ := cls_surjective x; rfl

lemma hm_inv {f : ℓ ⟶ μ} {g : μ ⟶ ℓ} (h : LeftInverse g f) :
    LeftInverse (hm g) (hm f) := by
  have hg : g.comp f = .id ℓ := DFunLike.ext _ _ h
  intro x
  rw [← hm_comp,hg,hm_id]

def hme (e : ℓ.Equiv μ) : H ℓ ≃ₗ[k] H μ :=
  LinearEquiv.ofLinearMap (hm e.toIntertwiningMap) (hm e.symm.toIntertwiningMap)
    (LinearMap.ext (hm_inv e.right_inv)) (LinearMap.ext (hm_inv e.left_inv))

end Maps

/-- An exact sequence with continuous action. -/
structure SES (i : ℓ ⟶ μ) (π : μ ⟶ ν) : Prop where
  inj : Injective i
  exact : Exact i π
  surj : Surjective π
  lc : IsLocallyConstant μ

namespace SES

variable {i : ℓ ⟶ μ} {π : μ ⟶ ν} (s : SES i π)
include s

lemma left : IsLocallyConstant ℓ := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp s.lc g] with h e
  exact LinearMap.ext fun x => s.inj (by rw [act,act,e])

lemma right : IsLocallyConstant ν := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp s.lc g] with h e
  ext x
  obtain ⟨x,rfl⟩ := s.surj x
  rw [← act,← act,e]

lemma comp (x) : π (i x) = 0 := (s.exact _).mpr ⟨x,rfl⟩

lemma exact_z : Exact (zm i) (zm π) := by
  intro y
  constructor
  · intro h
    choose x hx using fun g => (s.exact _).mp (show π (y.val g) = 0 from
      congrFun (congrArg Subtype.val h) g)
    have e : i ∘ x = y.val := funext hx
    exact ⟨⟨x, IsLocallyConstant.desc x i (e.symm ▸ y.2.1) s.inj,
      fun _ _ => s.inj (by rw [map_add,act,hx,hx,hx,y.2.2])⟩, Subtype.ext e⟩
  · rintro ⟨x,rfl⟩
    exact Subtype.ext (funext fun _ => s.comp _)

lemma z2_left (y : Z2 μ) (h : ∀ g l, π (y.val g l) = 0) :
    ∃ x, z2m i x = y := by
  choose x hx using fun g l => (s.exact _).mp (h g l)
  have hlc : IsLocallyConstant (uncurry x) := by
    refine IsLocallyConstant.desc _ i ?_ s.inj
    have e : i ∘ uncurry x = uncurry y.val := funext fun _ => hx ..
    rw [e]
    exact y.2.1
  exact ⟨⟨x, hlc, fun _ _ _ => s.inj (by rw [map_add,map_add,act,hx,hx,hx,hx,y.2.2])⟩,
    Subtype.ext (funext₂ hx)⟩

variable (i π) in
def Conn (z : Z ν) (x : Z2 ℓ) : Prop :=
  ∃ b, IsLocallyConstant b ∧ π ∘ b = z.val ∧ d μ b = (z2m i x).val

omit s in
lemma Conn.sub {z z'} {x x'} (h : Conn i π z x) (j : Conn i π z' x') :
    Conn i π (z-z') (x-x') := by
  obtain ⟨b,hb,h,e⟩ := h
  obtain ⟨c,hc,j,f⟩ := j
  exact ⟨b-c, hb.sub hc,
    funext fun g => (map_sub π _ _).trans (congrArg₂ _ (congrFun h g) (congrFun j g)),
    by rw [map_sub,e,f,map_sub]; rfl⟩

omit s in
lemma Conn.smul {z x} (h : Conn i π z x) (a : k) :
    Conn i π (a • z) (a • x) := by
  obtain ⟨b,hb,h,e⟩ := h
  exact ⟨a • b, hb.comp (a • ·),
    funext fun g => (map_smul π a _).trans (congrArg _ (congrFun h g)),
    by rw [map_smul,e,map_smul]; rfl⟩

lemma conn_unique {z x x'} (h : Conn i π z x) (j : Conn i π z x') :
    cls ℓ x = cls ℓ x' := by
  obtain ⟨b,hb,e,f⟩ := h.sub j
  rw [sub_self] at e
  choose a ha using fun g => (s.exact _).mp (show π (b g) = 0 from congrFun e g)
  have ha' : i ∘ a = b := funext ha
  rw [← sub_eq_zero, ← map_sub, cls_eq_zero]
  exact ⟨a, IsLocallyConstant.desc a i (ha'.symm ▸ hb) s.inj,
    funext₂ fun _ _ => s.inj (by rw [d_map,ha',f,z2m_apply])⟩

variable [IsTopologicalGroup G]

lemma conn_lift (z : Z ν) {b} (hb : IsLocallyConstant b)
    (e : π ∘ b = z.val) :
    ∃ x, d μ b = (z2m i x).val := by
  let y : Z2 μ := ⟨_, d_mem s.lc hb⟩
  obtain ⟨x,hx⟩ := s.z2_left y (fun g l => by
    change π (d μ b g l) = _
    rw [d_map,e,((mem_Z ν _).mp z.2).2]; rfl)
  exact ⟨x,by rw [hx]⟩

lemma conn (z : Z ν) : ∃ x, Conn i π z x := by
  choose t ht using s.surj
  have h := z.2.1.comp t
  obtain ⟨x,hx⟩ := s.conn_lift z h (funext fun _ => ht _)
  exact ⟨x, _, h, funext fun _ => ht _, hx⟩

def δ : Z ν →ₗ[k] H ℓ where
  toFun z := cls ℓ (s.conn z).choose
  map_add' z z' := by
    rw [← sub_eq_iff_eq_add, ← map_sub]
    exact s.conn_unique (by
      simpa using (s.conn (z+z')).choose_spec.sub (s.conn z').choose_spec)
      (s.conn z).choose_spec
  map_smul' a z := by
    rw [RingHom.id_apply, ← map_smul]
    exact s.conn_unique (s.conn _).choose_spec ((s.conn z).choose_spec.smul a)

lemma δ_eq {z x} (h : Conn i π z x) : s.δ z = cls ℓ x :=
  s.conn_unique (s.conn z).choose_spec h

lemma exact_zδ : Exact (zm π) s.δ := by
  intro z
  constructor
  · obtain ⟨x,hx⟩ := s.conn z
    rw [s.δ_eq hx, cls_eq_zero]
    obtain ⟨b,hb,e,f⟩ := hx
    rintro ⟨a,ha,h⟩
    refine ⟨⟨b - i ∘ a, (mem_Z μ _).mpr ⟨hb.sub (ha.comp i), ?_⟩⟩, ?_⟩
    · rw [map_sub,f,sub_eq_zero]
      exact funext₂ fun _ _ => by rw [← d_map,h,z2m_apply]
    · exact Subtype.ext (funext fun g => (map_sub π (b g) (i _)).trans
        (by rw [s.comp,sub_zero]; exact congrFun e g))
  · rintro ⟨x,rfl⟩
    rw [s.δ_eq (x := 0), map_zero]
    exact ⟨x.val, x.2.1, rfl, by rw [((mem_Z μ _).mp x.2).2,map_zero]; rfl⟩

lemma exact_δh : Exact s.δ (hm i) := by
  intro t
  constructor
  · obtain ⟨x,rfl⟩ := cls_surjective t
    rw [hm_cls,cls_eq_zero]
    rintro ⟨b,hb,h⟩
    refine ⟨⟨π ∘ b, (mem_Z ν _).mpr ⟨hb.comp π, ?_⟩⟩, s.δ_eq ⟨b,hb,rfl,h⟩⟩
    exact funext₂ fun _ _ => by rw [← d_map,h,z2m_apply,s.comp]; rfl
  · rintro ⟨z,rfl⟩
    obtain ⟨x,hx⟩ := s.conn z
    rw [s.δ_eq hx,hm_cls,cls_eq_zero]
    exact ⟨_, hx.choose_spec.1, hx.choose_spec.2.2⟩

lemma exact_h : Exact (hm i) (hm π) := by
  intro t
  constructor
  · obtain ⟨y,rfl⟩ := cls_surjective t
    rw [hm_cls,cls_eq_zero]
    rintro ⟨b,hb,h⟩
    choose t ht using s.surj
    let z : Z2 μ := ⟨_, d_mem s.lc (hb.comp t)⟩
    have e : π ∘ (t ∘ b) = b := funext fun _ => ht _
    obtain ⟨x,hx⟩ := s.z2_left (y-z) (fun g l => by
      change π (y.val g l - d μ (t ∘ b) g l) = _
      rw [map_sub,d_map,e,h,z2m_apply,sub_self])
    have hz : cls μ z = 0 := (cls_eq_zero _).mpr ⟨_, hb.comp t, rfl⟩
    exact ⟨cls ℓ x, by rw [hm_cls,hx,map_sub,hz,sub_zero]⟩
  · rintro ⟨x,rfl⟩
    have : π.comp i = 0 := DFunLike.ext _ _ s.comp
    rw [← hm_comp, this, map_zero, LinearMap.zero_apply]

end SES

section Finite

variable {f : L →ₗ[k] M} {g : M →ₗ[k] N}

lemma finite_mid [Finite L] [Finite N] (h : Exact f g) : Finite M := by
  have : Finite g.ker := by
    rw [h.linearMap_ker_eq]
    exact .of_surjective _ (LinearMap.range_eq_top.mp f.range_rangeRestrict)
  have : Finite (M ⧸ g.ker) := .of_injective _ g.quotKerEquivRange.injective
  let e : M ≃ (M ⧸ g.ker) × g.ker :=
    AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := g.ker.toAddSubgroup)
  exact .of_injective _ e.injective

lemma rank_exact [FiniteDimensional k M] (h : Exact f g) :
    finrank k f.range + finrank k g.range = finrank k M := by
  rw [← h.linearMap_ker_eq, add_comm, g.finrank_range_add_finrank_ker]

lemma rank_edges [FiniteDimensional k M] (hf : Injective f) (h : Exact f g) (hg : Surjective g) :
    finrank k M = finrank k L + finrank k N := by
  rw [← rank_exact h, LinearMap.finrank_range_of_inj hf, LinearMap.range_eq_top.mpr hg,
    finrank_top]

end Finite

/-- Euler defect. -/
def D (r : ℕ) (μ : Rep M) : ℤ :=
  (r+1) * (finrank k M : ℤ) - finrank k (Z μ) + finrank k (H μ)

lemma D_iso (r : ℕ) (e : ℓ.Equiv μ) : D r ℓ = D r μ := by
  rw [D,D,e.toLinearEquiv.finrank_eq,(zme e).finrank_eq,(hme e).finrank_eq]

namespace SES

variable {i : ℓ ⟶ μ} {π : μ ⟶ ν} (s : SES i π)
include s

lemma dim [Finite M] : finrank k M = finrank k L + finrank k N :=
  rank_edges (f := i.toLinearMap) (g := π.toLinearMap) s.inj s.exact s.surj

variable [IsTopologicalGroup G] [Finite (Z μ)] [Finite (Z ν)]

lemma dim_z :
    finrank k (Z μ) + finrank k s.δ.range = finrank k (Z ℓ) + finrank k (Z ν) := by
  rw [← rank_exact s.exact_zδ, ← rank_exact s.exact_z,
    LinearMap.finrank_range_of_inj (inj_zm s.inj), add_assoc]

variable [Finite M] [Finite (H ℓ)] [Finite (H μ)]

lemma defect (r : ℕ) :
    D r μ + finrank k (H ν) = D r ℓ + D r ν + finrank k (hm π).range := by
  rw [D,D,D,s.dim,Nat.cast_add,mul_add]
  have := s.dim_z
  have := rank_exact s.exact_δh
  have := rank_exact s.exact_h
  omega

variable [Finite (H ν)]

lemma le (r : ℕ) : D r μ ≤ D r ℓ + D r ν := by
  have := s.defect r
  have := (hm π).range.finrank_le
  omega

lemma eq_iff (r : ℕ) :
    D r μ = D r ℓ + D r ν ↔ Surjective (hm π) := by
  rw [← LinearMap.range_eq_top]
  have := s.defect r
  constructor
  · intro he
    exact Submodule.eq_top_of_finrank_eq (by omega)
  · intro he
    rw [he,finrank_top] at this
    omega

end SES

lemma lc_prod (h : IsLocallyConstant ℓ) (j : IsLocallyConstant μ) :
    IsLocallyConstant (ℓ.prod μ) :=
  h.comp₂ j fun f g => f.prodMap g

open IntertwiningMap in
lemma prod_seq (h : IsLocallyConstant ℓ) (j : IsLocallyConstant μ) :
    SES (inl k ℓ μ) (snd k ℓ μ) where
  inj _ _ e := congrArg Prod.fst e
  exact := by
    rintro ⟨x,y⟩
    constructor
    · rintro (h : y = 0)
      subst y
      exact ⟨x,rfl⟩
    · rintro ⟨z,e⟩
      exact (congrArg Prod.snd e).symm
  surj := snd_surjective ℓ μ
  lc := lc_prod h j

/-- Z¹ and H² both finite. -/
def Both (μ : Rep M) := Finite (Z μ) ∧ Finite (H μ)

lemma SES.finite [IsTopologicalGroup G] {i : ℓ ⟶ μ} {π : μ ⟶ ν}
    (s : SES i π) (hl : Both ℓ) (hn : Both ν) : Both μ := by
  obtain ⟨_,_⟩ := hl
  obtain ⟨_,_⟩ := hn
  exact ⟨finite_mid s.exact_z, finite_mid s.exact_h⟩

lemma both_zero [Subsingleton M] : Both μ ∧ ∀ r, D r μ = 0 := by
  have : Subsingleton (H μ) := cls_surjective.subsingleton
  exact ⟨⟨inferInstance,inferInstance⟩, by simp [D,finrank_zero_of_subsingleton]⟩

open IntertwiningMap in
lemma D_prod [IsTopologicalGroup G] [Finite L] [Finite M]
    (h : IsLocallyConstant ℓ) (j : IsLocallyConstant μ) (hl : Both ℓ) (hm : Both μ) (r : ℕ) :
    D r (ℓ.prod μ) = D r ℓ + D r μ := by
  have s := prod_seq h j
  obtain ⟨_,_⟩ := s.finite hl hm
  obtain ⟨_,_⟩ := hl
  obtain ⟨_,_⟩ := hm
  rw [s.eq_iff]
  exact (hm_inv (f := inr k ℓ μ) (g := snd k ℓ μ) (fun _ => rfl)).surjective

section Short

omit [TopologicalSpace G]

def subIn (S : Subrepresentation μ) : S.toRepresentation ⟶ μ :=
  ⟨S.toSubmodule.subtype, fun _ => rfl⟩

def quotR (S : Subrepresentation μ) :=
  μ.quotient S.toSubmodule S.apply_mem_toSubmodule

def quotOut (S : Subrepresentation μ) : μ ⟶ quotR S :=
  ⟨S.toSubmodule.mkQ, fun _ => rfl⟩

def kerR (π : μ ⟶ ν) := (π.ker _ _).toRepresentation

def kerIn (π : μ ⟶ ν) : kerR π ⟶ μ := subIn _

def cokR (i : ℓ ⟶ μ) := quotR (i.range _ _)

def cokOut (i : ℓ ⟶ μ) : μ ⟶ cokR i := quotOut _

end Short

lemma sub_seq (h : IsLocallyConstant μ) (S : Subrepresentation μ) :
    SES (subIn S) (quotOut S) where
  inj := Subtype.val_injective
  exact x := (Submodule.Quotient.mk_eq_zero _).trans (by
    exact ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.2⟩)
  surj := Submodule.mkQ_surjective _
  lc := h

lemma ker_seq (h : IsLocallyConstant μ) {π : μ ⟶ ν} (hp : Surjective π) :
    SES (kerIn π) π where
  inj := Subtype.val_injective
  exact x := ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.2⟩
  surj := hp
  lc := h

lemma cok_seq (h : IsLocallyConstant μ) {i : ℓ ⟶ μ} (hi : Injective i) :
    SES i (cokOut i) where
  inj := hi
  exact _ := Submodule.Quotient.mk_eq_zero _
  surj := Submodule.mkQ_surjective _
  lc := h

section Hom

omit [TopologicalSpace G]

variable (ν) in
def pre (f : ℓ ⟶ μ) : (μ ⟶ ν) →ₗ[k] (ℓ ⟶ ν) :=
  (IntertwiningMap.llcomp ℓ μ ν).flip f

lemma pre_apply (f : ℓ ⟶ μ) (g : μ ⟶ ν) (x) : pre ν f g x = g (f x) := rfl

variable (ν) in
lemma inj_pre {f : ℓ ⟶ μ} (hf : Surjective f) : Injective (pre ν f) := by
  intro g h e
  refine DFunLike.ext _ _ fun x => ?_
  obtain ⟨x,rfl⟩ := hf x
  exact DFunLike.congr_fun e x

end Hom

lemma SES.exact_pre {i : ℓ ⟶ μ} {π : μ ⟶ ν} (s : SES i π)
    {T : Type} [AddCommGroup T] [Module k T] (τ : Rep T) :
    Exact (pre τ π) (pre τ i) := by
  intro f
  constructor
  · intro h
    obtain ⟨t,ht⟩ := π.toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr s.surj)
    let a := f.toLinearMap ∘ₗ t
    have ha (x) : a (π x) = f x := by
      obtain ⟨y,hy⟩ := (s.exact (t (π x) - x)).mp (by
        rw [map_sub,sub_eq_zero]; exact DFunLike.congr_fun ht _)
      change f (t (π x)) = _
      rw [← sub_eq_zero, ← map_sub, ← hy]
      exact DFunLike.congr_fun h y
    refine ⟨⟨a, ?_⟩, DFunLike.ext _ _ ha⟩
    intro g
    refine LinearMap.ext fun x => ?_
    obtain ⟨x,rfl⟩ := s.surj x
    rw [LinearMap.comp_apply,LinearMap.comp_apply (τ g),← act,ha,ha,act]
  · rintro ⟨a,rfl⟩
    exact DFunLike.ext _ _ fun x => show a (π (i x)) = 0 by rw [s.comp,map_zero]

section Line

omit [TopologicalSpace G]

variable {α β : Representation k G k}

def forget : (ℓ ⟶ μ) →ₗ[k] L →ₗ[k] M where
  toFun f := f.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma inj_forget : Injective (forget (ℓ := ℓ) (μ := μ)) := fun _ _ h =>
  IntertwiningMap.ext h

lemma hom_line_le [FiniteDimensional k L] : finrank k (ℓ ⟶ α) ≤ finrank k L := by
  have h := LinearMap.finrank_le_finrank_of_injective (inj_forget (ℓ := ℓ) (μ := α))
  rwa [Module.finrank_linearMap, Module.finrank_self, mul_one] at h

lemma hom_self_line : finrank k (α ⟶ α) = 1 := by
  apply le_antisymm
  · exact hom_line_le.trans (Module.finrank_self k).le
  · exact finrank_pos_iff_exists_ne_zero.mpr
      ⟨.id α, fun e => one_ne_zero (DFunLike.congr_fun e 1)⟩

lemma eq_line {f : α ⟶ β} (hf : f ≠ 0) : α = β := by
  have hf' (x) : f x = x * f 1 := by simpa using map_smul f x (1 : k)
  have h1 : f 1 ≠ 0 := fun h => hf (DFunLike.ext _ _ fun x => by rw [hf',h,mul_zero]; rfl)
  refine MonoidHom.ext fun g => LinearMap.ext fun x => mul_right_cancel₀ h1 ?_
  rw [← hf', act, hf', mul_comm x, ← smul_eq_mul, map_smul, smul_eq_mul, mul_comm]

lemma hom_line_zero (h : α ≠ β) : finrank k (α ⟶ β) = 0 := by
  by_contra! hn
  obtain ⟨f,hf⟩ := finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero hn)
  exact h (eq_line hf)

end Line

end OAI.NumberTheory.Transcendence.Modularity.Def.LocalEP
