module

public import OAI.NumberTheory.Transcendence.Modularity.Def.LocalShapiro
public import OAI.NumberTheory.Transcendence.Arith.LocalCoh.Cup
import OAI.NumberTheory.Transcendence.Arith.Local.Degree
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Bounding H² via unipotent cocycles
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def.LocalEP

open Representation Module Filter Function
open scoped Topology
open Arith Arith.LocalCoh

variable {G : Type} [Group G] [TopologicalSpace G]
variable {p : ℕ} [Fact p.Prime]
local notation "k" => ZMod p
local notation "Rep" => Representation k G
local infix:25 " ⟶ " => IntertwiningMap

variable
  {L : Type} [AddCommGroup L] [Module (ZMod p) L]
  {M : Type} [AddCommGroup M] [Module (ZMod p) M]
  {ℓ : Representation (ZMod p) G L} {μ : Representation (ZMod p) G M}

local notation "𝟙" => trivR k G

namespace SES

variable {i : ℓ ⟶ μ} {π : μ ⟶ trivR (ZMod p) G} (s : SES i π)
include s

lemma movement :
    ∃ v, π v = 1 ∧ ∃ z : Z ℓ, ∀ g, i (z.val g) = μ g v - v := by
  obtain ⟨v,hv⟩ := s.surj 1
  choose z hz using fun g => (s.exact (μ g v - v)).mp (by
    rw [map_sub,act,sub_eq_zero]; rfl)
  refine ⟨v,hv,⟨z, IsLocallyConstant.desc z i ?_ s.inj, ?_⟩, hz⟩
  · rw [show i ∘ z = fun g => μ g v - v from funext hz]
    exact s.lc.comp (fun a => a v - v)
  · intro g h
    apply s.inj
    simp only [hz,map_add,act,map_sub,map_mul,Module.End.mul_apply]
    abel

lemma δ_cup [IsTopologicalGroup G] {v} (hv : π v = 1) {z : Z ℓ}
    (hz : ∀ g, i (z.val g) = μ g v - v) (y : Z 𝟙) :
    s.δ y = cup ℓ z y := by
  apply s.δ_eq (x := cu ℓ z y)
  refine ⟨_, y.2.1.comp (· • v), ?_, ?_⟩
  · ext; simp [hv]
  · ext; simp only [d_apply,comp_apply,z2m_apply,cu_val,map_smul,hz,smul_sub,asHom_add,add_smul]
    abel

lemma extend {v} (hv : π v = 1) {z : Z ℓ} (hz : ∀ g, i (z.val g) = μ g v - v)
    {f : ℓ ⟶ 𝟙} (hf : zm f z = 0) :
    f ∈ (pre 𝟙 i).range := by
  obtain ⟨r,hr⟩ := i.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr s.inj)
  let a := f.toLinearMap ∘ₗ r
  have ha (x) : a (i x) = f x := congrArg f (DFunLike.congr_fun hr x)
  refine ⟨⟨a,fun g => LinearMap.ext fun m => ?_⟩, DFunLike.ext _ _ ha⟩
  have e : a (μ g v) = a v := by
    rw [← sub_eq_zero, ← map_sub, ← hz, ha]
    exact congrFun (congrArg Subtype.val hf) g
  obtain ⟨x,hx⟩ := (s.exact (m - π m • v)).mp (by simp [hv])
  change a (μ g m) = a m
  rw [← eq_sub_iff_add_eq.mp hx,map_add (μ g),map_add,map_add,← act,ha,ha,act,map_smul (μ g),
    map_smul,map_smul,e]
  rfl

end SES

lemma hm_cup (f : ℓ ⟶ μ) (z) (y) :
    hm f (cup ℓ z y) = cup μ (zm f z) y := by
  change cls μ (z2m f (cu ℓ z y)) = cls μ (cu μ (zm f z) y)
  congr 1
  ext
  simp [z2m_apply,cu_val,zm_apply]

variable [IsTopologicalGroup G] (b : Base p G)

lemma deficit [Finite L] [Finite M] (ht : b.T = 𝟙)
    {i : ℓ ⟶ μ} {π : μ ⟶ 𝟙} (s : SES i π) :
    finrank k (ℓ ⟶ 𝟙) + 1 ≤ finrank k (μ ⟶ 𝟙) + finrank k s.δ.range := by
  obtain ⟨a,ha⟩ := b.pair ht
  obtain ⟨v,hv,z,hz⟩ := s.movement
  have : Finite (Z 𝟙) := ht ▸ inferInstanceAs (Finite (Z b.T))
  let d : (ℓ ⟶ 𝟙) →ₗ[k] (s.δ.range →ₗ[k] k) := {
    toFun := fun f => a ∘ₗ hm f ∘ₗ s.δ.range.subtype
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  have sub : d.ker ≤ (pre 𝟙 i).range := by
    intro f hf
    refine s.extend hv hz (ha _ fun y => ?_)
    rw [← hm_cup, ← s.δ_cup hv hz]
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hf) (s.δ.rangeRestrict y)
  have h := d.range.finrank_le
  rw [Module.finrank_linearMap, Module.finrank_self, mul_one] at h
  have := Submodule.finrank_mono sub
  rw [← d.finrank_range_add_finrank_ker, ← rank_exact (s.exact_pre 𝟙),
    LinearMap.finrank_range_of_inj (inj_pre 𝟙 s.surj), hom_self_line]
  omega

variable {S : Subgroup G}

omit [TopologicalSpace G] [IsTopologicalGroup G] in
lemma unipotent_quot [Finite M] [Nontrivial M] [S.Normal]
    (hg : IsPGroup p (G ⧸ S)) (h : S ≤ μ.ker) : ∃ π : μ ⟶ 𝟙, Surjective π := by
  let ρ : Representation k (G ⧸ S) M := QuotientGroup.lift S μ h
  let : MulAction (G ⧸ S) (M →ₗ[k] k) := {
    smul := fun g => ρ.dual g
    one_smul := fun f => show ρ.dual 1 f = f by rw [map_one]; rfl
    mul_smul := fun g l f => show ρ.dual (g*l) f = _ by rw [map_mul]; rfl }
  have : Finite (M →ₗ[k] k) := .of_injective _ DFunLike.coe_injective
  let := Fintype.ofFinite (M →ₗ[k] k)
  have hd : p ∣ Nat.card (M →ₗ[k] k) := by
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := k), ZMod.card,
      Module.finrank_linearMap, Module.finrank_self, mul_one]
    exact dvd_pow_self _ finrank_pos.ne'
  obtain ⟨f,hf,hne⟩ := hg.exists_fixed_point_of_prime_dvd_card_of_fixed_point _ hd
    (a := 0) (fun g => map_zero (ρ.dual g))
  refine ⟨⟨f,fun g => LinearMap.ext fun x => ?_⟩, LinearMap.surjective_of_ne_zero hne.symm⟩
  have he : ρ.dual (↑g)⁻¹ f = f := hf _
  rw [dual_apply,inv_inv] at he
  exact DFunLike.congr_fun he x

omit [TopologicalSpace G] [IsTopologicalGroup G] in
lemma ker_inj {i : ℓ ⟶ μ} (hi : Injective i) : μ.ker ≤ ℓ.ker := by
  intro g hg
  rw [MonoidHom.mem_ker] at *
  exact LinearMap.ext fun _ => hi (by rw [act,hg]; rfl)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
lemma ker_surj {i : ℓ ⟶ μ} (hi : Surjective i) : ℓ.ker ≤ μ.ker := by
  intro g hg
  rw [MonoidHom.mem_ker] at *
  refine LinearMap.ext fun x => ?_
  obtain ⟨x,rfl⟩ := hi x
  rw [← act,hg]
  rfl

lemma unipotent [Finite M] [S.Normal] (ht : b.T = 𝟙) (hg : IsPGroup p (G ⧸ S))
    (lc : IsLocallyConstant μ) (h : S ≤ μ.ker) :
    Finite (Z μ) ∧ finrank k (Z μ) ≤ (b.deg + 1) * finrank k M + finrank k (μ ⟶ 𝟙) := by
  induction n : finrank k M using Nat.strong_induction_on generalizing M with
  | h n ih =>
    cases subsingleton_or_nontrivial M
    · exact ⟨inferInstance, by rw [finrank_zero_of_subsingleton]; omega⟩
    obtain ⟨π,hp⟩ := unipotent_quot hg h
    have s := ker_seq lc hp
    have d := s.dim
    rw [Module.finrank_self,n] at d
    obtain ⟨fz,hz⟩ := ih _ (by omega) s.left (h.trans (ker_inj s.inj)) rfl
    have : Finite (Z 𝟙) := ht ▸ inferInstanceAs (Finite (Z b.T))
    have z := b.dim_Z
    rw [ht] at z
    have : Finite (Z μ) := finite_mid s.exact_z
    refine ⟨this, ?_⟩
    rw [d,mul_add,mul_one]
    have := deficit b ht s
    have := s.dim_z
    omega

scoped instance (V : Type) [AddCommGroup V] [Module k V] [Finite V] (A : Submodule k V) :
    Finite (V ⧸ A) := .of_surjective _ A.mkQ_surjective

lemma bound_split [S.Normal] (ht : b.T = 𝟙) (hg : IsPGroup p (G ⧸ S))
    (ho : IsOpen (S : Set G)) {x y : H b.T} (hne : x ≠ 0)
    (hx : rh b.T S x = 0) (hy : rh b.T S y = 0) :
    ∃ a : k, a • x = y := by
  have := b.compact
  have := S.quotient_finite_of_isOpen ho
  let := Fintype.ofFinite (G ⧸ S)
  let o := coset S ho
  have s := cok_seq (o.lc_permute b.lc_T) o.inj_diag
  have ker : S ≤ (permute b.T (G ⧸ S)).ker := by
    rw [ht]
    intro g h
    rw [MonoidHom.mem_ker]
    ext f z
    change f ((↑(g⁻¹) : G ⧸ S) * z) = f z
    rw [(QuotientGroup.eq_one_iff _).mpr (S.inv_mem h),one_mul]
  obtain ⟨fz,dz⟩ := unipotent b ht hg s.right (ker.trans (ker_surj s.surj))
  have hom := LinearMap.finrank_le_finrank_of_injective (inj_pre b.T s.surj)
  rw [o.hom_permute,hom_self_line] at hom
  rw [← ht] at dz
  have : Finite (Z (rest b.T S)) := inferInstanceAs (Finite (Z (b.sub S ho).T))
  obtain ⟨_,eq⟩ := o.one b.lc_T
  have dm : finrank k (G ⧸ S → k) = S.index := by
    rw [finrank_pi, o.index,Nat.card_eq_fintype_card]
  rw [show rest b.T S = (b.sub S ho).T from rfl, (b.sub S ho).dim_Z,
    Base.deg_sub,dm, Module.finrank_self] at eq
  have d := s.dim
  rw [dm, Module.finrank_self] at d
  have bound : finrank k s.δ.range ≤ 1 := by
    rw [d, add_mul, one_mul, mul_comm _ b.deg] at eq
    rw [add_mul, one_mul] at dz
    have j := s.dim_z
    rw [b.dim_Z] at j
    omega
  have mem {w} (h : rh b.T S w = 0) : w ∈ s.δ.range :=
    (s.exact_δh w).mp (o.inj_sh (by rw [o.sh_diag,h,map_zero]))
  let u : s.δ.range := ⟨x,mem hx⟩
  have hu : u ≠ 0 := fun e => hne (congrArg Subtype.val e)
  have top := (finrank_eq_one_iff_of_nonzero u hu).mp
    (bound.antisymm (finrank_pos_iff_exists_ne_zero.mpr ⟨_,hu⟩))
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
    (show (⟨y,mem hy⟩ : s.δ.range) ∈ k ∙ u by rw [top]; trivial)
  exact ⟨a,congrArg Subtype.val ha⟩

omit [IsTopologicalGroup G] in
include b in
lemma open_normal {U : Set G} (h : U ∈ 𝓝 1) :
    ∃ S : Subgroup G, S.Normal ∧ IsOpen (S : Set G) ∧ (S : Set G) ⊆ U := by
  obtain ⟨V,hv,ho,h1⟩ := mem_nhds_iff.mp h
  obtain ⟨S,hS⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (b.op.isOpenMap _ ho) ⟨1,h1,map_one _⟩
  refine ⟨S.toSubgroup.comap b.σ, inferInstance, S.isOpen.preimage b.op.continuous, ?_⟩
  intro g hg
  obtain ⟨z,hz,e⟩ := hS (show b.σ g ∈ S from hg)
  exact b.op.injective e ▸ hv hz

lemma bound_normal [S.Normal] (ho : IsOpen (S : Set G)) (ht : S ≤ b.T.ker)
    {x y : H b.T} (hne : x ≠ 0)
    (hx : rh b.T S x = 0) (hy : rh b.T S y = 0) :
    ∃ a : k, a • x = y := by
  have := b.compact
  have := S.quotient_finite_of_isOpen ho
  let P : Sylow p (G ⧸ S) := default
  let q := QuotientGroup.mk' S
  let R := P.1.comap q
  have le : S ≤ R := fun g hg => show q g ∈ P.1 by
    rw [show q g = 1 from (QuotientGroup.eq_one_iff _).mpr hg]
    exact P.1.one_mem
  have op := Subgroup.isOpen_mono le ho
  have := R.quotient_finite_of_isOpen op
  have inj : Injective (rh b.T R) := (coset R op).inj_rh_index (by
    rw [ne_eq,CharP.cast_eq_zero_iff k p, Subgroup.index_comap_of_surjective _
      (show Surjective q from QuotientGroup.mk_surjective)]
    exact P.not_dvd_index)
  let A := S.subgroupOf R
  have hp : IsPGroup p (R ⧸ A) := by
    rintro z
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨n,hn⟩ := P.isPGroup' ⟨q g,g.2⟩
    refine ⟨n, (QuotientGroup.eq_one_iff (g ^ p^n)).mpr
      ((QuotientGroup.eq_one_iff (N := S) (g.val ^ p^n)).mp ?_)⟩
    change q _ = _
    rw [map_pow]
    exact congrArg Subtype.val hn
  have hA : A ≤ (b.sub R op).T.ker := fun g hg => ht (show g.val ∈ S from hg)
  obtain ⟨f,hf⟩ := unipotent_quot hp hA
  obtain ⟨u,hu⟩ := hf 1
  have tv := eq_line (show f ≠ 0 from fun e => one_ne_zero (hu.symm.trans (DFunLike.congr_fun e u)))
  have tower {w} (e : rh b.T S w = 0) :
      rh (b.sub R op).T A (rh b.T R w) = 0 := by
    obtain ⟨z,rfl⟩ := cls_surjective w
    rw [rh_cls,cls_eq_zero] at e
    obtain ⟨c,hc,d⟩ := e
    change rh (rest b.T R) A _ = 0
    rw [rh_cls,rh_cls,cls_eq_zero]
    let a := fun g : A => (⟨g.1,g.2⟩ : S)
    have ca : Continuous a := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact ⟨_, hc.comp_continuous ca, funext₂ fun g j => congrFun (congrFun d (a g)) (a j)⟩
  have nx : rh b.T R x ≠ 0 := (map_ne_zero_iff _ inj).mpr hne
  obtain ⟨a,ha⟩ := bound_split (b.sub R op) tv hp (ho.preimage continuous_subtype_val) nx
    (tower hx) (tower hy)
  exact ⟨a,inj (by rw [map_smul]; exact ha)⟩

omit [IsTopologicalGroup G] in
lemma op_ker (lc : IsLocallyConstant μ) : IsOpen (μ.ker : Set G) := lc {1}

lemma bound {x y : H b.T} (hne : x ≠ 0) : ∃ a : k, a • x = y := by
  obtain ⟨z,rfl⟩ := cls_surjective x
  obtain ⟨w,rfl⟩ := cls_surjective y
  have hz := (IsLocallyConstant.iff_eventually_eq _).mp z.2.1 (1,1)
  have hw := (IsLocallyConstant.iff_eventually_eq _).mp w.2.1 (1,1)
  have e := hz.and hw
  rw [nhds_prod_eq] at e
  obtain ⟨u,hu,v,hv,h⟩ := mem_prod_iff.mp e
  obtain ⟨S,n,op,sub⟩ := open_normal b (inter_mem (inter_mem hu hv)
    ((op_ker b.lc_T).mem_nhds b.T.ker.one_mem))
  have kill (c : Z2 b.T) (hc : ∀ g l : S, c.val g l = c.val 1 1) :
      rh b.T S (cls b.T c) = 0 := by
    rw [rh_cls,cls_eq_zero]
    refine ⟨_, .const (c.val 1 1), funext₂ fun g l => ?_⟩
    rw [d_apply]
    change b.T g _ - _ + _ = c.val g l
    rw [hc, MonoidHom.mem_ker.mp (sub g.2).2]
    simp
  exact bound_normal b op (fun _ ha => (sub ha).2) hne
    (kill z fun g l => (h (a := (g,l)) ⟨(sub g.2).1.1,(sub l.2).1.2⟩).1)
    (kill w fun g l => (h (a := (g,l)) ⟨(sub g.2).1.1,(sub l.2).1.2⟩).2)

open Arith.Local Multiplicative

omit [IsTopologicalGroup G] in
include b in
lemma add_char : Nontrivial (Z 𝟙) := by
  have := b.compact
  let q : Nat.Primes := ⟨p,Fact.out⟩
  let f (g : G) : ℚ_[p] := (ZHat.proj q (absDegree p (b.σ g)).toAdd : ℤ_[p])
  have add (g h) : f (g*h) = f g + f h := by
    simp only [f,map_mul,toAdd_mul,map_add,PadicInt.coe_add]
  have cont : Continuous f := continuous_subtype_val.comp ((ZHat.continuous_proj q).comp
    ((continuous_absDegree p).comp b.op.continuous))
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cont.norm.continuousOn
  have pos : 0 < ‖f x‖ := by
    obtain ⟨g,hg⟩ := absDegree_surjective p (ofAdd 1)
    have := b.σ.range.quotient_finite_of_isOpen b.op.isOpen_range
    obtain ⟨n,hn,-,t,ht⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (show b.σ.range.index ≠ 0 from Nat.card_pos.ne') g
    refine lt_of_lt_of_le ?_ (hx (Set.mem_univ t))
    change 0 < ‖f t‖
    simp only [f,ht,map_pow,hg,toAdd_pow,toAdd_ofAdd,nsmul_one,map_natCast,PadicInt.coe_natCast]
    exact norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hn.ne')
  let a (g) : ℤ_[p] := ⟨f g / f x, by rw [norm_div,div_le_one pos]; exact hx (Set.mem_univ g)⟩
  have ax : a x = 1 := Subtype.ext (div_self (norm_pos_iff.mp pos))
  have ca : Continuous a := (cont.div_const _).subtype_mk _
  let z := fun g => PadicInt.toZMod (a g)
  have hz : z ∈ Z 𝟙 := by
    refine ⟨(lc_toZMod p).comp_continuous ca, fun g h => ?_⟩
    have e : a (g*h) = a g + a h := Subtype.ext (by
      change f _ / _ = _; rw [add,add_div]; rfl)
    unfold z
    rw [e,map_add,add_comm]
    rfl
  exact ⟨⟨⟨z,hz⟩,0,fun e => one_ne_zero (α := k) (by
    have zx : z x = 0 := congrFun (congrArg Subtype.val e) x
    simp [z,ax] at zx)⟩⟩

lemma H_line : Nonempty (k ≃ₗ[k] H b.T) := by
  have := add_char b
  obtain ⟨y,hy⟩ := exists_ne (0 : Z 𝟙)
  obtain ⟨x,hx⟩ := b.cup_ne hy
  let f := LinearMap.toSpanSingleton k (H b.T) (cup b.T x y)
  have inj : Injective f := (injective_iff_map_eq_zero _).mpr fun a e =>
    (smul_eq_zero.mp (show a • cup b.T x y = 0 from e)).resolve_right hx
  exact ⟨LinearEquiv.ofBijective f ⟨inj,fun _ => bound b hx⟩⟩

instance : Finite (H b.T) := .of_surjective _ (H_line b).some.surjective

lemma dimH_T : finrank k (H b.T) = 1 := by
  rw [← (H_line b).some.finrank_eq, Module.finrank_self]

lemma D_T : D b.deg b.T = 0 := by
  rw [D,b.dim_Z,dimH_T,Module.finrank_self]; push_cast; ring

variable [Finite M]

/-- Upper-duality bound for the trivial case when the twist is trivial. -/
lemma flat (ht : ∀ g, b.T g = 1) (lc : IsLocallyConstant μ) (h : ∀ g, μ g = 1) :
    Both μ ∧ finrank k (H μ) ≤ finrank k (μ ⟶ b.T) := by
  have hm : finrank k (μ ⟶ b.T) = finrank k M := by
    have sur : Surjective (forget (ℓ := μ) (μ := b.T)) := fun f =>
      ⟨⟨f, fun g => by rw [h,ht]; rfl⟩, rfl⟩
    rw [(LinearEquiv.ofBijective _ ⟨inj_forget,sur⟩).finrank_eq, Module.finrank_linearMap,
      Module.finrank_self,mul_one]
  rw [hm]
  clear hm
  induction n : finrank k M using Nat.strong_induction_on generalizing M with
  | h n ih =>
    cases subsingleton_or_nontrivial M
    · have : Subsingleton (H μ) := cls_surjective.subsingleton
      exact ⟨both_zero.1, by rw [finrank_zero_of_subsingleton]; omega⟩
    obtain ⟨x,hx⟩ := exists_ne (0 : M)
    obtain ⟨f,hf⟩ := Projective.exists_dual_ne_zero k hx
    let π : μ ⟶ b.T := ⟨f, fun g => by rw [h,ht]; rfl⟩
    have s := ker_seq lc (show Surjective π from LinearMap.surjective_of_ne_zero
      (show f ≠ 0 from fun e => hf (by rw [e]; rfl)))
    have d := s.dim
    rw [n,Module.finrank_self] at d
    obtain ⟨fin,le⟩ := ih _ (by omega) s.left
      (fun g => MonoidHom.mem_ker.mp (ker_inj s.inj (MonoidHom.mem_ker.mpr (h g)))) rfl
    have fin' := s.finite fin ⟨inferInstance,inferInstance⟩
    refine ⟨fin', ?_⟩
    have := fin'.2
    have := fin.2
    rw [d, ← rank_exact s.exact_h]
    exact add_le_add ((hm _).finrank_range_le.trans le)
      ((hm π).range.finrank_le.trans (dimH_T b).le)

lemma cover (lc : IsLocallyConstant μ) :
    ∃ (X : Type) (_ : MulAction G X) (_ : Fintype X),
      IsLocallyConstant (permute μ X) ∧ Injective (diag μ X) ∧ Surjective (aug μ X) ∧
      Both (permute μ X) ∧ finrank k (H (permute μ X)) ≤ finrank k (permute μ X ⟶ b.T) := by
  let S := μ.ker ⊓ b.T.ker
  have ho : IsOpen (S : Set G) := (op_ker lc).inter (op_ker b.lc_T)
  have := b.compact
  have := S.quotient_finite_of_isOpen ho
  let := Fintype.ofFinite (G ⧸ S)
  let o := coset S ho
  obtain ⟨fin,d⟩ := flat (b.sub S ho) (μ := rest μ S)
    (fun g => g.2.2) (lc.comp_continuous continuous_subtype_val) (fun g => g.2.1)
  refine ⟨G ⧸ S,inferInstance,inferInstance,o.lc_permute lc,o.inj_diag,o.surj_aug,
    o.both lc fin,?_⟩
  rw [(o.shEquiv μ).finrank_eq,o.hom_permute]
  exact d

include b

lemma finiteZ (lc : IsLocallyConstant μ) : Finite (Z μ) := by
  obtain ⟨X,_,_,-,inj,-,⟨_,_⟩,-⟩ := cover b lc
  exact .of_injective _ (inj_zm inj)

lemma finiteH (lc : IsLocallyConstant μ) : Finite (H μ) := by
  obtain ⟨X,_,_,lc',inj,-,⟨_,_⟩,-⟩ := cover b lc
  have s := cok_seq lc' inj
  have := finiteZ b s.right
  exact finite_mid s.exact_δh

lemma both (lc : IsLocallyConstant μ) : Both μ := ⟨finiteZ b lc,finiteH b lc⟩

end OAI.NumberTheory.Transcendence.Modularity.Def.LocalEP
