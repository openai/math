module

public import OAI.NumberTheory.Transcendence.Modularity.Def.LocalLES

/-!
# Shapiro lemma for finite orbits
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
  {M : Type} [AddCommGroup M] [Module k M]
  {μ : Representation k G M}

variable {S : Subgroup G} {X : Type} [MulAction G X]

structure Orbit (S : Subgroup G) (X : Type) [MulAction G X] where
  pt : X
  mem (g : G) : g ∈ S ↔ g • pt = pt
  trans (x : X) : ∃ g : G, g • pt = x
  op : IsOpen (S : Set G)

def coset (S : Subgroup G) (h : IsOpen (S : Set G)) : Orbit S (G ⧸ S) where
  pt := (1 : G)
  mem g := by
    change g ∈ S ↔ ((g * 1 : G) : G ⧸ S) = (1 : G)
    rw [mul_one, eq_comm, QuotientGroup.eq, inv_one, one_mul]
  trans x := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨g, congrArg _ (mul_one g)⟩
  op := h

lemma lc_pi {Y Z : Type} [TopologicalSpace Y] [Finite X] {f : Y → X → Z}
    (h : ∀ x, IsLocallyConstant fun y => f y x) :
    IsLocallyConstant f := by
  simp_rw [IsLocallyConstant.iff_eventually_eq] at *
  simp_rw [funext_iff, eventually_all]
  exact fun y x => h x y

namespace Orbit

variable (o : Orbit S X)

include o in
lemma index : S.index = Nat.card X := by
  have h : S = MulAction.stabilizer G o.pt := Subgroup.ext o.mem
  have t : MulAction.orbit G o.pt = Set.univ := Set.eq_univ_of_forall o.trans
  conv_lhs => rw [h, MulAction.index_stabilizer,t,Set.ncard_univ]

open Classical in
def t (x) := if x = o.pt then 1 else (o.trans x).choose

lemma t_pt : o.t o.pt = 1 := ite_eq_left rfl

lemma t_act (x) : o.t x • o.pt = x := by
  unfold t
  split
  · subst x; exact one_smul ..
  · exact (o.trans x).choose_spec

lemma stable (s : S) : (s.val)⁻¹ • o.pt = o.pt := (o.mem _).mp (S.inv_mem s.2)

def r (g : G) (x : X) : S :=
  ⟨(o.t x)⁻¹ * g * o.t (g⁻¹ • x), by
    rw [o.mem,mul_smul,t_act,mul_smul,smul_inv_smul,inv_smul_eq_iff,t_act]⟩

lemma move (g) (x) : o.t x * (o.r g x).val = g * o.t (g⁻¹ • x) := by
  simp [r,mul_assoc]

lemma r_mul (g h) (x) : o.r (g*h) x = o.r g x * o.r h (g⁻¹ • x) := by
  apply Subtype.ext
  simp [r,mul_assoc,mul_smul]

lemma r_pt (s : S) : o.r s.val o.pt = s := by
  apply Subtype.ext
  simp [r,t_pt,o.stable]

lemma inv_t (x) : (o.t x)⁻¹ • x = o.pt := inv_smul_eq_iff.mpr (o.t_act x).symm

lemma r_t (x) : o.r (o.t x) x = 1 := by
  apply Subtype.ext
  simp [r,o.inv_t,t_pt]

variable [IsTopologicalGroup G]

include o in
lemma lc_inv (x : X) : IsLocallyConstant fun g : G => g⁻¹ • x := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hc : Continuous fun h : G => ((g⁻¹ * o.t x)⁻¹ * (h⁻¹ * o.t x)) := by fun_prop
  filter_upwards [hc.continuousAt (x := g) (o.op.mem_nhds (by
    simp))] with h hh
  change (_⁻¹ * _ ∈ S) at hh
  rw [o.mem,mul_smul,inv_smul_eq_iff,mul_smul,t_act,mul_smul,t_act] at hh
  exact hh

lemma cont_r (x : X) : Continuous fun g => o.r g x :=
  Continuous.subtype_mk ((continuous_const.mul continuous_id').mul
    ((o.lc_inv x).comp o.t).continuous) _

lemma cont_r₂ (x : X) :
    Continuous fun gh : G × G => o.r gh.2 (gh.1⁻¹ • x) := by
  have eq (g h) : o.r h (g⁻¹ • x) = (o.r g x)⁻¹ * o.r (g*h) x := by
    rw [r_mul,inv_mul_cancel_left]
  simp_rw [eq]
  exact ((o.cont_r x).comp continuous_fst).inv.mul ((o.cont_r x).comp continuous_mul)

end Orbit

section RepData

omit [TopologicalSpace G]

/-- Tensor with a permutation module. -/
def permute (μ : Rep M) (X : Type) [MulAction G X] : Rep (X → M) where
  toFun g := {
    toFun := fun f x => μ g (f (g⁻¹ • x))
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  map_one' := by ext; simp
  map_mul' := by intros; ext; simp [mul_smul]

lemma permute_apply (μ : Rep M) (g) (f : X → M) (x) :
    permute μ X g f x = μ g (f (g⁻¹ • x)) := rfl

def diag (μ : Rep M) (X : Type) [MulAction G X] : μ ⟶ permute μ X :=
  ⟨LinearMap.pi (fun _ => LinearMap.id), fun _ => rfl⟩

def aug (μ : Rep M) (X : Type) [MulAction G X] [Fintype X] : permute μ X ⟶ μ where
  toFun f := ∑ x, f x
  map_add' := by simp [Finset.sum_add_distrib]
  map_smul' := by simp [Finset.smul_sum]
  isIntertwining' := by
    intro g
    refine LinearMap.ext fun f => ?_
    change (∑ x, μ g (f (g⁻¹ • x))) = μ g (∑ x, f x)
    rw [map_sum]
    exact _root_.Equiv.sum_comp (MulAction.toPerm (g⁻¹)) (μ g ∘ f)

abbrev rest (μ : Rep M) (S : Subgroup G) := μ.comp S.subtype

end RepData

namespace Orbit

variable (o : Orbit S X)

include o in
lemma inj_diag : Injective (diag μ X) := by
  intro x y e
  exact congrFun e o.pt

include o in
lemma surj_aug [Fintype X] : Surjective (aug μ X) := by
  classical
  intro x
  exact ⟨Pi.single o.pt x, show (∑ y, Pi.single o.pt x y) = x by simp [Pi.single_apply]⟩

variable [Finite X] [IsTopologicalGroup G]

include o in
lemma lc_permute (h : IsLocallyConstant μ) : IsLocallyConstant (permute μ X) := by
  have j := lc_pi (f := fun g x => g⁻¹ • x) o.lc_inv
  rw [IsLocallyConstant.iff_eventually_eq] at *
  intro g
  filter_upwards [h g, j g] with l hl e
  exact LinearMap.ext fun _ => funext fun x => by rw [permute_apply,permute_apply,hl,congrFun e x]

section DegreeOne

/-- Lift and adjust by a coboundary. -/
def form (y : Z (rest μ S)) (F : X → M) (g) (x) :=
  μ (o.t x) (y.val (o.r g x)) + F x - μ g (F (g⁻¹ • x))

omit [Finite X] [IsTopologicalGroup G] in
lemma transport (g) (x) (m : M) :
    μ (o.t x) (rest μ S (o.r g x) m) = μ g (μ (o.t (g⁻¹ • x)) m) := by
  change μ _ (μ (_ : S).val m) = _
  rw [← Module.End.mul_apply, ← map_mul,move,map_mul,Module.End.mul_apply]

lemma form_mem (h : IsLocallyConstant μ) (y : Z (rest μ S)) (F : X → M) :
    o.form y F ∈ Z (permute μ X) := by
  constructor
  · exact lc_pi fun x =>
      (((y.2.1.comp_continuous (o.cont_r x)).comp (μ (o.t x))).add (.const _)).sub
      (h.comp₂ (o.lc_inv x) (fun a u => a (F u)))
  · intro g l
    ext x
    rw [Pi.add_apply,permute_apply]
    simp only [form,r_mul,y.2.2,mul_inv_rev,mul_smul,map_mul,Module.End.mul_apply,map_add,map_sub,
      transport]
    abel

def expand (h : IsLocallyConstant μ) :
    Z (rest μ S) × (X → M) →ₗ[k] Z (permute μ X) × M where
  toFun v := (⟨_, o.form_mem h v.1 v.2⟩, v.2 o.pt)
  map_add' v w := by
    refine Prod.ext (Subtype.ext (funext₂ fun g x => ?_)) rfl
    simp [form]
    abel
  map_smul' a v := by
    refine Prod.ext (Subtype.ext (funext₂ fun g x => ?_)) rfl
    simp [form,smul_sub]

lemma inj_expand (h : IsLocallyConstant μ) : Injective (o.expand h) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨y,F⟩ e
  have hp : F o.pt = 0 := congrArg Prod.snd e
  have he (g x) : o.form y F g x = 0 :=
    congrArg (fun v => v.1.val g x) e
  have hy : y = 0 := Subtype.ext (funext fun s => by
    simpa [form,t_pt,r_pt,hp,o.stable] using he s.val o.pt)
  exact Prod.ext hy (funext fun x => by simpa [form,hy,o.inv_t,hp] using he (o.t x) x)

lemma surj_expand (h : IsLocallyConstant μ) : Surjective (o.expand h) := by
  rintro ⟨z,m⟩
  let y : S → M := fun s => z.val s o.pt + μ s m - m
  have hy : y ∈ Z (rest μ S) := by
    constructor
    · exact ((((z.2.1.comp (· o.pt)).add (h.comp (· m))).sub (.const _))).comp_continuous
        continuous_subtype_val
    · intro s u
      change _ = μ s (y u) + y s
      simp [y,z.2.2,permute_apply,o.stable]
      abel
  let F := fun x => z.val (o.t x) x + μ (o.t x) m
  have z1 : z.val 1 = 0 := by simpa using z.2.2 1 1
  refine ⟨(⟨y,hy⟩, F), Prod.ext (Subtype.ext (funext₂ fun g x => ?_))
    (show F o.pt = m by simp [F,t_pt,z1])⟩
  change μ (o.t x) (y (o.r g x)) + F x - μ g (F (g⁻¹ • x)) = _
  have e := congrArg (fun a => z.val a x) (o.move g x)
  simp only [z.2.2,Pi.add_apply,permute_apply,o.inv_t] at e
  unfold y F
  rw [map_sub,map_add,map_add (μ g), ← Module.End.mul_apply (μ (o.t x)) (μ (o.r g x)),
    ← map_mul,move,map_mul,Module.End.mul_apply]
  rw [← eq_sub_iff_add_eq] at e
  rw [e]
  abel

include o in
lemma one [Finite M] [Finite (Z (rest μ S))] (h : IsLocallyConstant μ) :
    Finite (Z (permute μ X)) ∧
    finrank k (Z (permute μ X)) + finrank k M =
      finrank k (Z (rest μ S)) + finrank k (X → M) := by
  let e := LinearEquiv.ofBijective (o.expand h) ⟨o.inj_expand h, o.surj_expand h⟩
  have : Finite (Z (permute μ X)) := .of_surjective (Prod.fst ∘ e)
    (fun z => ⟨e.symm (z,0), by simp⟩)
  exact ⟨this, by simpa [finrank_prod] using e.finrank_eq.symm⟩

end DegreeOne

end Orbit

def rz (μ : Rep M) (S : Subgroup G) : Z2 μ →ₗ[k] Z2 (rest μ S) where
  toFun z := ⟨fun s u => z.val s u, z.2.1.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)),
    fun _ _ _ => z.2.2 ..⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rh (μ : Rep M) (S : Subgroup G) : H μ →ₗ[k] H (rest μ S) :=
  (B2 μ).mapQ _ (rz μ S) (by
    rintro z ⟨b,hb,h⟩
    exact ⟨_, hb.comp_continuous continuous_subtype_val,
      funext₂ fun s u => congrFun (congrFun h s.val) u.val⟩)

lemma rh_cls (S : Subgroup G) (z : Z2 μ) :
    rh μ S (cls μ z) = cls (rest μ S) (rz μ S z) := rfl

namespace Orbit

variable (o : Orbit S X)

def evalPt (μ : Rep M) : rest (permute μ X) S ⟶ rest μ S :=
  ⟨LinearMap.proj o.pt, fun s => LinearMap.ext fun f =>
    show μ s (f ((s.val)⁻¹ • o.pt)) = μ s (f o.pt) by rw [o.stable]⟩

def shz (μ : Rep M) := (z2m (o.evalPt μ)).comp (rz _ S)

def sh (μ : Rep M) := (hm (o.evalPt μ)).comp (rh _ S)

lemma shz_apply (z : Z2 (permute μ X)) (s u) :
    (o.shz μ z).val s u = z.val s u o.pt := rfl

lemma sh_cls (z : Z2 (permute μ X)) :
    o.sh μ (cls (permute μ X) z) = cls (rest μ S) (o.shz μ z) := rfl

lemma sh_diag (v : H μ) : o.sh μ (hm (diag μ X) v) = rh μ S v := by
  obtain ⟨v,rfl⟩ := cls_surjective v
  rfl

def lift2 (μ : Rep M) (z : S → S → M) (g h : G) (x : X) :=
  μ (o.t x) (z (o.r g x) (o.r h (g⁻¹ • x)))


def J (c : Z2 (permute μ X)) (g : G) (x : X) :=
  c.val (o.t x) (o.r g x) x - c.val g (o.t (g⁻¹ • x)) x

lemma homotopy (c : Z2 (permute μ X)) :
    o.lift2 μ (o.shz μ c).val = c.val + d (permute μ X) (o.J c) := by
  ext g h x
  simp only [lift2,shz_apply,d_apply,J,Pi.add_apply,Pi.sub_apply,permute_apply,r_mul,mul_inv_rev,
    mul_smul,map_sub,Subgroup.coe_mul]
  have cc (a b d : G) := congrFun (c.2.2 a b d) x
  simp only [Pi.add_apply,permute_apply] at cc
  have e := cc (o.t x) (o.r g x) (o.r h (g⁻¹ • x))
  rw [o.inv_t,o.move,← eq_sub_iff_add_eq] at e
  have f := cc g (o.t (g⁻¹ • x)) (o.r h (g⁻¹ • x))
  rw [o.move,eq_comm,← eq_sub_iff_add_eq] at f
  have j := cc g h (o.t (h⁻¹ • g⁻¹ • x))
  rw [add_comm,← eq_sub_iff_add_eq] at j
  rw [e,f,j]
  abel

variable [Finite X] [IsTopologicalGroup G]

lemma lc_J (c : Z2 (permute μ X)) : IsLocallyConstant (o.J c) :=
  lc_pi fun x =>
    ((c.2.1.comp (· x)).comp_continuous (continuous_const.prodMk
      (continuous_subtype_val.comp (o.cont_r x)))).sub
    ((c.2.1.comp (· x)).comp_continuous (continuous_id'.prodMk
      (((o.lc_inv x).comp o.t).continuous)))

lemma inj_sh : Injective (o.sh μ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a
  obtain ⟨c,rfl⟩ := cls_surjective a
  rw [sh_cls,cls_eq_zero,cls_eq_zero]
  rintro ⟨b,hb,h⟩
  let t := fun g x => μ (o.t x) (b (o.r g x))
  have ht : IsLocallyConstant t :=
    lc_pi fun x => (hb.comp_continuous (o.cont_r x)).comp _
  refine ⟨t - o.J c, ht.sub (o.lc_J c), ?_⟩
  rw [map_sub,sub_eq_iff_eq_add, ← o.homotopy, ← h]
  ext
  simp only [lift2,t,d_apply,r_mul,map_add,map_sub,transport,Pi.add_apply,Pi.sub_apply,permute_apply]

lemma surj_sh : Surjective (o.sh μ) := by
  intro a
  obtain ⟨z,rfl⟩ := cls_surjective a
  have hm : o.lift2 μ z.val ∈ Z2 (permute μ X) := by
    constructor
    · exact lc_pi fun x => (z.2.1.comp_continuous
        (((o.cont_r x).comp continuous_fst).prodMk (o.cont_r₂ x))).comp (μ (o.t x))
    · intros; ext
      simp only [Pi.add_apply,permute_apply,lift2,r_mul,mul_inv_rev,mul_smul]
      rw [← transport, ← map_add, z.2.2, map_add]
  refine ⟨cls (permute μ X) ⟨_,hm⟩, ?_⟩
  rw [sh_cls]
  exact congrArg _ (Subtype.ext (funext₂ fun s u => by simp [shz_apply,lift2,t_pt,r_pt,o.stable]))

def shEquiv (μ : Rep M) : H (permute μ X) ≃ₗ[k] H (rest μ S) :=
  LinearEquiv.ofBijective (o.sh μ) ⟨o.inj_sh,o.surj_sh⟩

include o in
lemma both [Finite M] (h : IsLocallyConstant μ) (j : Both (rest μ S)) :
    Both (permute μ X) := by
  obtain ⟨_,_⟩ := j
  exact ⟨(o.one h).1, .of_injective _ o.inj_sh⟩

include o in
lemma defect [Finite M] [Finite (Z (rest μ S))] (h : IsLocallyConstant μ) (r : ℕ) :
    D r (permute μ X) = D (S.index * r) (rest μ S) := by
  rw [D,D,(o.shEquiv μ).finrank_eq,o.index]
  have := (o.one h).2
  let fx := Fintype.ofFinite X
  have he := congrArg (Nat.cast (R := ℤ)) this
  simp [Module.finrank_pi_fintype,Nat.card_eq_fintype_card] at he ⊢
  linear_combination -he

include o in
lemma inj_rh_index (h : (S.index : k) ≠ 0) : Injective (rh μ S) := by
  let fx := Fintype.ofFinite X
  rw [o.index, Nat.card_eq_fintype_card] at h
  have he : LeftInverse ((Fintype.card X : k)⁻¹ • aug μ X) (diag μ X) := by
    intro x
    change (_ : k)⁻¹ • (∑ _ : X, x) = x
    rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul k,inv_smul_smul₀ h]
  exact fun _ _ e => (hm_inv he).injective (o.inj_sh (by rw [sh_diag,sh_diag,e]))

end Orbit

namespace Orbit

variable {N : Type} [AddCommGroup N] [Module k N]
  {ν : Representation k G N}
  (o : Orbit S X) [DecidableEq X]

omit [TopologicalSpace G] in
lemma single (μ : Rep M) (g : G) (x : X) (m : M) :
    permute μ X g (Pi.single x m) = Pi.single (g • x) (μ g m) := by
  ext y
  simp only [permute_apply,Pi.single_apply,inv_smul_eq_iff]
  split
  · rfl
  · exact map_zero _

def atPt (μ : Rep M) (ν : Rep N) :
    (permute μ X ⟶ ν) →ₗ[k] (rest μ S ⟶ rest ν S) where
  toFun f := ⟨f.toLinearMap ∘ₗ LinearMap.single k (fun _ => M) o.pt, fun s => LinearMap.ext fun m => by
    change f (Pi.single o.pt (μ s m)) = ν s (f (Pi.single o.pt m))
    rw [← act, single, (o.mem _).mp s.2]⟩
  map_add' _ _ := DFunLike.ext _ _ fun _ => rfl
  map_smul' _ _ := DFunLike.ext _ _ fun _ => rfl

lemma atPt_apply (f : permute μ X ⟶ ν) (m) :
    o.atPt μ ν f m = f (Pi.single o.pt m) := rfl

variable [Fintype X]

lemma inj_atPt : Injective (o.atPt μ ν) := by
  intro f g h
  refine DFunLike.ext _ _ fun z => ?_
  rw [← Finset.univ_sum_single z, map_sum,map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have eq := single μ (o.t x) o.pt (μ (o.t x)⁻¹ (z x))
  rw [t_act,self_inv_apply] at eq
  rw [← eq, act,act, ← o.atPt_apply, ← o.atPt_apply,h]

lemma surj_atPt : Surjective (o.atPt μ ν) := by
  intro f
  let a (x : X) := ν (o.t x) ∘ₗ f.toLinearMap ∘ₗ μ (o.t x)⁻¹
  have ha (g x m) : a x (μ g m) = ν g (a (g⁻¹ • x) m) := by
    change ν _ (f (μ (o.t x)⁻¹ (μ g m))) = ν g (ν (o.t (g⁻¹ • x)) (f _))
    rw [← transport, ← act]
    congr 2
    simp [rest,r,self_inv_apply]
  let b : (X → M) →ₗ[k] N := {
    toFun := fun z => ∑ x, a x (z x)
    map_add' := by simp [Finset.sum_add_distrib]
    map_smul' := by simp [Finset.smul_sum] }
  refine ⟨⟨b,fun g => LinearMap.ext fun z => ?_⟩, ?_⟩
  · change (∑ x, a x (μ g (z (g⁻¹ • x)))) = ν g (∑ x, a x (z x))
    simp_rw [ha,map_sum]
    exact _root_.Equiv.sum_comp (MulAction.toPerm g⁻¹) (fun x => ν g (a x (z x)))
  · refine DFunLike.ext _ _ fun m => ?_
    change (∑ x, a x ((Pi.single o.pt m : X → M) x)) = f m
    rw [Finset.sum_eq_single o.pt]
    · simp [a,t_pt]
    · intros; rw [Pi.single_eq_of_ne (by assumption),map_zero]
    · simp

omit [DecidableEq X] [Fintype X] in
include o in
lemma hom_permute [Finite X] :
    finrank k (permute μ X ⟶ ν) = finrank k (rest μ S ⟶ rest ν S) := by
  classical
  let := Fintype.ofFinite X
  exact (LinearEquiv.ofBijective _ ⟨o.inj_atPt,o.surj_atPt⟩).finrank_eq

end Orbit

end OAI.NumberTheory.Transcendence.Modularity.Def.LocalEP
