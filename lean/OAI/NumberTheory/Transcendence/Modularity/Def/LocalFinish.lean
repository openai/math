module

public import OAI.NumberTheory.Transcendence.Modularity.Def.LocalSpec
public import OAI.NumberTheory.Transcendence.Modularity.Def.LocalDuality

/-!
# Local dimensions: conclusions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def.LocalEP

open Representation Module Filter Function
open scoped Topology
open Arith Arith.LocalCoh

open Arith.Local Matrix MatrixGroups IsLocalRing
variable (up : SESUpgrade) (ip : Interpolate)
variable (p : Nat.Primes)
local notation "k" => ZMod p
local notation "G" => GQp p
local notation "Rep" => Representation (ZMod p) (GQp p)
local infix:25 " ⟶ " => IntertwiningMap

variable {A : Type} [CommRing A] [Algebra (ZMod p) A]
variable {M : Type} [AddCommGroup M] [Module (ZMod p) M]

def idBase : Base p G := ⟨MonoidHom.id _, .id⟩

lemma degree_one : (idBase p).deg = 1 := by
  simp [idBase,Base.deg]
  exact top_unique fun g _ => ⟨g,rfl⟩

/-- A functional on the coinvariant quotient is an equivariant map
to the cyclotomic line. -/
def test (μ : Rep M) :
    ((M ⧸ relations p μ) →ₗ[k] k) →ₗ[k] (μ ⟶ (idBase p).T) where
  toFun f := ⟨f.comp (relations p μ).mkQ, fun g => LinearMap.ext fun x => by
    let l := f.comp (relations p μ).mkQ
    change l (μ g x) = (cycRed p g).val • l x
    rw [← map_smul, ← sub_eq_zero, ← map_sub]
    have h : μ g x - (cycRed p g).val • x ∈ relations p μ :=
      Submodule.subset_span ⟨g,x,rfl⟩
    unfold l
    rw [LinearMap.comp_apply, ← f.map_zero]
    exact congrArg f ((Submodule.Quotient.mk_eq_zero _).mpr h)⟩
  map_add' _ _ := DFunLike.ext _ _ fun _ => rfl
  map_smul' _ _ := DFunLike.ext _ _ fun _ => rfl

lemma bij_test (μ : Rep M) : Function.Bijective (test p μ) := by
  constructor
  · intro f g e
    refine LinearMap.ext fun x => ?_
    obtain ⟨x,rfl⟩ := (relations p μ).mkQ_surjective x
    exact DFunLike.congr_fun e x
  · intro l
    have le : relations p μ ≤ l.toLinearMap.ker := Submodule.span_le.mpr (by
      rintro _ ⟨g,x,rfl⟩
      change l _ = 0
      rw [map_sub,map_smul,act,sub_eq_zero]
      rfl)
    exact ⟨Submodule.liftQ _ _ le, DFunLike.ext _ _ fun _ => rfl⟩

include up in
lemma ep_of_zero [Finite M] {μ : Rep M} (lc : IsLocallyConstant μ)
    (h : D (idBase p).deg μ = 0) :
    EP p μ where
  finiteZ := finiteZ (idBase p) lc
  finiteH := finiteH (idBase p) lc
  dimH := by
    rw [top_dim (idBase p) up lc, ← (LinearEquiv.ofBijective _ (bij_test p μ)).finrank_eq,
      Module.finrank_linearMap, Module.finrank_self, mul_one]
  dimZ := by
    rw [D,degree_one] at h
    push_cast at h
    omega

lemma lc_ad {u : GR G A} (hu : IsLocallyConstant u) :
    IsLocallyConstant (ad p u) := by
  rw [IsLocallyConstant.iff_eventually_eq] at *
  intro g
  filter_upwards [hu g] with g' e
  exact LinearMap.ext fun x => Subtype.ext (by rw [ad_apply,ad_apply,e])

variable (hp : p.val ≤ 5)

include up ip hp in
lemma d_res {r : GR G k} (hr : IsLocallyConstant r) :
    D (idBase p).deg (ad p r) = 0 := by
  have e : ad p r = (AdZero p).comp (proj r) :=
    MonoidHom.ext fun _ => LinearMap.ext fun _ => Subtype.ext rfl
  rw [e]
  exact d_ad (idBase p) up ip hp (hr.comp ProjGenLinGroup.mk)

section Inverse

def embedAux : kˣ →* Matrix (Fin 2) (Fin 2) k where
  toFun u := diagonal ![u.val,1]
  map_one' := by rw [← diagonal_one]; congr 1; ext i; fin_cases i <;> rfl
  map_mul' u v := by rw [diagonal_mul_diagonal]; congr 1; ext i; fin_cases i; rfl; simp

def embed : kˣ →* GL (Fin 2) k := (embedAux p).toHomUnits

def diagR : GR G k := (embed p).comp (cycRed p)

def coords : ad p (diagR p) ⟶
    ((trivR k G).prod (idBase p).T).prod (inverseCyclo p) where
  toFun x := ((x.val 1 1, x.val 0 1), x.val 1 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  isIntertwining' := fun g => LinearMap.ext fun x => by
    let u := cycRed p g
    let y := diagonal ![u.val,1] * x.val * diagonal ![u⁻¹.val,1]
    change ((y 1 1,y 0 1),y 1 0) = ((x.val 1 1,u.val * x.val 0 1),u⁻¹.val * x.val 1 0)
    simp only [y,mul_diagonal,diagonal_mul,Matrix.cons_val_zero,Matrix.cons_val_one,
      one_mul,mul_one]
    rw [mul_comm (x.val 1 0)]

lemma coords_bij : Bijective (coords p) := by
  have h : Injective (coords p).toLinearMap := by
    refine (injective_iff_map_eq_zero _).mpr fun x e => ?_
    have h11 : x.val 1 1 = 0 := congrArg (Prod.fst ∘ Prod.fst) e
    have h01 : x.val 0 1 = 0 := congrArg (Prod.snd ∘ Prod.fst) e
    have h10 : x.val 1 0 = 0 := congrArg Prod.snd e
    have h00 : x.val 0 0 = 0 := by
      simpa only [trace_fin_two,h11,add_zero] using (show x.val.trace = 0 from x.2)
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> assumption
  exact ⟨h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [sl_dim,finrank_prod,finrank_prod,Module.finrank_self])).mp h⟩

include up ip hp in
lemma inverse_result :
    Finite (Z (inverseCyclo p)) ∧ finrank k (Z (inverseCyclo p)) ≤ 3 := by
  have lc : IsLocallyConstant (inverseCyclo p) :=
    lc_line ((lc_cycRed p).comp Inv.inv)
  have h := d_res up ip p hp (show IsLocallyConstant (diagR p) from
    (lc_cycRed p).comp (embed p))
  let b := idBase p
  rw [D_iso _ ((coords p).ofBijective (coords_bij p)),
    D_prod (lc_prod lc_triv b.lc_T) lc (both b (lc_prod lc_triv b.lc_T)) (both b lc),
    D_prod lc_triv b.lc_T (both b lc_triv) (both b b.lc_T),
    D_triv b up,D_T,zero_add,zero_add] at h
  obtain ⟨fz,-,-,eq⟩ := ep_of_zero up p lc h
  refine ⟨fz, ?_⟩
  rw [eq,top_dim b up lc]
  have := hom_line_le (ℓ := inverseCyclo p) (α := b.T)
  rw [Module.finrank_self] at *
  omega

end Inverse

section Ring

variable [IsLocalRing A]

lemma cut [Finite A] (I : Submodule k A) (hne : I ≠ ⊥) :
    ∃ f : A →ₗ[k] k, (∃ z ∈ I, f z = 1) ∧
      ∀ (a : A) (c : k), residue A a = residue A (algebraMap k A c) →
        ∀ x ∈ I, f (a * x) = c * f x := by
  let J := Submodule.span A (I : Set A)
  let N := maximalIdeal A • J
  have nex : ∃ x ∈ I, x ∉ N := by
    by_contra! h
    have le : J ≤ N := Submodule.span_le.mpr fun _ hx => h _ hx
    have eq := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ J
      (Module.Finite.iff_fg.mp inferInstance) le
      (by rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top])
    refine hne (bot_unique fun x hx => ?_)
    have : x ∈ J := Submodule.subset_span hx
    rw [eq] at this
    exact this
  obtain ⟨x,hx,h⟩ := nex
  let q := (N.restrictScalars k).mkQ
  obtain ⟨l,hl⟩ := Projective.exists_dual_ne_zero k
    (show q x ≠ 0 from mt (Submodule.Quotient.mk_eq_zero _).mp h)
  refine ⟨l.comp q, ⟨(l (q x))⁻¹ • x, I.smul_mem _ hx, ?_⟩, ?_⟩
  · rw [map_smul,LinearMap.comp_apply,smul_eq_mul,inv_mul_cancel₀ hl]
  · intro a c e y hy
    have hm : a - algebraMap k A c ∈ maximalIdeal A := by
      rw [← ker_residue, RingHom.mem_ker, map_sub,e,sub_self]
    rw [← smul_eq_mul c,← map_smul,← sub_eq_zero,← map_sub,Algebra.smul_def,← sub_mul,
      LinearMap.comp_apply]
    rw [← map_zero l]
    apply congrArg l
    apply (Submodule.Quotient.mk_eq_zero (N.restrictScalars k)).mpr
    change (a - algebraMap k A c) • y ∈ N
    exact Submodule.smul_mem_smul hm (show y ∈ J from Submodule.subset_span hy)

omit [IsLocalRing A] in
def slMap {B : Type} [CommRing B] [Algebra k B] (f : A →ₗ[k] B) :
    sl A →ₗ[k] sl B where
  toFun x := ⟨x.val.map f, by
    change (x.val.map f).trace = 0
    rw [trace_fin_two,map_apply,map_apply,← map_add, ← trace_fin_two,
      show x.val.trace = 0 from x.2,map_zero]⟩
  map_add' _ _ := Subtype.ext (Matrix.ext fun _ _ => map_add f _ _)
  map_smul' _ _ := Subtype.ext (Matrix.ext fun _ _ => map_smul f _ _)

variable {u : GR (GQp p) A} {r : GR (GQp p) (ZMod p)}

def Red (u : GR G A) (r : GR G k) : Prop :=
  ∀ g i j, residue A ((u g).val i j) = residue A (algebraMap k A ((r g).val i j))

lemma Red.lc (h : Red p u r) (hu : IsLocallyConstant u) : IsLocallyConstant r := by
  rw [IsLocallyConstant.iff_eventually_eq] at *
  intro g
  filter_upwards [hu g] with g' e
  refine Units.ext (Matrix.ext fun i j => ?_)
  apply ((residue A).comp (algebraMap k A)).injective
  rw [RingHom.comp_apply,RingHom.comp_apply,← h,← h,e]

lemma push_cut {f : A →ₗ[k] k} (h : Red p u r) {I : Submodule k A}
    (hf : ∀ (a : A) (c : k), residue A a = residue A (algebraMap k A c) →
      ∀ x ∈ I, f (a * x) = c * f x)
    (g) {x : sl A} (hx : ∀ i j, x.val i j ∈ I) :
    slMap p f (ad p u g x) = ad p r g (slMap p f x) := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  change f (((u g).val * x.val * (u g)⁻¹.val) i j) =
    ((r g).val * x.val.map f * (r g)⁻¹.val) i j
  simp only [← map_inv,mul_apply,map_apply,Finset.sum_mul,map_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [mul_right_comm, mul_right_comm _ (f _)]
  exact hf _ _ (by rw [map_mul,h,h,map_mul,map_mul]) _ (hx _ _)

include up ip hp in
lemma finiteD [Finite A] (hu : IsLocallyConstant u) (h : Red p u r)
    [Finite M] {μ : Rep M} (lc : IsLocallyConstant μ) (j : μ ⟶ ad p u) (inj : Injective j)
    (I : Submodule k A)
    (range : ∀ x : sl A, x ∈ Set.range j ↔ ∀ a c, x.val a c ∈ I) :
    D (idBase p).deg μ = 0 := by
  induction n : finrank k M using Nat.strong_induction_on generalizing M I with
  | h n ih =>
    have mem (x) := (range _).mp (Set.mem_range_self (f := j) x)
    by_cases bot : I = ⊥
    · rw [bot] at mem
      have e (x) : j x = 0 := Subtype.ext (Matrix.ext (mem x))
      have : Subsingleton M := ⟨fun _ _ => inj (by rw [e,e])⟩
      exact both_zero.2 _
    obtain ⟨f,⟨z,hz,fz⟩,hf⟩ := cut p I bot
    let π : μ ⟶ ad p r := ⟨slMap p f ∘ₗ j.toLinearMap,
      fun g => LinearMap.ext fun x => by
        change slMap p f (j (μ g x)) = _
        rw [act]
        exact push_cut p h hf g (mem x)⟩
    have sur : Surjective π := by
      intro x
      let a : k →ₗ[k] A := LinearMap.toSpanSingleton k A z
      obtain ⟨y,hy⟩ := (range (slMap p a x)).mpr fun _ _ => I.smul_mem _ hz
      refine ⟨y, ?_⟩
      change slMap p f (j y) = _
      rw [hy]
      exact Subtype.ext (Matrix.ext fun i l =>
        show f (_ • z) = _ from by rw [map_smul,fz,smul_eq_mul,mul_one])
    have s := ker_seq lc sur
    have d := s.dim
    rw [n,sl_dim,Module.finrank_self] at d
    rw [additive (idBase p) up s,d_res up ip p hp (h.lc p hu),add_zero]
    refine ih _ (by omega) s.left (j.comp (kerIn π)) (inj.comp s.inj) (I ⊓ f.ker) ?_ rfl
    intro x
    constructor
    · rintro ⟨y,rfl⟩ i l
      exact ⟨mem _ i l, congrArg (fun t : sl k => t.val i l) (s.comp y)⟩
    · intro hx
      obtain ⟨y,rfl⟩ := (range _).mpr (show ∀ i l, x.val i l ∈ I from fun i l => (hx i l).1)
      exact ⟨⟨y, show π y = 0 from Subtype.ext (Matrix.ext fun i l => (hx i l).2)⟩,rfl⟩

end Ring

include up ip in
theorem Theory.assemblyStep : Theory where
  residual p hp r hr := by
    have lc := (IsLocallyConstant.iff_continuous _).mpr hr
    exact ep_of_zero up p (lc_ad p lc) (d_res up ip p hp lc)
  inverse := inverse_result up ip
  finite_ring p hp _ _ _ _ _ u hu r e := by
    have h : Red p u r := fun g i j =>
      Matrix.ext_iff.mpr (congrArg Units.val (DFunLike.congr_fun e g)) i j
    exact ep_of_zero up p (lc_ad p hu)
      (finiteD up ip p hp hu h (lc_ad p hu) (.id _) (fun _ _ e => e) ⊤
        (fun x => ⟨fun _ _ _ => trivial, fun _ => ⟨x,rfl⟩⟩))

end OAI.NumberTheory.Transcendence.Modularity.Def.LocalEP
