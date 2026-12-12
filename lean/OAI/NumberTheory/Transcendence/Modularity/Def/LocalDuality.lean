module

public import OAI.NumberTheory.Transcendence.Modularity.Def.LocalUpper
public import OAI.NumberTheory.Transcendence.Modularity.Def.SieveInterpolate

/-!
# Top-degree duality and the untwisted Euler formula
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
  {N : Type} [AddCommGroup N] [Module (ZMod p) N]
  {ℓ : Representation (ZMod p) G L} {μ : Representation (ZMod p) G M} {ν : Representation (ZMod p) G N}

omit [TopologicalSpace G] in
def tw (w : G →* kˣ) (μ : Rep M) : Rep M where
  toFun g := (w g).val • μ g
  map_one' := by simp
  map_mul' := by intros; ext; simp [mul_smul]; exact smul_comm ..

omit [TopologicalSpace G] in
lemma tw_apply (w) (μ : Rep M) (g x) : tw w μ g x = (w g).val • μ g x := rfl

omit [TopologicalSpace G] in
lemma tw_one (μ : Rep M) : tw 1 μ = μ := by ext; simp [tw_apply]

omit [TopologicalSpace G] in
lemma tw_inv (w) (μ : Rep M) : tw w (tw w⁻¹ μ) = μ := by
  ext; rw [tw_apply,tw_apply,← mul_smul,MonoidHom.inv_apply,Units.mul_inv,one_smul]

lemma lc_tw {w : G →* kˣ} (hw : IsLocallyConstant w) (h : IsLocallyConstant μ) :
    IsLocallyConstant (tw w μ) :=
  hw.comp₂ h (fun u a => u.val • a)

omit [TopologicalSpace G] in
def twMap (w) (i : ℓ ⟶ μ) : tw w ℓ ⟶ tw w μ :=
  ⟨i.toLinearMap, fun _ => LinearMap.ext fun _ => by
    simp only [LinearMap.comp_apply,IntertwiningMap.toLinearMap_apply,tw_apply,map_smul,act]⟩

variable (b : Base p G)

section Value

variable {Q : Type} [Group Q]
variable (w : G →* (ZMod p)ˣ) (q : G →* Q)

abbrev valD : ValuationOnReps ⟨p,Fact.out⟩ Q :=
  fun ρ => D b.deg (tw w (ρ.comp q))

omit [TopologicalSpace G] in
def pull {ρ : Representation k Q L} {σ : Representation k Q M} (i : ρ ⟶ σ) :
    tw w (ρ.comp q) ⟶ tw w (σ.comp q) :=
  twMap w ⟨i.toLinearMap, fun g => i.isIntertwining' (q g)⟩

variable {w q} [IsTopologicalGroup G]

lemma valuation (hw : IsLocallyConstant w) (hq : IsLocallyConstant q) :
    IsValuationOnReps ⟨p,Fact.out⟩ Q (valD b w q) where
  iso e := D_iso _ (Representation.Equiv.mk e.toLinearEquiv
    (pull w q e.toIntertwiningMap).isIntertwining')
  prod ρ σ := by
    exact D_prod (lc_tw hw (show IsLocallyConstant (ρ.comp q) from hq.comp ρ))
      (lc_tw hw (show IsLocallyConstant (σ.comp q) from hq.comp σ))
      (both b (lc_tw hw (hq.comp ρ))) (both b (lc_tw hw (hq.comp σ))) _

lemma subadd (hw : IsLocallyConstant w) (hq : IsLocallyConstant q) :
    SESLaw ⟨p,Fact.out⟩ Q (valD b w q) (· ≤ ·) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ σ _ i π hi e hp
  have s : SES (pull w q i) (pull w q π) := ⟨hi,e,hp,lc_tw hw (hq.comp σ)⟩
  obtain ⟨_,_⟩ := both b s.left
  obtain ⟨_,_⟩ := both b s.lc
  obtain ⟨_,_⟩ := both b s.right
  exact s.le _

lemma val_perm [Finite Q] (hw : IsLocallyConstant w) (hq : IsLocallyConstant q)
    (sur : Surjective q)
    (h : ∀ (S : Subgroup G) (ho : IsOpen (S : Set G)),
      D (b.sub S ho).deg (rest (line w) S) = 0)
    (U : Subgroup Q) :
    valD b w q (perm k Q (Q ⧸ U)) = 0 := by
  let S := U.comap q
  let := MulAction.compHom (Q ⧸ U) q
  let o : Orbit S (Q ⧸ U) := {
    pt := (1 : Q)
    mem := fun g => by
      change q g ∈ U ↔ ((q g * 1 : Q) : Q ⧸ U) = (1 : Q)
      rw [mul_one, eq_comm, QuotientGroup.eq, inv_one, one_mul]
    trans := fun x => by
      obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨g,rfl⟩ := sur g
      exact ⟨g, congrArg _ (mul_one _)⟩
    op := hq U }
  have e : tw w ((perm k Q (Q ⧸ U)).comp q) = permute (line w) (Q ⧸ U) := by
    ext g f x
    change (w g).val * f ((q g)⁻¹ • x) = (w g).val * f (q g⁻¹ • x)
    rw [map_inv]
  have : Finite (Z (rest (line w) S)) := finiteZ (b.sub S o.op)
    ((lc_line hw).comp_continuous continuous_subtype_val)
  unfold valD
  rw [e, o.defect (lc_line hw), ← b.deg_sub S o.op, h]

lemma upgrade [Finite Q] (up : SESUpgrade) (hq : IsLocallyConstant q) (sur : Surjective q) :
    SESLaw ⟨p,Fact.out⟩ Q (valD b b.w q) (· = ·) :=
  up _ _ _ (valuation b b.lc_w hq) (subadd b b.lc_w hq)
    (val_perm b b.lc_w hq sur fun S ho => D_T (b.sub S ho))

end Value

section Descent

omit [TopologicalSpace G] in
def lower (S : Subgroup G) [S.Normal] (i : ℓ ⟶ μ) (hl : S ≤ ℓ.ker) (hm : S ≤ μ.ker) :
    QuotientGroup.lift S ℓ hl ⟶ QuotientGroup.lift S μ hm :=
  ⟨i.toLinearMap, fun g => by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective g
    exact i.isIntertwining' g⟩

lemma on_lift (w : G →* kˣ) [Finite M] (S : Subgroup G) [S.Normal] (hm : S ≤ μ.ker) :
    valD b w (QuotientGroup.mk' S) (QuotientGroup.lift S μ hm) = D b.deg (tw w μ) := by
  have e : (QuotientGroup.lift S μ hm).comp (QuotientGroup.mk' S) = μ := by ext; rfl
  unfold valD
  rw [e]

variable [IsTopologicalGroup G] [Finite L] [Finite M] [Finite N]
variable {i : ℓ ⟶ μ} {π : μ ⟶ ν}

lemma twisted_add (up : SESUpgrade) (s : SES i π) :
    D b.deg (tw b.w μ) = D b.deg (tw b.w ℓ) + D b.deg (tw b.w ν) := by
  have := b.compact
  have := μ.ker.quotient_finite_of_isOpen (op_ker s.lc)
  have hq : IsLocallyConstant (QuotientGroup.mk' μ.ker) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp s.lc g] with x e
    apply QuotientGroup.eq.mpr
    rw [MonoidHom.mem_ker,map_mul,← e,← map_mul,inv_mul_cancel,map_one]
  have he := upgrade b up hq QuotientGroup.mk_surjective
    (lower _ i (ker_inj s.inj) le_rfl) (lower _ π le_rfl (ker_surj s.surj))
    s.inj s.exact s.surj
  beta_reduce at he
  rwa [on_lift,on_lift,on_lift] at he

lemma additive (up : SESUpgrade) (s : SES i π) :
    D b.deg μ = D b.deg ℓ + D b.deg ν := by
  have s' : SES (twMap b.w⁻¹ i) (twMap b.w⁻¹ π) :=
    ⟨s.inj,s.exact,s.surj,lc_tw (b.lc_w.comp Inv.inv) s.lc⟩
  simpa only [tw_inv] using twisted_add b up s'

include b in
lemma hm_surj (up : SESUpgrade) (lc : IsLocallyConstant μ) (h : Surjective π) :
    Surjective (hm π) := by
  have s := ker_seq lc h
  obtain ⟨_,_⟩ := both b s.left
  obtain ⟨_,_⟩ := both b s.lc
  obtain ⟨_,_⟩ := both b s.right
  exact (s.eq_iff b.deg).mp (additive b up s)

end Descent

variable [IsTopologicalGroup G]

section Perfect

variable (up : SESUpgrade)
include up

lemma inj_hom [Finite M] (lc : IsLocallyConstant μ) :
    Injective (hm (ℓ := μ) (μ := b.T)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f e
  by_contra hn
  have sur : Surjective f := LinearMap.surjective_of_ne_zero
    (show f.toLinearMap ≠ 0 from fun h => hn (IntertwiningMap.ext h))
  have sur' := hm_surj b up lc sur
  let a := (H_line b).some
  obtain ⟨x,hx⟩ := sur' (a 1)
  rw [e, LinearMap.zero_apply, ← a.map_zero] at hx
  exact zero_ne_one (a.injective hx)

lemma sur_hom_small [Finite M] (lc : IsLocallyConstant μ)
    (h : finrank k (H μ) ≤ finrank k (μ ⟶ b.T)) :
    Surjective (hm (ℓ := μ) (μ := b.T)) := by
  have := finiteH b lc
  have j := inj_hom b up lc
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp j
  refine (LinearMap.finrank_le_finrank_of_injective j).antisymm ?_
  simpa [Module.finrank_linearMap,dimH_T] using h

lemma sur_hom [Finite M] (lc : IsLocallyConstant μ) :
    Surjective (hm (ℓ := μ) (μ := b.T)) := by
  obtain ⟨X,_,_,lp,-,sur,-,le⟩ := cover b lc
  intro a
  obtain ⟨f,hf⟩ := sur_hom_small b up lp le (a ∘ₗ hm (aug μ X))
  have s := ker_seq lp sur
  have zero : f.comp (kerIn (aug μ X)) = 0 := by
    apply inj_hom b up s.left
    rw [map_zero]
    exact LinearMap.ext fun x => by
      rw [hm_comp,hf,LinearMap.comp_apply,(s.exact_h _).mpr ⟨x,rfl⟩,map_zero,LinearMap.zero_apply]
  obtain ⟨g,hg⟩ := (s.exact_pre b.T f).mp zero
  change g.comp _ = f at hg
  refine ⟨g,LinearMap.ext fun x => ?_⟩
  obtain ⟨x,rfl⟩ := hm_surj b up lp sur x
  rw [← hm_comp,hg,hf,LinearMap.comp_apply]

lemma top_dim [Finite M] (lc : IsLocallyConstant μ) :
    finrank k (H μ) = finrank k (μ ⟶ b.T) := by
  have := finiteH b lc
  rw [(LinearEquiv.ofBijective _ ⟨inj_hom b up lc,sur_hom b up lc⟩).finrank_eq,
    Module.finrank_linearMap,dimH_T,mul_one]

end Perfect

local notation "𝟙" => trivR k G

section UpperTriangular

omit [IsTopologicalGroup G]

def extOp (a : Module.End k M) (u : M) : Module.End k (M × k) where
  toFun v := (a v.1 + v.2 • u,v.2)
  map_add' := by intros; simp [add_smul,add_add_add_comm]
  map_smul' := by intros; simp [mul_smul]

def extR (z : Z μ) : Rep (M × k) where
  toFun g := extOp (μ g) (z.val g)
  map_one' := by
    have e : z.val 1 = 0 := by simpa using z.2.2 1 1
    exact LinearMap.ext fun v => by simp [e,extOp]
  map_mul' g h := LinearMap.ext fun _ => by simp [extOp,z.2.2,add_assoc]

def extIn (z : Z μ) : μ ⟶ extR z := ⟨LinearMap.inl _ _ _, fun _ => LinearMap.ext fun _ => by
  simp [extR,extOp]⟩

def extOut (z : Z μ) : extR z ⟶ 𝟙 := ⟨LinearMap.snd _ _ _, fun _ => rfl⟩

lemma extMovement (z : Z μ) (g) :
    extIn z (z.val g) = extR z g (0,1) - (0,1) := by
  change (z.val g,0) = _
  simp [extR,extOp]

lemma extSeq (lc : IsLocallyConstant μ) (z : Z μ) : SES (extIn z) (extOut z) where
  lc := lc.comp₂ z.2.1 extOp
  inj _ _ h := congrArg Prod.fst h
  exact v := ⟨fun h => ⟨v.1, Prod.ext rfl (show 0 = v.2 from h.symm)⟩, by rintro ⟨a,rfl⟩; rfl⟩
  surj y := ⟨(0,y),rfl⟩

def bd : k →ₗ[k] Z b.T where
  toFun a := ⟨fun g => b.T g a - a, b.lc_T.comp (fun f => f a - a),
    fun _ _ => by simp⟩
  map_add' x y := Subtype.ext (funext fun _ => by simp; abel)
  map_smul' x y := Subtype.ext (funext fun _ => by simp [smul_sub,-smul_eq_mul])

lemma bd_apply (a) (g) : (bd b a).val g = b.T g a - a := rfl

lemma inj_bd (ht : b.T ≠ 𝟙) : Injective (bd b) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  by_contra hs
  apply ht
  refine MonoidHom.ext fun g => LinearMap.ext fun x => ?_
  have h : (b.w g).val * a - a = 0 := congrFun (congrArg Subtype.val ha) g
  have e : (b.w g).val = 1 := mul_right_cancel₀ hs (by rw [one_mul]; exact sub_eq_zero.mp h)
  change (b.w g).val * x = x
  rw [e,one_mul]

lemma cup_bd (a) : cup b.T (bd b a) = 0 := by
  refine LinearMap.ext fun y => (cup_zero ..).mpr ?_
  refine ⟨_, y.2.1.comp (· • a), fun _ _ => ?_⟩
  simp only [comp_apply,map_smul,bd_apply,smul_sub,asHom_add,add_smul]
  abel

end UpperTriangular

lemma exact_cup (up : SESUpgrade) : Exact (bd b) (cup b.T) := by
  intro z
  constructor
  · intro hz
    have s := extSeq b.lc_T z
    have hinj : Injective (hm (extIn z)) := by
      refine (injective_iff_map_eq_zero _).mpr fun v e => ?_
      obtain ⟨y,rfl⟩ := (s.exact_δh v).mp e
      rw [s.δ_cup (v := (0,1)) rfl (extMovement z),hz]
      rfl
    obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hinj)
    obtain ⟨f,rfl⟩ := sur_hom b up s.lc r
    have left : f.comp (extIn z) = .id b.T := by
      apply inj_hom b up b.lc_T
      refine LinearMap.ext fun v => ?_
      rw [hm_comp,hm_id]
      exact DFunLike.congr_fun hr v
    exact ⟨f (0,1), Subtype.ext (funext fun g => by
      rw [bd_apply,← act,← map_sub,← extMovement]
      exact DFunLike.congr_fun left _)⟩
  · rintro ⟨a,rfl⟩
    exact cup_bd b a

lemma cup_surj : Surjective (cup b.T) := by
  let a := (H_line b).some.symm
  let p₀ : Z b.T →ₗ[k] Z 𝟙 →ₗ[k] k := {
    toFun := fun z => a.toLinearMap ∘ₗ cup b.T z
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  have hinj : Injective p₀.flip := by
    refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
    by_contra hn
    obtain ⟨z,hz⟩ := b.cup_ne hn
    exact hz ((map_eq_zero_iff a a.injective).mp (DFunLike.congr_fun hy z))
  intro f
  obtain ⟨z,hz⟩ := LinearMap.flip_injective_iff₁.mp hinj (a.toLinearMap ∘ₗ f)
  exact ⟨z, LinearMap.ext fun y => a.injective (DFunLike.congr_fun hz y)⟩

omit [IsTopologicalGroup G] in
lemma lc_triv : IsLocallyConstant 𝟙 := .const _

lemma D_triv (up : SESUpgrade) : D b.deg 𝟙 = 0 := by
  by_cases ht : b.T = 𝟙
  · rw [← ht,D_T]
  have := finiteZ b lc_triv
  have r := rank_edges (inj_bd b ht) (exact_cup b up) (cup_surj b)
  rw [b.dim_Z,Module.finrank_self,Module.finrank_linearMap,dimH_T,mul_one] at r
  rw [D,top_dim b up lc_triv,hom_line_zero (Ne.symm ht),Module.finrank_self]
  push_cast; omega

open MatrixGroups

lemma d_ad_pair (up : SESUpgrade) (ip : Interpolate) (hp : p ≤ 5)
    {r : G →* PGL(2,k)} (hr : IsLocallyConstant r) :
    (p = 2 → D b.deg ((Ad ⟨p,Fact.out⟩).comp r) = 0) ∧
    (p ≠ 2 → D b.deg ((AdZero ⟨p,Fact.out⟩).comp r) = 0) := by
  have hq : IsLocallyConstant r.rangeRestrict :=
    IsLocallyConstant.desc _ Subtype.val hr Subtype.val_injective
  have hw : IsLocallyConstant (1 : G →* kˣ) := .const _
  have e : line (1 : G →* kˣ) = 𝟙 := by ext; simp [trivR,line_apply]
  have : Finite PGL(2,k) := pgl_finite (p := ⟨p,Fact.out⟩)
  obtain ⟨h,h'⟩ := ip ⟨p,Fact.out⟩ hp _ _ (valuation b hw hq)
    (fun _ => subadd b hw hq)
    (fun U _ => val_perm b hw hq r.rangeRestrict_surjective
      (fun S ho => by rw [e]; exact D_triv (b.sub S ho) up) U)
    r.range.subtype Subtype.val_injective
  constructor
  · intro p2
    specialize h p2
    unfold valD at h
    rw [tw_one] at h
    exact h
  · intro p2
    specialize h' p2
    unfold valD at h'
    rw [tw_one] at h'
    exact h'

lemma d_ad (up : SESUpgrade) (ip : Interpolate) (hp : p ≤ 5)
    {r : G →* PGL(2,k)} (hr : IsLocallyConstant r) :
    D b.deg ((AdZero ⟨p,Fact.out⟩).comp r) = 0 := by
  obtain ⟨h,h'⟩ := d_ad_pair b up ip hp hr
  by_cases p2 : p = 2
  swap; · exact h' p2
  let μ := (Ad ⟨p,Fact.out⟩).comp r
  let i : (AdZero ⟨p,Fact.out⟩).comp r ⟶ μ := ⟨Submodule.subtype _,fun _ => rfl⟩
  let π : μ ⟶ 𝟙 := ⟨Matrix.traceLinearMap _ _ _,
    fun g => LinearMap.ext fun x => trace_Ad ⟨p,Fact.out⟩ (r g) x⟩
  have s : SES i π := {
    inj := Subtype.val_injective
    surj := Matrix.trace_surjective
    exact := fun x => ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.2⟩
    lc := hr.comp (Ad ⟨p,Fact.out⟩) }
  have e := additive b up s
  rw [D_triv b up,add_zero] at e
  exact e.symm.trans (h p2)

end OAI.NumberTheory.Transcendence.Modularity.Def.LocalEP
