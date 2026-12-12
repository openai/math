module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Datum
public import OAI.NumberTheory.Transcendence.Groups.Structure.Radical
import OAI.NumberTheory.Transcendence.Groups.Structure.Reductive
import OAI.NumberTheory.Transcendence.Groups.Group.Quotient
import OAI.NumberTheory.Transcendence.Groups.Chevalley.Theorem
import OAI.NumberTheory.Transcendence.Groups.Torus.Conjugate

/-!
# Central projections

Elementary toolkit for `CentralProj` and `Match`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open Groups Matrix Exponential.Siegel Set
open scoped Matrix.Norms.Elementwise commutatorElement

attribute [local instance 100] LieRing.ofAssociativeRing

variable {l m n : Type} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)} {H : Subgroup (GL m ℂ)}
  {K : Subgroup (GL l ℂ)} {x y : HMap n} {g : ℕ}

namespace QRed

lemma range (d : QRed G) {f : G →* GL m ℂ} (hf : Regular f) (hr : RationalOn ℚ f) :
    QRed f.range :=
  ⟨hf.zClosed_range_subgroup d.closed, hr.definedOver_range d.rational,
   hf.zConnected_range_subgroup d.connected, d.reductive.range f hf⟩

lemma sub_der (d : QRed G) {L : Subgroup (GL n ℂ)}
    (h : L ≤ G) (hh : ⁅G,G⁆ ≤ L) (hc : ZClosed (L : Set (GL n ℂ)))
    (hr : DefinedOver ℚ (L : Set (GL n ℂ))) (hn : ZConnected (L : Set (GL n ℂ))) :
    QRed L :=
  ⟨hc, hr, hn, reductive_normal d.closed d.reductive hc h
   (Subgroup.le_normalizer_iff_commutator_le_right.mpr
    ((Subgroup.commutator_mono le_rfl h).trans hh))⟩

lemma der (d : QRed G) : QRed ⁅G,G⁆ :=
  d.sub_der G.commutator_le_self le_rfl (d.closed.commutator d.connected _)
    (d.rational.commutator d.rational) (d.connected.commutator _)

lemma mul_center (d : QRed G) {a} (ha : a ∈ G) :
    ∃ z ∈ subgroupCenter G, ∃ x ∈ ⁅G,G⁆, z * x = a := by
  obtain ⟨z,hz,y⟩ := mul_center_commutator d.closed d.reductive d.connected ha
  exact ⟨z,zIdentityComponent_le _ hz,y⟩

lemma finite_center_der (d : QRed G) :
    (↑(subgroupCenter G ⊓ ⁅G,G⁆) : Set (GL n ℂ)).Finite := by
  apply finite_coe_iff.mp
  apply (d.closed.subgroupCenter.inf d.der.closed).lieOf_bot_iff.mp
  rw [eq_bot_iff]
  intro a ha
  have hz := lieOf_mono inf_le_left ha
  apply (reductive_iff_trace_ext d.der.closed).mp d.der.reductive a (lieOf_mono inf_le_right ha)
  intro b hb
  let P := LinearMap.ker ((traceLinearMap n ℂ ℂ).comp (LinearMap.mulLeft ℂ a))
  suffices (lieOf ⁅G,G⁆).toSubmodule ≤ P from this hb
  rw [lieOf_commutator_self_le_iff d.closed d.connected]
  intro x hx y _
  change (a * (x * y - y * x)).trace = 0
  have h := commute_lieOf (fun _ h _ hu => ((mem_subgroupCenter.mp h).2 _ hu).symm) hz hx
  rw [mul_sub, trace_sub, ← mul_assoc, ← mul_assoc a y x, trace_mul_cycle a y x, h.eq, sub_self]

/-- Existence of the adjoint quotient. -/
lemma adjoint (d : QRed G) :
    ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m) (H : Subgroup (GL m ℂ)),
      QRed H ∧ ∃ p : CentralProj G H, p.hom.ker = Subgroup.center G := by
  have := assemblyStepChevalley
  obtain ⟨_,f,hf,hr,he⟩ := d.rational.exists_normal_quotient d.rational.subgroupCenter
    d.closed.subgroupCenter (le_normalizer_subgroupCenter G)
  rw [subgroupCenter_subgroupOf] at he
  exact ⟨_,_,_,_,d.range hf hr,⟨f,hf,hr,rfl,he.le⟩,he⟩

end QRed

namespace CentralProj
variable (p : CentralProj G H)

lemma mem {a} (ha : a ∈ G) : p.proj a ∈ H :=
  p.range.le ⟨⟨a,ha⟩,(p.proj_coe ⟨a,ha⟩).symm⟩

lemma surj {b} (hb : b ∈ H) : ∃ a ∈ G, p.proj a = b := by
  obtain ⟨a,rfl⟩ := p.range.ge hb
  exact ⟨a,a.prop,p.proj_coe _⟩

lemma proj_of_mem {a} (ha : a ∈ G) : p.proj a = p.hom ⟨a,ha⟩ := p.proj_coe ⟨a,ha⟩

@[simp] lemma proj_one : p.proj 1 = 1 := (p.proj_coe 1).trans (map_one _)

lemma proj_mul {a b} (ha : a ∈ G) (hb : b ∈ G) :
    p.proj (a * b) = p.proj a * p.proj b := by
  rw [p.proj_of_mem ha, p.proj_of_mem hb, ← map_mul]
  exact p.proj_of_mem (G.mul_mem ha hb)

lemma proj_inv {a} (ha : a ∈ G) : p.proj a⁻¹ = (p.proj a)⁻¹ := by
  rw [p.proj_of_mem ha, ← map_inv]
  exact p.proj_of_mem (G.inv_mem ha)

lemma proj_comm {a b} (ha : a ∈ G) (hb : b ∈ G) : p.proj ⁅a,b⁆ = ⁅p.proj a, p.proj b⁆ := by
  rw [p.proj_of_mem ha, p.proj_of_mem hb, ← map_commutatorElement]
  exact p.proj_of_mem (G.commutator_le_self (Subgroup.commutator_mem_commutator ha hb))

lemma kernel {a} (ha : a ∈ G) (he : p.proj a = 1) : a ∈ subgroupCenter G := by
  rw [p.proj_of_mem ha] at he
  have h := p.central (p.hom.mem_ker.mpr he)
  rw [← subgroupCenter_subgroupOf] at h
  exact h

lemma center {a} (ha : a ∈ subgroupCenter G) : p.proj a ∈ subgroupCenter H := by
  obtain ⟨ha,hz⟩ := mem_subgroupCenter.mp ha
  refine mem_subgroupCenter.mpr ⟨p.mem ha, fun b hb => ?_⟩
  obtain ⟨x,hx,rfl⟩ := p.surj hb
  rw [← p.proj_mul hx ha, hz x hx, p.proj_mul ha hx]

lemma der_image : p.proj '' (↑⁅G,G⁆ : Set (GL n ℂ)) = (↑⁅H,H⁆ : Set (GL m ℂ)) := by
  have e := map_commutator_eq _ p.hom
  rw [p.range] at e
  rw [← G.map_subtype_commutator, ← e, Subgroup.coe_map, image_image, Subgroup.coe_map]
  simp [p.proj_coe]

lemma eq_on_finite {X : Type} [Preaffine X] (d : QRed G)
    {s : Set X} (hs : ZConnected s) {f : X → GL n ℂ} (hf : Regular f)
    (hm : ∀ x ∈ s, f x ∈ ⁅G,G⁆) (he : ∀ x ∈ s, p.proj (f x) = 1)
    {x y} (hx : x ∈ s) (hy : y ∈ s) : f x = f y :=
  (hs.image hf).subsingleton_finite
    (d.finite_center_der.subset (image_subset_iff.mpr (fun x h =>
      ⟨p.kernel (G.commutator_le_self (hm x h)) (he x h),hm x h⟩)))
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

lemma center_reflect (d : QRed G) {a} (ha : a ∈ G)
    (hz : p.proj a ∈ subgroupCenter H) : a ∈ subgroupCenter G := by
  refine mem_subgroupCenter.mpr ⟨ha,fun g hg => ?_⟩
  rw [← commutatorElement_eq_one_iff_mul_comm, ← commutatorElement_one_left a]
  apply p.eq_on_finite d d.connected
    (regular_id.commutatorElement regular_const)
    (fun _ h => Subgroup.commutator_mem_commutator h ha) _ hg G.one_mem
  intro x hx
  rw [id_eq, p.proj_comm hx ha, commutatorElement_eq_one_iff_mul_comm]
  exact (mem_subgroupCenter.mp hz).2 _ (p.mem hx)

lemma ker_center_iff : p.hom.ker = Subgroup.center G ↔
    ∀ a ∈ subgroupCenter G, p.proj a = 1 := by
  rw [le_antisymm_iff, and_iff_right p.central, ← subgroupCenter_subgroupOf]
  constructor
  · intro h a ha
    rw [p.proj_of_mem (subgroupCenter_le _ ha)]
    exact h ha
  · intro h a ha
    rw [p.hom.mem_ker, ← p.proj_coe]
    exact h _ ha

def cod : G →* H := p.hom.codRestrict H (fun x => p.range.le ⟨x,rfl⟩)

/-- Composition in travel order. -/
def trans (q : CentralProj H K) (d : QRed G) : CentralProj G K where
  hom := q.hom.comp p.cod
  regular := q.regular.comp (p.regular.subtype_mk _)
  rat := q.rat.comp p.rat
  range := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩; exact q.range.le ⟨p.cod x,rfl⟩
    · intro hy
      obtain ⟨b,rfl⟩ := q.range.ge hy
      obtain ⟨a,ha⟩ := p.range.ge b.prop
      exact ⟨a,congrArg q.hom (Subtype.ext ha : p.cod a = b)⟩
  central := by
    rw [← subgroupCenter_subgroupOf]
    intro x hx
    apply p.center_reflect d x.prop
    apply q.kernel (p.mem x.prop)
    rw [p.proj_coe]
    exact (q.proj_coe (p.cod x)).trans hx

lemma trans_proj (q : CentralProj H K) (d : QRed G) {a} (ha : a ∈ G) :
    (p.trans q d).proj a = q.proj (p.proj a) := by
  rw [proj_of_mem _ ha, p.proj_of_mem ha]
  exact (q.proj_coe (p.cod ⟨a,ha⟩)).symm

lemma trans_exact (q : CentralProj H K) (d : QRed G)
    (hq : q.hom.ker = Subgroup.center H) :
    (p.trans q d).hom.ker = Subgroup.center G := by
  rw [ker_center_iff]
  intro a ha
  rw [trans_proj _ _ _ (subgroupCenter_le _ ha)]
  exact q.ker_center_iff.mp hq _ (p.center ha)

variable {G' : Subgroup (GL n ℂ)} {H' : Subgroup (GL m ℂ)}

/-- Restriction of source and target by image property. -/
def sub (h : G' ≤ G)
    (e : p.proj '' (G' : Set (GL n ℂ)) = (H' : Set (GL m ℂ))) :
    CentralProj G' H' where
  hom := p.hom.comp (Subgroup.inclusion h)
  regular := p.regular.comp (regular_inclusion h)
  rat := p.rat.subset h
  range := by
    ext y
    change _ ↔ y ∈ (H' : Set (GL m ℂ))
    rw [← e]
    constructor
    · rintro ⟨x,rfl⟩; exact ⟨_,x.prop,p.proj_of_mem (h x.prop)⟩
    · rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,(p.proj_of_mem (h hx)).symm⟩
  central := by
    rw [← subgroupCenter_subgroupOf]
    intro x hx
    have hz := p.kernel (h x.prop) ((p.proj_of_mem (h x.prop)).trans hx)
    exact mem_subgroupCenter.mpr ⟨x.prop, fun _ ha => hz.2 _ (h ha)⟩

lemma sub_proj (h : G' ≤ G) (e : p.proj '' (G' : Set (GL n ℂ)) = (H' : Set (GL m ℂ)))
    {a} (ha : a ∈ G') : (p.sub h e).proj a = p.proj a := by
  rw [proj_of_mem _ ha,p.proj_of_mem (h ha)]; rfl

lemma image_eq_of_der (d : QRed G) (hp : p.hom.ker = Subgroup.center G)
    (h : G' ≤ G) (hd : ⁅G,G⁆ ≤ G') :
    p.proj '' (G' : Set (GL n ℂ)) = (H : Set (GL m ℂ)) := by
  refine subset_antisymm (image_subset_iff.mpr (fun _ hx => p.mem (h hx))) ?_
  intro b hb
  obtain ⟨a,ha,rfl⟩ := p.surj hb
  obtain ⟨z,hz,x,hx,rfl⟩ := d.mul_center ha
  rw [p.proj_mul (subgroupCenter_le _ hz) (G.commutator_le_self hx),
    p.ker_center_iff.mp hp z hz, one_mul]
  exact mem_image_of_mem _ (hd hx)

lemma image_rel (h : G' ≤ G) :
    p.proj '' (G' : Set (GL n ℂ)) = (relMap p.hom G' : Set (GL m ℂ)) := by
  ext b
  rw [SetLike.mem_coe, mem_relMap]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a,h ha⟩,ha,(p.proj_of_mem (h ha)).symm⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,ha,p.proj_coe _⟩

lemma map_regular (h : G' ≤ G) : Regular (p.hom.comp (Subgroup.inclusion h)) :=
  p.regular.comp (regular_inclusion h)

lemma map_rat (h : G' ≤ G) : RationalOn ℚ (p.hom.comp (Subgroup.inclusion h)) :=
  p.rat.subset h

lemma qred_map (h : G' ≤ G) (d : QRed G') : QRed (relMap p.hom G') := by
  rw [← range_comp_inclusion _ h]
  exact d.range (p.map_regular h) (p.map_rat h)

lemma comap_mem {a} (ha : a ∈ G) :
    a ∈ relComap p.hom H' ↔ p.proj a ∈ H' := by
  rw [p.proj_of_mem ha]
  exact mem_relComap p.hom ⟨_,ha⟩

lemma proj_twist (d : QRed G) {a} (ha : a ∈ G) (σ : GalC) :
    p.proj (twist σ a) = twist σ (p.proj a) := by
  rw [p.proj_of_mem (d.rational σ (.rat σ) ha), p.proj_of_mem ha]
  exact (p.rat σ (.rat σ) a _ _).symm

lemma proj_rat {F : Type} [Field F] [Algebra F ℂ] {a} (ha : a ∈ G)
    (hr : IsRationalPoint F a) : IsRationalPoint F (p.proj a) := by
  rw [p.proj_of_mem ha]
  exact (p.rat.of_rat F).isRationalPoint hr

lemma comap_rat (d : QRed G) (hr : DefinedOver ℚ (H' : Set (GL m ℂ))) :
    DefinedOver ℚ (relComap p.hom H' : Set (GL n ℂ)) := by
  intro σ h a ha'
  have ha := relComap_le _ _ ha'
  rw [SetLike.mem_coe, p.comap_mem (d.rational σ h ha), p.proj_twist d ha]
  exact hr σ h ((p.comap_mem ha).mp ha')

lemma red_reflect (d : QRed G) (h : G' ≤ G) (hc : ZClosed (G' : Set (GL n ℂ)))
    (hr : Reductive (relMap p.hom G')) : Reductive G' := by
  rw [← range_comp_inclusion _ h, reductive_range_iff hc _ (p.map_regular h)] at hr
  apply reductive_of_radical_bot hc
  rw [eq_bot_iff]
  intro a ha
  have ha' := unipotentRadical_le _ ha
  exact (Radical.unipotent hc ha).eq_one_of_isSS (isSS_of_mem_center d.closed d.reductive
    (p.kernel (h ha') ((p.proj_of_mem (h ha')).trans (hr ⟨a,ha'⟩ ha))))

def pre (H' : Subgroup (GL m ℂ)) : Subgroup (GL n ℂ) :=
  zIdentityComponent (relComap p.hom H')

lemma pre_le : p.pre H' ≤ G :=
  (zIdentityComponent_le _).trans (relComap_le _ _)

lemma map_pre (d : QRed G) (h : H' ≤ H) (d' : QRed H') :
    relMap p.hom (p.pre H') = H' := by
  rw [pre, p.regular.relMap_component (relComap_le _ _)
    (p.regular.relComap_closed d.closed d'.closed),
    relMap_relComap_eq p.hom (h.trans p.range.ge)]
  exact d'.connected.zIdentityComponent_eq

lemma image_pre (d : QRed G) (h : H' ≤ H) (d' : QRed H') :
    p.proj '' (p.pre H' : Set (GL n ℂ)) = (H' : Set (GL m ℂ)) := by
  rw [p.image_rel p.pre_le, p.map_pre d h d']

lemma qred_pre (d : QRed G) (h : H' ≤ H) (d' : QRed H') : QRed (p.pre H') := by
  have hc := (p.regular.relComap_closed d.closed d'.closed).zIdentityComponent
  refine ⟨hc,(p.comap_rat d d'.rational).zIdentityComponent,zConnected_zIdentityComponent _,
    p.red_reflect d p.pre_le hc ?_⟩
  rw [p.map_pre d h d']
  exact d'.reductive

include p in
lemma target (d : QRed G) : QRed H :=
  p.range ▸ d.range p.regular p.rat

end CentralProj

lemma QRed.torus_iff (d : QRed G) : IsTorus G ↔ G ≤ subgroupCenter G :=
  ⟨fun t a ha => mem_subgroupCenter.mpr ⟨ha,fun x hx =>
    congrArg Subtype.val (t.diagonalizable.commute ⟨x,hx⟩ ⟨a,ha⟩).eq⟩,
   fun h => ⟨d.closed,d.connected,diagonalizable_of_commute d.closed d.reductive
    fun _ ha _ hb => (mem_subgroupCenter.mp (h hb)).2 _ ha⟩⟩

lemma CentralProj.torus_iff (p : CentralProj G H) (d : QRed G) :
    IsTorus G ↔ IsTorus H := by
  rw [d.torus_iff, (p.target d).torus_iff]
  constructor
  · intro h b hb
    obtain ⟨a,ha,rfl⟩ := p.surj hb
    exact p.center (h ha)
  · exact fun h _ ha => p.center_reflect d ha (h (p.mem ha))

lemma fixes_cc : Fixes cc ℝ := Complex.conjAe.commutes

lemma real_point {X : Type} [HasSigma X] {x : X} :
    IsRationalPoint ℝ x ↔ twist cc x = x := by
  refine ⟨fun h => h cc fixes_cc, fun h σ hσ => ?_⟩
  rcases Complex.real_algHom_eq_id_or_conj hσ.algEquiv.toAlgHom with h' | h'
  · have : σ = RingEquiv.refl _ := RingEquiv.ext (fun _ => DFunLike.congr_fun h' _)
    simp [this]
  · have : σ = cc := RingEquiv.ext (fun _ => DFunLike.congr_fun h' _)
    rwa [this]

lemma cc_cc {X : Type} [HasSigma X] (x : X) : twist cc (twist cc x) = x := by
  have h : cc.trans cc = RingEquiv.refl _ := RingEquiv.ext (fun _ => star_star _)
  rw [← twist_trans, h, twist_refl]

namespace CentralProj
variable (p : CentralProj G H)

lemma inv_mul_center {a b} (ha : a ∈ G) (hb : b ∈ G) (he : p.proj a = p.proj b) :
    a⁻¹ * b ∈ subgroupCenter G :=
  p.kernel (G.mul_mem (G.inv_mem ha) hb) (by
    rw [p.proj_mul (G.inv_mem ha) hb,p.proj_inv ha,he,inv_mul_cancel])

lemma der_mem {a} (ha : a ∈ ⁅G,G⁆) : p.proj a ∈ ⁅H,H⁆ :=
  p.der_image.le (mem_image_of_mem _ ha)

lemma lift_sq_real (d : QRed G) {b} (hb : b ∈ ⁅H,H⁆) (hr : IsRationalPoint ℝ b) :
    ∃ u ∈ ⁅G,G⁆, IsRationalPoint ℝ u ∧ p.proj u = b * b := by
  obtain ⟨a,ha',rfl⟩ := p.der_image.ge hb
  have ha := G.commutator_le_self ha'
  have hc' := d.der.rational _ (.rat cc) ha'
  have hc := G.commutator_le_self hc'
  have he := (p.proj_twist d ha cc).trans (real_point.mp hr)
  refine ⟨_,Subgroup.mul_mem _ ha' hc',real_point.mpr ?_,by rw [p.proj_mul ha hc,he]⟩
  rw [twist_mul,cc_cc]
  have h := (mem_subgroupCenter.mp (p.inv_mul_center ha hc he.symm)).2 _ ha
  rw [mul_inv_cancel_left] at h
  exact (by simpa [← mul_assoc] using (congrArg (a * ·) h).symm)

end CentralProj

namespace Match

lemma exactify (M : Match G H) (d : QRed G) (d' : QRed H) :
    ∃ M' : Match G H, M'.left.hom.ker = Subgroup.center G ∧
      M'.right.hom.ker = Subgroup.center H ∧
      ∀ a ∈ G, ∀ b ∈ H, M.left.proj a = M.right.proj b → M'.left.proj a = M'.right.proj b := by
  obtain ⟨i,_,_,A,hA,q,hq⟩ := M.qadj.adjoint
  refine ⟨⟨i,A,hA,M.left.trans q d,M.right.trans q d'⟩,M.left.trans_exact q d hq,
    M.right.trans_exact q d' hq,fun a ha b hb he => ?_⟩
  exact (M.left.trans_proj q d ha).trans ((congrArg q.proj he).trans (M.right.trans_proj q d' hb).symm)

lemma sub_right_der (M : Match G H) (d : QRed G) (d' : QRed H) {H' : Subgroup (GL m ℂ)}
    (h : H' ≤ H) (hd : ⁅H,H⁆ ≤ H') :
    ∃ M' : Match G H', ∀ a ∈ G, ∀ b ∈ H', M.left.proj a = M.right.proj b →
      M'.left.proj a = M'.right.proj b := by
  obtain ⟨M',_,h',he⟩ := M.exactify d d'
  have e := M'.right.image_eq_of_der d' h' h hd
  exact ⟨⟨_,_,M'.qadj,M'.left,M'.right.sub h e⟩,fun a ha b hb hab =>
    (he a ha b (h hb) hab).trans (M'.right.sub_proj h e hb).symm⟩

end Match

/-! ## Hodge maps and MT groups -/

lemma connected_deligne : ZConnected (univ : Set Deligne) := by
  have h := zIrreducible_univ_units.zConnected
  simpa using h.prod h

lemma closed_mt : ZClosed (mt x : Set (GL n ℂ)) := zClosed_zSubgroupClosureOver _ _

lemma rational_mt : DefinedOver ℚ (mt x : Set (GL n ℂ)) :=
  definedOver_zSubgroupClosureOver _ _

lemma mem_mt (x : HMap n) (s) : x s ∈ mt x := subset_zSubgroupClosureOver _ _ ⟨s,rfl⟩

lemma mt_le (hc : ZClosed (G : Set (GL n ℂ))) (hr : DefinedOver ℚ (G : Set (GL n ℂ)))
    (hm : ∀ s, x s ∈ G) : mt x ≤ G :=
  (zSubgroupClosureOver_le_iff hc hr).mpr (range_subset_iff.mpr hm)

lemma connected_mt (hx : Regular x) (h : x 1 = 1) :
    ZConnected (mt x : Set (GL n ℂ)) := by
  refine ZConnected.zSubgroupClosureOver ?_ ⟨1,h⟩
  simpa only [image_univ] using connected_deligne.image hx

lemma HodgeMap.restrict (hx : HodgeMap G x) {G' : Subgroup (GL n ℂ)}
    (h : ∀ s, x s ∈ G') : HodgeMap G' x := { hx with mem := h }

lemma HodgeMap.mono (hx : HodgeMap G x) {G' : Subgroup (GL n ℂ)}
    (h : G ≤ G') : HodgeMap G' x := hx.restrict fun s => h (hx.mem s)

namespace CentralProj
variable (p : CentralProj G H)

lemma proj_regular {X : Type} [Preaffine X] {f : X → GL n ℂ} (hf : Regular f)
    (hm : ∀ x, f x ∈ G) : Regular (fun x => p.proj (f x)) := by
  simp_rw [fun x => p.proj_of_mem (hm x)]
  exact p.regular.comp (hf.subtype_mk hm)

lemma hodge (d : QRed G) (hx : HodgeMap G x) : HodgeMap H (p.push x) where
  mem s := p.mem (hx.mem s)
  map_one := by simp [push,hx.map_one]
  map_mul s t := by simp [push,hx.map_mul,p.proj_mul (hx.mem s) (hx.mem t)]
  regular := p.proj_regular hx.regular hx.mem
  real s := by simp [push,hx.real,p.proj_twist d (hx.mem s)]

lemma mt_push (d : QRed G) (hx : ∀ s, x s ∈ G) :
    mt (p.push x) = relMap p.hom (mt x) := by
  have h := mt_le d.closed d.rational hx
  apply le_antisymm
  · refine mt_le (p.regular.relMap_closed d.closed closed_mt) ?_ (fun s =>
      (mem_relMap _).mpr ⟨⟨_,hx s⟩,mem_mt _ s,(p.proj_of_mem (hx s)).symm⟩)
    rw [← range_comp_inclusion _ h]
    exact (p.map_rat h).definedOver_range rational_mt
  · exact (relMap_le_iff _ h).mpr (mt_le (p.regular.relComap_closed d.closed closed_mt)
      (p.comap_rat d rational_mt) (fun s => (p.comap_mem (hx s)).mpr (mem_mt (p.push x) s)))

lemma mt_image (d : QRed G) (hx : ∀ s, x s ∈ G) :
    p.proj '' (mt x : Set (GL n ℂ)) = (mt (p.push x) : Set (GL m ℂ)) := by
  rw [p.mt_push d hx,p.image_rel (mt_le d.closed d.rational hx)]

lemma conj_proj {a b} (ha : a ∈ G) (hb : b ∈ G) :
    p.proj (a * b * a⁻¹) = p.proj a * p.proj b * (p.proj a)⁻¹ := by
  rw [p.proj_mul (G.mul_mem ha hb) (G.inv_mem ha),p.proj_mul ha hb,p.proj_inv ha]

lemma push_conj (hx : ∀ s, x s ∈ G) {a} (ha : a ∈ G) :
    p.push (conjH a x) = conjH (p.proj a) (p.push x) :=
  funext fun s => p.conj_proj ha (hx s)

lemma realOrbit_push (hx : ∀ s, x s ∈ G) (hy : y ∈ realOrbit G x) :
    p.push y ∈ realOrbit H (p.push x) := by
  obtain ⟨a,ha,hr,rfl⟩ := hy
  exact ⟨_,p.mem ha,p.proj_rat ha hr,(p.push_conj hx ha).symm⟩

end CentralProj

lemma AbelianLike.orbit (s : AbelianLike G x) (d : Datum G x) (h : y ∈ realOrbit G x) :
    AbelianLike G y := by
  obtain ⟨_,_,_,_,_,d',⟨M,ml,mr,hm⟩,emb⟩ := s
  exact ⟨_,_,_,_,_,d',⟨M,ml,mr, realOrbit_trans hm (M.left.realOrbit_push d.hodge.mem h)⟩,emb⟩

/-! ## Conjugation of data -/

section Conj
variable {a : GL n ℂ} {L : Subgroup (GL n ℂ)}

lemma conj_mem (a) {b} (hb : b ∈ G) : MulAut.conj a b ∈ conjugateGroup G a :=
  ⟨_,hb,rfl⟩

lemma conj_mono (a) (h : G ≤ L) : conjugateGroup G a ≤ conjugateGroup L a :=
  Subgroup.map_mono h

@[simp] lemma conj_cancel : conjugateGroup (conjugateGroup G a) a⁻¹ = G := by
  refine le_antisymm (conjugateGroup_inv_le _ _) (fun x hx => ?_)
  simpa [mul_assoc] using conj_mem a⁻¹ (conj_mem a hx)

@[simp] lemma conj_cancel' : conjugateGroup (conjugateGroup G a⁻¹) a = G := by
  simpa only [inv_inv] using (conj_cancel (G := G) (a := a⁻¹))

lemma conj_self (ha : a ∈ G) : conjugateGroup G a = G :=
  le_antisymm (conjugateGroup_le ha le_rfl)
    (by simpa using conj_mono a (conjugateGroup_le (G.inv_mem ha) le_rfl))

lemma conj_comm : conjugateGroup ⁅G,L⁆ a = ⁅conjugateGroup G a,conjugateGroup L a⁆ :=
  Subgroup.map_commutator G L (MulAut.conj a).toMonoidHom

lemma conj_closed (a) (h : ZClosed (G : Set (GL n ℂ))) :
    ZClosed (conjugateGroup G a : Set (GL n ℂ)) :=
  h.map (f := (MulAut.conj a).toMonoidHom) (regular_mulAut_conj a)

lemma conj_rat (ha : IsRationalPoint ℚ a) (h : DefinedOver ℚ (G : Set (GL n ℂ))) :
    DefinedOver ℚ (conjugateGroup G a : Set (GL n ℂ)) :=
  h.map (f := (MulAut.conj a).toMonoidHom) (fun σ h _ => by simp [twist_mul, twist_inv, ha σ h])

lemma conj_as_range (a) :
    conjugateGroup G a = ((MulAut.conj a).toMonoidHom.comp G.subtype).range := by
  rw [MonoidHom.range_comp,G.range_subtype]; rfl

lemma QRed.conj (d : QRed G) (ha : IsRationalPoint ℚ a) : QRed (conjugateGroup G a) := by
  rw [conj_as_range]
  refine d.range ((regular_mulAut_conj a).comp regular_subtype_val) ?_
  intro σ h x hx hx'
  simp [twist_mul,twist_inv,ha σ h]

lemma mt_conj_le (ha : IsRationalPoint ℚ a) :
    mt (conjH a x) ≤ conjugateGroup (mt x) a :=
  mt_le (conj_closed _ closed_mt) (conj_rat ha rational_mt) (fun s => conj_mem _ (mem_mt x s))

lemma mt_conj (ha : IsRationalPoint ℚ a) :
    mt (conjH a x) = conjugateGroup (mt x) a :=
  le_antisymm (mt_conj_le ha) (by simpa using conj_mono a (mt_conj_le (x := conjH a x) ha.inv))

lemma mt_conj_torus (ha : IsRationalPoint ℚ a) (t : IsTorus (mt x)) :
    IsTorus (mt (conjH a x)) := by
  rw [mt_conj ha,conj_as_range]
  exact t.range _ ((regular_mulAut_conj a).comp regular_subtype_val)

lemma HodgeMap.conj (hx : HodgeMap G x) (ha : IsRationalPoint ℝ a) :
    HodgeMap (conjugateGroup G a) (conjH a x) where
  mem s := conj_mem a (hx.mem s)
  map_one := by simp [conjH,hx.map_one]
  map_mul s t := by simp [conjH,hx.map_mul,mul_assoc]
  regular := (regular_mulAut_conj a).comp hx.regular
  real s := by simp [conjH,hx.real,twist_mul,twist_inv,real_point.mp ha]

lemma Grades.conj (hx : Grades G x) (a) :
    Grades (conjugateGroup G a) (conjH a x) := by
  intro A hA hn p q he
  apply hx _ (conj_mem_lieOf_of_mapsTo
    (fun _ h => conjugateGroup_inv_le _ _ (conj_mem a⁻¹ h)) hA) _ p q
  · intro s
    have := congrArg (fun B => (a⁻¹).val * B * a.val) (he s)
    simpa [conjH,mul_assoc] using this
  · intro h
    apply hn
    simpa [mul_assoc] using congrArg (fun B => a.val * B * (a⁻¹).val) h

lemma Cartan.conj (hx : Cartan G x) (ha : IsRationalPoint ℝ a) :
    Cartan (conjugateGroup G a) (conjH a x) := by
  let f := MulAut.conj a
  constructor
  · change f _ * f _ ∈ _
    rw [← map_mul]
    refine mem_subgroupCenter.mpr ⟨conj_mem a (subgroupCenter_le _ hx.1),?_⟩
    rintro _ ⟨g,hg,rfl⟩
    change f g * _ = _ * f g
    rw [← map_mul, ← map_mul, (mem_subgroupCenter.mp hx.1).2 g hg]
  · rw [← conj_comm]
    have hf : Continuous f := show Continuous (fun g => a * g * a⁻¹) by fun_prop
    refine (congrArg IsCompact ?_).mp (hx.2.image hf)
    ext u
    obtain ⟨v,rfl⟩ := f.surjective u
    have he : twist cc (f v) = f (twist cc v) := by
      simp [f,twist_mul,twist_inv,real_point.mp ha]
    rw [f.injective.mem_set_image]
    simp only [mem_ofPred,he]
    rw [show conjH a x deligneI = f _ from rfl, ← map_inv, ← map_mul, ← map_mul, f.injective.eq_iff]
    exact and_congr f.injective.mem_set_image.symm Iff.rfl

lemma NoTrivial.conj (hx : NoTrivial G x) (ha : IsRationalPoint ℚ a) :
    NoTrivial (conjugateGroup G a) (conjH a x) := by
  intro K h hc hr hn hm
  have hh : ⁅G,G⁆ ≤ conjugateGroup K a⁻¹ := by
    refine hx _ (by simpa using conj_mono a⁻¹ h) (conj_closed _ hc) (conj_rat ha.inv hr) ?_ ?_
    · rw [Subgroup.le_normalizer_iff_commutator_le_right] at hn ⊢
      simpa [conj_comm] using conj_mono a⁻¹ hn
    · intro s
      simpa [conjH,mul_assoc] using conj_mem a⁻¹ (hm s)
  simpa [conj_comm] using conj_mono a hh

lemma NoTrivial.inner (hx : NoTrivial G x) (ha : a ∈ G) :
    NoTrivial G (conjH a x) := by
  intro K h hc hr hn hm
  exact hx _ h hc hr hn (fun s => (Subgroup.mem_normalizer_iff.mp (hn ha) _).mpr (hm s))

lemma Datum.conj (d : Datum G x) (ha : IsRationalPoint ℚ a) :
    Datum (conjugateGroup G a) (conjH a x) :=
  ⟨d.qred.conj ha, d.hodge.conj (ha.of_rat ℝ), d.grades.conj _, d.cartan.conj (ha.of_rat ℝ),
    d.noTrivial.conj ha⟩

lemma Datum.orbit (d : Datum G x) (hy : y ∈ realOrbit G x) : Datum G y := by
  obtain ⟨a,ha,hr,rfl⟩ := hy
  exact ⟨d.qred,conj_self ha ▸ d.hodge.conj hr, conj_self ha ▸ d.grades.conj a,
    conj_self ha ▸ d.cartan.conj hr,d.noTrivial.inner ha⟩

end Conj

end OAI.NumberTheory.Transcendence.MixedTate.Jets
