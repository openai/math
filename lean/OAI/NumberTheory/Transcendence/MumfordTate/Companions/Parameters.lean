module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.Component
public import OAI.NumberTheory.Transcendence.MumfordTate.Companions.Descent
public import OAI.NumberTheory.Transcendence.Groups.Lie.Theory
import OAI.NumberTheory.Transcendence.Groups.Tangent.Subgroup


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Companions

open Matrix Groups
open Function (Injective Surjective Bijective)

variable {K k : IntermediateField ℚ ℂ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

namespace Rigidity

variable {H L : Subgroup (GL n ℂ)}

/-- Transporter by conjugation. -/
def T (H L : Subgroup (GL n ℂ)) : Set (GL n ℂ) :=
  {g | ∀ x ∈ H, g * x * g⁻¹ ∈ L}

lemma closed (hc : ZClosed (L : Set (GL n ℂ))) : ZClosed (T H L) := by
  unfold T
  simp_rw [Set.ofPred_forall]
  exact zClosed_iInter fun _ => zClosed_iInter fun _ =>
    hc.preimage ((regular_id.mul regular_const).mul regular_inv)

lemma defined (hh : DefinedOver k (H : Set (GL n ℂ)))
    (hl : DefinedOver k (L : Set (GL n ℂ))) :
    DefinedOver k (T H L) := by
  intro σ hσ g hg x hx
  have h := hl σ hσ (hg _ (hh _ hσ.symm hx))
  rwa [twist_mul, twist_mul, twist_inv, twist_twist_symm] at h

def map (h : H ≤ L) :
    zIdentityComponent L × Subgroup.centralizer (H : Set (GL n ℂ)) → (T H L) :=
  fun p => ⟨p.1.val * p.2.val, by
    intro x hx
    have e := Subgroup.mem_centralizer_iff.mp p.2.prop x hx
    have m := zIdentityComponent_le L p.1.prop
    rw [mul_assoc _ p.2.val, ← e, ← mul_assoc, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
    exact mul_mem (mul_mem m (h hx)) (inv_mem m)⟩

lemma regular_map (h : H ≤ L) : Regular (map h) :=
  (regular_fst.subtype_val.mul regular_snd.subtype_val).subtype_mk _

def ad (H : Subgroup (GL n ℂ)) : Representation ℂ H (Matrix n n ℂ) where
  toFun g := {
    toFun x := g.val.val * x * (g.val⁻¹).val
    map_add' := by simp [mul_add, add_mul]
    map_smul' := by simp
  }
  map_one' := by
    refine LinearMap.ext fun x => ?_
    change (1 : Matrix n n ℂ) * x * 1 = x
    rw [one_mul, mul_one]
  map_mul' g h := by
    refine LinearMap.ext fun x => ?_
    change (g.val.val * h.val.val) * x * ((g.val * h.val)⁻¹).val =
      g.val.val * (h.val.val * x * (h.val⁻¹).val) * (g.val⁻¹).val
    rw [_root_.mul_inv_rev, Units.val_mul]
    simp only [mul_assoc]

lemma regular_ad (H : Subgroup (GL n ℂ)) : CoeffRegular (ad H) :=
  fun _ => ((regular_subtype_val.units_val.mul regular_const).mul
    regular_subtype_val.inv.units_val).vMatrix

lemma difference (h : H ≤ L) {e : T H L} (he : e.val = 1) (D : ZTangent e) (x : H) :
    let a := D.deriv (fun g => g.val.val)
    ad H x a - a ∈ lieOf L := by
  let y := x.val
  let f (g : T H L) := y * g.val * y⁻¹ * g.val⁻¹
  have df : D.deriv (fun g => (f g).val) ∈ lieOf L := by
    refine deriv_mem_lieOf (f := f) (((regular_const.mul regular_subtype_val).mul
      regular_const).mul regular_subtype_val.inv) ?_ ?_ D
    · intro g
      dsimp [f]
      rw [mul_assoc y, mul_assoc y]
      exact mul_mem (h x.prop) (g.prop _ (inv_mem x.prop))
    · simp [f, he]
  have reg : Regular (fun g : T H L => g.val) := regular_subtype_val
  have p := reg.units_val.vMatrix
  have q := reg.inv.units_val.vMatrix
  change D.deriv (fun g => y.val * g.val.val * (y⁻¹).val * (g.val⁻¹).val) ∈ _ at df
  rw [D.deriv_mul ((vRegular_const.mul p).mul vRegular_const) q,
    D.deriv_units_inv p q, D.deriv_mul_const (vRegular_const.mul p),
    D.deriv_const_mul p, he] at df
  intro a
  change y.val * a * (y⁻¹).val - a ∈ lieOf L
  simpa [sub_eq_add_neg] using df

lemma ext_tangent {g : T H L} (D E : ZTangent g)
    (h : D.deriv (fun x => x.val.val) = E.deriv (fun x => x.val.val)) :
    D = E := by
  apply zInducing_subtype_val.dmapTo_injective rfl
  apply ZTangent.deriv_gl_injective
  change ZTangent.deriv _ Units.val = ZTangent.deriv _ Units.val
  rw [D.dmapTo_deriv _ _ regular_units_val.vMatrix, E.dmapTo_deriv _ _ regular_units_val.vMatrix]
  exact h

attribute [local instance 100] LieRing.ofAssociativeRing

lemma surjective (h : H ≤ L) (hr : Reductive H) :
    Surjective ((regular_map h).dmap (1, 1)) := by
  intro D
  let a := D.deriv (fun g => g.val.val)
  have hs : RepStable (ad H) (lieOf L).toSubmodule :=
    fun g _ hx => conj_mem_lieOf (h g.prop) hx
  obtain ⟨w, hw, he⟩ := hr.exists_fixed_mod (regular_ad H) hs a
    (difference h (show (map h (1, 1)).val = 1 from one_mul _) D)
  obtain ⟨F, hf⟩ : w ∈ lieOf (Subgroup.centralizer (H : Set (GL n ℂ))) :=
    (mem_lieOf_centralizer _ _).mpr (fun _ hx => he ⟨_, hx⟩)
  obtain ⟨E, hd⟩ : a - w ∈ lieOf (zIdentityComponent L) := by
    rw [lieOf_component, ← neg_sub]
    exact (lieOf L).neg_mem hw
  change F.deriv _ = w at hf
  change E.deriv _ = a - w at hd
  refine ⟨E.prod F, ext_tangent _ _ ?_⟩
  rw [Regular.dmap, ZTangent.dmapTo_deriv _ _ _ regular_subtype_val.units_val.vMatrix,
    E.deriv_prod F (regular_map h).subtype_val.units_val.vMatrix]
  simp only [map, Subgroup.coe_one, mul_one, one_mul]
  rw [hd, hf, sub_add_cancel]
  rfl

/-- The orbit meets any Zariski-dense subset, in particular the
rational points of a qbar-form. Here we use a right translate of the
transporter as that form. -/
lemma meet [TangentTheory] (h : H ≤ L) (hr : Reductive H) (hL : Target L)
    {H' : Subgroup (GL n ℂ)} (hd : DefinedOver qbar (H' : Set (GL n ℂ)))
    {a : GL n ℂ} (ha : ∀ g, g * a ∈ T H' L ↔ g ∈ T H L) :
    ∃ p, (map h p).val * a ∈ T H' L ∧ IsRationalPoint qbar ((map h p).val * a) := by
  have := hL.closed.zIdentityComponent.affine_subgroup
  have := (zClosed_centralizer (H : Set (GL n ℂ))).affine_subgroup
  have := (closed (H := H) hL.closed).affine
  obtain ⟨v, hv, ⟨x, hx⟩, hv'⟩ :=
    (regular_map h).exists_zOpen_of_surjective_dmap _ (surjective h hr)
  obtain ⟨u, hu, rfl⟩ := zInducing_subtype_val.zOpen_iff.mp hv
  obtain ⟨y, hy, s, ry⟩ := exists_sp_open
    (hu.preimage (regular_id.mul (regular_const (y := a⁻¹))))
    (show x.val * a * a⁻¹ ∈ u from by rw [mul_inv_cancel_right]; exact hx)
  have my : y ∈ T H' L := s.closed (closed hL.closed)
    (fun σ hσ => defined hd hL.defined σ hσ ((ha _).mpr x.prop))
  have z : y * a⁻¹ ∈ T H L := (ha _).mp ((inv_mul_cancel_right y a).symm ▸ my)
  obtain ⟨p, ep⟩ := @hv' ⟨_, z⟩ hy
  have ey : (map h p).val * a = y := by rw [ep]; exact inv_mul_cancel_right _ _
  exact ⟨p, by rw [ey]; exact my, by rw [ey]; exact ry⟩

variable {I : Type} {A B : Fam I n}

lemma mem_iff (hL : Target L) {a : GL n ℂ} :
    a ∈ T A.hull L ↔ (A.conj a).Lands L := by
  let f := (MulAut.conj a).toMonoidHom
  have hf : Regular f := (regular_const.mul regular_id).mul regular_const
  exact (Fam.lands_iff (A := A) (hL.closed.comap hf)).symm

/-- Descent of conjugator up to connected conjugacy. -/
lemma rationalize [TangentTheory] (hL : Target L)
    (hr : Reductive B.hull) (hb : B.Lands L)
    (hd : DefinedOver qbar (A.hull : Set (GL n ℂ)))
    (e : A.Iso ⊤ B) :
    ∃ b : GL n ℂ, IsRationalPoint qbar b ∧ Related ⊤ L B (A.conj b) := by
  obtain ⟨a, -, ea⟩ := Fam.iso_iff_conj.mp e
  have shift (g) : g * a ∈ T A.hull L ↔ g ∈ T B.hull L := by
    rw [mem_iff hL, mem_iff hL, Fam.conj_mul, ea]
  obtain ⟨⟨x, y⟩, -, rat⟩ := meet ((Fam.lands_iff hL.closed).mp hb) hr hL hd shift
  have fixed : B.conj y.val = B := by
    funext i
    exact mul_inv_eq_iff_eq_mul.mpr ((Subgroup.mem_centralizer_iff.mp y.prop (B i)
      (subset_zSubgroupClosure _ (Set.mem_range_self i))).symm)
  exact ⟨x.val * y.val * a, rat, x.val, x.prop, isRationalPoint_top _,
    by rw [Fam.conj_mul A, ea, Fam.conj_mul, fixed]⟩

end Rigidity

variable {geo gen : Pred K} {p : Nat.Primes}
variable {L : Subgroup (GL n ℂ)} {M : Subgroup (GL m ℂ)}

theorem Base.correspondence [StructureTheory] [TangentTheory] [Chevalley]
    (b : Base geo gen) (j : Idn p) (hL : Target L) :
    ParameterCorrespondence geo gen j L where
  restriction h := h.obj.localParam b h.lands _
  injective h h' := h.obj.of_red.related_realize b.toContext hL h'.obj.of_red j
  surjective h := by
    obtain ⟨B, hb, hl, rfl⟩ := h.lift b hL
    have c := b.toContext
    obtain ⟨A, ha, e⟩ := hb.descend c
    obtain ⟨g, rg, hr⟩ := Rigidity.rationalize hL (hb.reductive c) hl
      (ha.of_red.defined_hull c) e
    refine ⟨_, ⟨ha.conj c.redCtx rg, hr.lands hl⟩, ?_⟩
    obtain ⟨x, hx, rx, ex⟩ := hr.symm
    exact ⟨x, hx, rx, congrArg (fun W => Fam.realize W j) ex⟩
  geometric _ hf hi _ hl := origin_along_iff b hL.closed hl hf hi
  global_conj := Global.conj b.toContext
  local_conj := LocalParam.conj b hL

/-! ## Products -/

lemma zIdentityComponent_prod :
    zIdentityComponent (L.prod M) =
      (zIdentityComponent L).prod (zIdentityComponent M) := by
  apply le_antisymm
  · have hl : (L.prod M).map (MonoidHom.fst _ _) ≤ L := by
      rintro _ ⟨_, h, rfl⟩; exact h.1
    have hm : (L.prod M).map (MonoidHom.snd _ _) ≤ M := by
      rintro _ ⟨_, h, rfl⟩; exact h.2
    exact fun _ h =>
      ⟨zIdentityComponent_mono hl
        (regular_monoidHom_fst.map_zIdentityComponent_le _ ⟨_, h, rfl⟩),
       zIdentityComponent_mono hm
        (regular_monoidHom_snd.map_zIdentityComponent_le _ ⟨_, h, rfl⟩)⟩
  · exact ZConnected.le_zIdentityComponent
      ((zConnected_zIdentityComponent L).prod (zConnected_zIdentityComponent M))
      (Subgroup.prod_mono (zIdentityComponent_le L) (zIdentityComponent_le M))

lemma Target.prod (hl : Target L) (hm : Target M) : Target (prodTarget L M) :=
  ⟨(hl.closed.prod_subgroup hm.closed).map regular_glSum,
    (hl.defined.prod_subgroup hm.defined).map (equivariant_glSum _)⟩

lemma zIdentityComponent_prodTarget (hl : Target L) (hm : Target M) :
    zIdentityComponent (prodTarget L M) =
      prodTarget (zIdentityComponent L) (zIdentityComponent M) := by
  unfold prodTarget
  rw [← regular_glSum.map_zIdentityComponent (hl.closed.prod_subgroup hm.closed),
    zIdentityComponent_prod]

section Products
variable {I : Type} {U U' : Fam I n} {V V' : Fam I m}

lemma Fam.sum_inj :
    U.sum V = U'.sum V' ↔ U = U' ∧ V = V' := by
  simp only [funext_iff, Fam.sum, glSum_injective.eq_iff, Prod.mk.injEq, forall_and]

lemma Fam.conj_sum (x : GL n ℂ) (y : GL m ℂ) :
    (U.sum V).conj (glSum (x, y)) = (U.conj x).sum (V.conj y) := by
  funext i
  rw [Fam.conj, Fam.sum, ← map_inv, ← map_mul, ← map_mul]
  rfl

lemma Fam.Lands.split {W : Fam I (n ⊕ m)} (h : W.Lands (prodTarget L M)) :
    ∃ (U : Fam I n) (V : Fam I m), U.sum V = W := by
  choose p _ e using h
  exact ⟨_, _, funext e⟩

lemma Fam.lands_sum :
    (U.sum V).Lands (prodTarget L M) ↔ U.Lands L ∧ V.Lands M := by
  constructor
  · intro h
    have hh (i) : (U i, V i) ∈ L.prod M := by
      obtain ⟨z, hz, e⟩ := h i
      exact (glSum_injective e) ▸ hz
    exact ⟨fun i => (hh i).1, fun i => (hh i).2⟩
  · rintro ⟨h, h'⟩ i
    exact ⟨(U i, V i), ⟨h i, h' i⟩, rfl⟩

lemma rat_glSum (x : GL n ℂ) (y : GL m ℂ) :
    IsRationalPoint k (glSum (x, y)) ↔ IsRationalPoint k x ∧ IsRationalPoint k y := by
  simp only [IsRationalPoint, twist_glSum, glSum_injective.eq_iff, Prod.mk.injEq, forall_and]

lemma related_prodTarget (hl : Target L) (hm : Target M) :
    Related k (prodTarget L M) (U.sum V) (U'.sum V') ↔
      Related k L U U' ∧ Related k M V V' := by
  rw [Related, zIdentityComponent_prodTarget hl hm]
  constructor
  · rintro ⟨_, ⟨⟨x, y⟩, h, rfl⟩, r, e⟩
    rw [rat_glSum] at r
    rw [Fam.conj_sum, Fam.sum_inj] at e
    exact ⟨⟨x, h.1, r.1, e.1⟩, y, h.2, r.2, e.2⟩
  · rintro ⟨⟨x, h, r, rfl⟩, y, h', r', rfl⟩
    exact ⟨_, ⟨(x, y), ⟨h, h'⟩, rfl⟩, (rat_glSum ..).mpr ⟨r, r'⟩, Fam.conj_sum x y⟩

end Products

lemma obj_sum (ctx : Context geo) (U : Fam (Tag K) n) (V : Fam (Tag K) m) :
    Obj geo k (U.sum V) ↔ Obj geo k U ∧ Obj geo k V :=
  ⟨fun h =>
    ⟨h.of_sub ctx (U.sum_inl V k) minj_matInl, h.of_sub ctx (U.sum_inr V k) minj_matInr⟩,
   fun ⟨h, h'⟩ => h.sum ctx h'⟩

theorem Base.products [StructureTheory] [Chevalley]
    (b : Base geo gen) (hl : Target L) (hm : Target M) :
    ProductConclusions geo gen L M where
  target := hl.prod hm
  lands _ := Fam.Lands.split
  related_iff _ _ _ _ := related_prodTarget hl hm
  global_iff U V := by
    constructor
    · rintro ⟨ho, hl⟩
      rw [obj_sum b.toContext.redCtx] at ho
      rw [Fam.lands_sum] at hl
      exact ⟨⟨ho.1, hl.1⟩, ⟨ho.2, hl.2⟩⟩
    · rintro ⟨⟨hu, hlu⟩, ⟨hv, hlv⟩⟩
      exact ⟨hu.sum b.toContext.redCtx hv, Fam.lands_sum.mpr ⟨hlu, hlv⟩⟩
  local_iff j r s := by
    constructor
    · intro h
      obtain ⟨W, hw, lw, e⟩ := h.lift b (hl.prod hm)
      obtain ⟨U, V, rfl⟩ := lw.split
      rw [obj_sum b.toContext.redCtx] at hw
      rw [Fam.lands_sum] at lw
      obtain ⟨rfl, rfl⟩ := Fam.sum_inj (U := U.realize j) (V := V.realize j) |>.mp e
      exact ⟨hw.1.localParam b lw.1 j, hw.2.localParam b lw.2 j⟩
    · rintro ⟨h, h'⟩
      obtain ⟨_, hu, lu, rfl⟩ := h.lift b hl
      obtain ⟨_, hv, lv, rfl⟩ := h'.lift b hm
      exact (hu.sum b.toContext.redCtx hv).localParam b (Fam.lands_sum.mpr ⟨lu, lv⟩) j

variable {ι : Type} [Finite ι] {d : ι → FI}

lemma simultaneous (ctx : Context geo) {U : ∀ i, Fam (Tag K) (d i)}
    (h : ∀ i, Obj geo k (U i)) :
    ∃ (n : FI) (X : Sys K n), geo X ∧ ∀ i, ∃ f, Presents k X (U i) f := by
  suffices ∀ s : Set ι, s.Finite → ∃ (n : FI) (X : Sys K n), geo X ∧
      ∀ i ∈ s, ∃ f, Presents k X (U i) f by
    simpa using this _ Set.finite_univ
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨.of _, _, ctx.closed.unit, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨_, X, hx, f, hf⟩ := h a
    obtain ⟨_, Y, hy, h⟩ := ih
    have hz := ctx.closed.sum hx hy
    obtain ⟨l, r⟩ := sum_upper X Y
    refine ⟨.of _, _, hz, ?_⟩
    rintro i (rfl|hi)
    · exact ⟨_, hf.pull (ctx.projection hz hx l)⟩
    obtain ⟨_, hg⟩ := h i hi
    exact ⟨_, hg.pull (ctx.projection hz hy r)⟩

theorem Context.joint [StructureTheory] (ctx : Context geo) (j : Idn p)
    (U : ∀ i, Fam (Tag K) (d i)) (h : ∀ i, Obj (red geo) qbar (U i)) :
    JointConclusion geo j U where
  simultaneous := simultaneous ctx.redCtx h
  closure hx f hf c := by
    let r := MonoidHom.pi fun i => (MulAut.conj (c i)).toMonoidHom.comp (f i)
    have hr : Regular r := regular_pi fun i => (regular_mulAut_conj _).comp (hf i).reg
    rw [← show (fun i => code _ (f i)) = U from funext (fun i => (hf i).eq)]
    exact zClosure_range_gal (ctx.arith hx) hr j

/-! ## Components -/

section Components

private lemma coset_symm {G : Type} [Group G] {S : Subgroup G} {x y : G}
    (h : x⁻¹ * y ∈ S) : y⁻¹ * x ∈ S := by simpa using inv_mem h

private lemma coset_trans {G : Type} [Group G] {S : Subgroup G} {x y z : G}
    (h : x⁻¹ * y ∈ S) (h' : y⁻¹ * z ∈ S) : x⁻¹ * z ∈ S := by
  simpa only [mul_assoc, mul_inv_cancel_left] using mul_mem h h'

variable {X : Sys K n}

lemma comp_std (h : X.ArithmeticComparison) (j : Idn p) (g) :
    ((tags X).realize j g)⁻¹ * X.rho p g ∈ zIdentityComponent X.group := by
  obtain ⟨σ, e⟩ := (j.toStd_realize h.etale g).exists
  rw [← e]
  exact h.twists (realize_mem h.etale _ _) σ

variable [NumberField K] {q : Nat.Primes}

lemma comp_realize (h : X.Comparison) (j : Idn p) (j' : Idn q) (g) :
    ((tags X).realize j g)⁻¹ * (tags X).realize j' g ∈ zIdentityComponent X.group := by
  have same := h.same_component p q g
  rw [h.component (X.rho_mem_group p g), h.mt_eq] at same
  exact coset_trans (comp_std h.toArithmeticComparison j g)
    (coset_trans same (coset_symm (comp_std h.toArithmeticComparison j' g)))

lemma comp_kernel (h : X.Comparison) (j : Idn p) (g : GK K) :
    (tags X).realize j g ∈ zIdentityComponent X.group ↔ g.val ∈ GK X.componentField := by
  rw [← h.kernel p, h.mt_eq,
    ← (zIdentityComponent _).mul_mem_cancel_right (comp_std h.toArithmeticComparison j g),
    mul_inv_cancel_left]

omit [NumberField K] in
lemma comp_hits (h : X.Comparison) (j : Idn p) {x} (hx : x ∈ X.group) :
    ∃ g, ((tags X).realize j g)⁻¹ * x ∈ zIdentityComponent X.group := by
  obtain ⟨g, hg⟩ := h.hits_component hx p
  rw [h.component hx, h.mt_eq] at hg
  exact ⟨g, coset_trans (comp_std h.toArithmeticComparison j g) (coset_symm hg)⟩

end Components

/-- Bundle of inputs from G (fixed generators over K). -/
structure Setting [NumberField K] (spaces : GeoPred)
    (t : Sys ⊥ Unit) (gen : Pred K) : Prop where
  basic : G.Basic spaces t
  comparison : ComparisonAll spaces
  generates : gen.Generate = spaces K

variable [NumberField K] {spaces : GeoPred} {t : Sys ⊥ Unit}

namespace Setting

variable (s : Setting spaces t gen)
include s

lemma base : Base (spaces K) gen where
  closed := s.basic.tens K
  arith hx := (s.comparison _ hx).toArithmeticComparison
  generates := s.generates

lemma comp_object {U : Fam (Tag K) n} (h : Obj (spaces K) k U)
    {q : Nat.Primes} (j : Idn p) (j' : Idn q) (g) :
    (U.realize j g)⁻¹ * U.realize j' g ∈ zIdentityComponent U.hull := by
  obtain ⟨_, X, hx, f, hf⟩ := h
  obtain rfl := hf.eq
  have hc := s.comparison X hx
  rw [hull_code hc.toArithmeticComparison hf.reg]
  exact hf.reg.map_zIdentityComponent_le_range
    ⟨(tagPt X (.gal j g))⁻¹ * tagPt X (.gal j' g), by
      change (tagPt X _).val⁻¹ * (tagPt X _).val ∈ zIdentityComponent X.group
      rw [tagPt_gal_eq hc.etale, tagPt_gal_eq hc.etale]
      exact comp_realize hc j j' g, by rw [map_mul, map_inv]; rfl⟩

lemma comp_param {U : Fam (Tag K) n} (hL : Target L)
    (hu : Global (spaces K) L U) {q : Nat.Primes} (j : Idn p) (j' : Idn q)
    {r} (hr : Related ⊤ L (U.realize j) r) (g) :
    (U.realize j' g)⁻¹ * r g ∈ zIdentityComponent L := by
  refine coset_trans
    (zIdentityComponent_mono ((Fam.lands_iff hL.closed).mp hu.lands)
      (s.comp_object hu.obj.of_red j' j g)) ?_
  obtain ⟨a, ha, -, rfl⟩ := hr
  have m : (U.realize j g)⁻¹ ∈ L := inv_mem (hu.lands _)
  have h := (Subgroup.mem_normalizer_iff.mp (le_normalizer_zIdentityComponent L m) _).mp ha
  rw [inv_inv] at h
  rw [Fam.conj, ← mul_assoc, ← mul_assoc]
  exact mul_mem h (inv_mem ha)

lemma cofinal [TangentTheory] (E : IntermediateField ℚ ℂ) [NumberField E] :
    ∃ (m : FI) (X : Sys K m), red (spaces K) X ∧
      ∀ {p : Nat.Primes} (j : Idn p) (g : GK K),
        (tags X).realize j g ∈ zIdentityComponent X.group → g.val ∈ GK E := by
  obtain ⟨m, A, ha, h⟩ := s.basic.artin E
  let X : Sys K m := A.base bot_le
  have hx : spaces K X := s.basic.base ha _
  have hc := s.comparison X hx
  have : Finite X.group := by
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    refine (h.finite p).subset (t := (X.group : Set (GL m ℂ))) ?_
    rw [← hc.etGroup_eq p]
    exact hc.etale.etGroup_subset (zClosed_of_finite (h.finite p))
      (fun g => Set.mem_range_self _)
  refine ⟨m, X, ⟨hx, reductive_of_finite _⟩, ?_⟩
  have le : zIdentityComponent X.group ≤ ⊥ := by
    have th := X.zClosed_group.lieAPI
    rw [← th.lieOf_le_iff zClosed_subgroup_bot, th.lieOf_bot_iff.mpr inferInstance]
    exact bot_le
  intro p j g hg
  rw [comp_kernel hc, ← hc.kernel p, hc.mt_eq] at hg
  exact h.mem_GK p _ (le hg)

lemma components [TangentTheory] : ComponentConclusions (spaces K) where
  independent hx := comp_realize (s.comparison _ hx)
  hits hx := comp_hits (s.comparison _ hx)
  kernel hx := ⟨_, (s.comparison _ hx).numberField,
    fun j g => (comp_kernel (s.comparison _ hx) j g).mpr⟩
  cofinal := s.cofinal
  compatible hl := fun h _ _ j => s.comp_param hl h j

theorem parameters [StructureTheory] [Chevalley] [TangentTheory] :
    ParameterConclusions (spaces K) gen where
  redAdequacy := s.base.toContext.redAdequacy
  equivalence _ := related_equivalence
  correspondence j := s.base.correspondence j
  components := s.components
  products := s.base.products
  joint j := s.base.toContext.joint j

end Setting

end OAI.NumberTheory.Transcendence.MumfordTate.Companions
