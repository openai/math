module

public import OAI.NumberTheory.Transcendence.MumfordTate.HigherPeriods.Spec
public import OAI.NumberTheory.Transcendence.MumfordTate.G.TheoremG
import OAI.NumberTheory.Transcendence.MumfordTate.Companions.Tags
import OAI.NumberTheory.Transcendence.MumfordTate.Companions.Restriction
import OAI.NumberTheory.Transcendence.Groups.RSys.ISum
import OAI.NumberTheory.Transcendence.Groups.Group.Descent
import OAI.NumberTheory.Transcendence.Groups.RSys.RegularBlock
import OAI.NumberTheory.Transcendence.Groups.Affine.Locus
import OAI.NumberTheory.Transcendence.Groups.Affine.Fiber
import OAI.NumberTheory.Transcendence.Groups.Group.Dimension


noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.HigherPeriods

open Groups Matrix
open Function (Injective Surjective Bijective)

open Companions

variable {K : IntermediateField ℚ ℂ} {ℓ : Nat.Primes} {j : Idn ℓ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {I : Type} [Fintype I] {N : I → FI}
variable {geo : Companions.Pred K}

/-! ## Coverage of all embeddings and bases -/

lemma coverage (ctx : Context geo) (ht : geo (tateSys.base bot_le)) : Coverage geo where
  idns := idnSupply
  restriction _ _ := ctx.resAdequacy
  component {E _ d n} b e {_ X} hx := by
    have hs : Surjective (pick b n e).mulVec := by
      intro v
      exact ⟨slot b n e *ᵥ v, by rw [mulVec_mulVec, pick_slot, one_mulVec]⟩
    constructor
    · have hr : Respects b X.P.val := fun x => (X.dR_eq_iff X).mp (hx.normalized x)
      let p := (hr.unit e X.P.isUnit).unit
      have hp : Component b e X p := hr.pick_mul e
      exact ⟨p, hp, fun _ h => Units.ext (mat_cancel_right hs (h.symm.trans hp))⟩
    intro p hp ℓ j j' hj
    have hq : IsRationalPoint qbar (pick b n e) := by
      intro σ hσ
      refine (map_pick b σ.toRingHom e).trans (congrArg _ (RingHom.ext fun x => ?_))
      have h : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral _
      exact hσ ⟨e x, mem_algebraicClosure_iff.mpr (h.map e.toRatAlgHom).isAlgebraic⟩
    refine ⟨.of _, X, hx.geometric, _, _, hs, hq, hq, ?_, hp⟩
    intro g
    let σ := j'.symm.trans j
    have he : twist σ (pick b n (algebraMap E ℂ)) = pick b n e := by
      refine (map_pick b σ.toRingHom _).trans (congrArg _ (RingHom.ext fun x => ?_))
      change j (j'.coeff E x) = _
      rw [hj]
      exact j.apply_symm_apply _
    have t : twist σ (((tags X).realize j' g).val) = ((tags X).realize j g).val := by
      change (twist σ ((tags X).realize j' g)).val = _
      rw [twist_realize_tags, show j'.trans σ = j from RingEquiv.ext
        fun x => congrArg j (j'.symm_apply_apply x)]
    rw [← he, ← t, ← twist_matrix_mul]
    erw [hx.projects (.gal j' g), twist_matrix_mul]
    rfl
  bases {_} _ {_ _ _ B D} hp hB hD := by
    obtain ⟨m,X,hx,b,d,hs,hb,hd,hi,he⟩ := hp
    refine ⟨m, X, hx, _, _, msurj_mul (msurj_gl B) hs,
      (isRationalPoint_gl_iff.mp hB).mat_mul hb, (isRationalPoint_gl_iff.mp hD).mat_mul hd, ?_, ?_⟩
    · intro g
      rw [Units.val_mul, Matrix.mul_assoc, hi, Matrix.mul_assoc, ← Matrix.mul_assoc (B⁻¹).val,
        Units.inv_mul, Matrix.one_mul, Units.val_mul, Matrix.mul_assoc]
    · rw [Units.val_mul, Matrix.mul_assoc, he, Matrix.mul_assoc, ← Matrix.mul_assoc (B⁻¹).val,
        Units.inv_mul, Matrix.one_mul, Units.val_mul, Matrix.mul_assoc]
  tate_case j := by
    let X : Sys K Unit := tateSys.base bot_le
    constructor
    · intro u
      let t : HT := (u⁻¹, 1)
      rw [tate, zClosure_realize (ctx.arith ht)]
      refine ⟨_, X.T_mem_group (.hod t), Units.ext ?_⟩
      change (X.T _).val.det = _
      rw [det_unique]
      change (gl1 (hTate.T t)).val = _
      rw [gl1_hTate_T]
      simp [t]
    · exact ⟨X.P, rfl, .of Unit, X, ht, 1, 1, msurj_gl 1,
        isRationalPoint_one, isRationalPoint_one, Fam.inter_one_iff.mpr rfl, by rw [one_mul, mul_one]⟩

/-! ## To a single stage -/

lemma simultaneous (ctx : Context geo)
    {R : ∀ i, Fam (GK K) (N i)} {P : Tuple N}
    (hp : ∀ i, Period geo j (R i) (P i)) :
    ∃ (m : FI) (X : Sys K m), geo X ∧ ∀ i, QuotientOf j X (R i) (P i) := by
  classical
  choose M X hx hq using hp
  have hs := ctx.closed.iSum hx
  refine ⟨.of _, _, hs, fun i => ?_⟩
  obtain ⟨b,d,hbs,hb,hd,hi,he⟩ := hq i
  have h := RSys.isHom_blockOut X i
  have hr := h.rat.of_rat qbar
  refine ⟨_, _, msurj_mul hbs (msurj_blockOut _ _ i), hb.mat_mul hr, hd.mat_mul hr, ?_, ?_⟩
  · exact fun g => msq_comp (hi g) (((ctx.morphism hs (hx i) _).mpr h).inter _)
  · exact msq_comp he ((RSys.dR_eq_iff ..).mp (RSys.dR_blockOut X i))

section Generic

variable [NumberField K]

abbrev Auto := {σ : GalC // Fixes σ qbar}

/-- Jump wrt qbar, as a point of X.group. -/
def jump (X : Sys K n) (σ : Auto) : X.group :=
  ⟨X.jump σ.val, X.jump_mem_group (σ.property.weaken (nf_le_qbar _))⟩

lemma induce {X : Sys K m} {R : Fam (GK K) n} {P : GL n ℂ}
    (hx : X.ArithmeticComparison) (h : QuotientOf j X R P) :
    ∃ r : X.group →* GL n ℂ, Regular r ∧
      (∀ g, r (tagPt X (.gal j g)) = R g) ∧
      (∀ σ : Auto, r (jump X σ) = P⁻¹ * twist σ.val P) := by
  obtain ⟨b,d,hs,hb,hd,hi,he⟩ := h
  have ht (g) : b * (tagPt X (.gal j g)).val.val = (R g).val * b := by
    rw [tagPt_gal_eq hx.etale]
    exact hi g
  have hc : ∀ g : X.group, MatStable g.val.val b.mulVecLin.ker :=
    dense_gal hx j ((zClosed_matStable _).preimage regular_subtype_val.units_val)
      (fun g => matStable_ker (ht g))
  obtain ⟨r,hr⟩ := exists_desc_gl X.group.subtype hs hc
  change ∀ g, b * g.val.val = (r g).val * b at hr
  refine ⟨r, regular_units_hom _ ?_,
    fun g => Units.ext (mat_cancel_right hs ((hr _).symm.trans (ht g))), ?_⟩
  · obtain ⟨v,hv⟩ := mulVec_surjective_iff_exists_right_inverse.mp hs
    have reg : Regular (fun g : X.group => b * g.val.val * v) :=
      (regular_const.matrix_mul regular_subtype_val.units_val).matrix_mul regular_const
    exact reg.congr fun g => by rw [hr, Matrix.mul_assoc, hv, Matrix.mul_one]
  · rintro ⟨σ,hσ⟩
    apply Units.ext
    apply mat_cancel_right hs
    rw [← hr]
    have h := congrArg (twist σ) he
    rw [twist_matrix_mul, twist_matrix_mul, hb σ hσ, hd σ hσ] at h
    exact msq_mul (msq_inv he) h

lemma mem_jump_closure {A : Type} [Group A] [Preaffine A] [HasSigma A] [RegularMul A]
    (p q : A) :
    q ∈ zClosure (Set.range fun σ : Auto => p⁻¹ * twist σ.val p) ↔
      p * q ∈ zClosureOver qbar {p} := by
  rw [(zInducing_mulLeft p).zClosure_eq, Set.mem_preimage, zClosureOver]
  have e : (p * ·) '' Set.range (fun σ : Auto => p⁻¹ * twist σ.val p) =
      ⋃ σ, ⋃ (_ : Fixes σ qbar), twist σ '' {p} := by
    ext
    simp [Auto, ← Set.range_comp, Function.comp_def, eq_comm]
  rw [e]

variable {X : Sys K m}

lemma closure_jump (hx : X.ComparisonResults) :
    zClosure (Set.range (jump X)) = ((zIdentityComponent X.group).subgroupOf X.group) := by
  erw [zClosure_subtype, ← Set.range_comp]
  ext g
  change g.val ∈ zClosure (Set.range fun σ : Auto => X.P⁻¹ * twist σ.val X.P) ↔ _
  rw [mem_jump_closure, hx.period.generic_qbar, hx.mt_eq,
    Set.mem_ofPred, inv_mul_cancel_left]
  rfl

lemma locus {r : X.group →* Tuple N} (hx : X.ComparisonResults)
    (hr : Regular r) (p : Tuple N) (h : ∀ σ, r (jump X σ) = p⁻¹ * twist σ.val p) :
    ∀ q, q ∈ zClosureOver qbar {p} ↔ p⁻¹ * q ∈ zIdentityComponent r.range := by
  intro q
  have e : Set.range (fun σ : Auto => p⁻¹ * twist σ.val p) =
      r '' Set.range (jump X) := by
    rw [← Set.range_comp]
    simp_rw [Function.comp_def, h]
  have iff := mem_jump_closure p (p⁻¹ * q)
  have hc : ZClosed (r.range : Set (Tuple N)) := hr.zClosed_range_subgroup X.zClosed_group
  rw [mul_inv_cancel_left, e, ← hr.zClosure_image_zClosure, closure_jump hx,
    ← Subgroup.coe_map, hr.map_zIdentityComponent_range X.zClosed_group,
    hc.zIdentityComponent.zClosure_eq] at iff
  exact iff.symm

end Generic

/-! ## Equations in entries and transcendence degree -/

omit [Fintype I] in
lemma injective_entries : Injective (entries (N := N)) := by
  intro x y h
  ext i a b
  exact congrFun h ⟨i,a,b⟩

omit [Fintype I] in
lemma regular_entries : Regular (entries (N := N)) :=
  regular_pi fun a => (regular_apply a.1).units_val.matrix_apply _ _

lemma mem_closure (s : Set (Tuple N)) (p : Tuple N) :
    p ∈ zClosure s ↔ entries p ∈ zClosure (entries '' s) := by
  classical
  constructor
  · intro hp
    exact (regular_entries (N := N)).mapsTo_zClosure (Set.mapsTo_image _ _) hp
  intro h
  -- Entry map induces the topology. Use a single GL.
  let n := Σ i : I, (N i)
  let g : Tuple N →* GL n ℂ := glBlock
  have hi : ZInducing g := regular_glBlock.zInducing_of_injective glBlock_injective
  rw [hi.zClosure_eq, principalChart_GL.zClosure_eq, Set.mem_preimage, Set.mem_preimage]
  let f (x : (Σ i : I, (N i) × (N i)) → ℂ) : Matrix n n ℂ :=
    blockDiagonal' (fun i => .of fun a b => x ⟨i,a,b⟩)
  have r : Regular f :=
    .matrix_blockDiagonal' (fun i => regular_matrix fun a b => regular_apply _)
  have m : Set.MapsTo f (entries '' s) (Units.val '' (g '' s)) :=
    fun _ ⟨p,hp,e⟩ => e ▸ (show f (entries p) ∈ Units.val '' (g '' s)
      from ⟨_, ⟨p,hp,rfl⟩, rfl⟩)
  exact r.mapsTo_zClosure m h

lemma locus_range {A : Type} [Preaffine A] [HasSigma A] (p : A) :
    zClosureOver qbar {p} = zClosure (Set.range fun σ : Auto => twist σ.val p) := by
  unfold zClosureOver
  congr 1
  ext
  simp [Auto, eq_comm]

lemma mem_locus_iff (p q : Tuple N) :
    q ∈ zClosureOver qbar {p} ↔
    ∀ f : MvPolynomial (Σ i : I, (N i) × (N i)) qbar,
      MvPolynomial.aeval (entries p) f = 0 → MvPolynomial.aeval (entries q) f = 0 := by
  rw [locus_range, mem_closure, ← Set.range_comp]
  change entries q ∈ zClosure (Set.range fun σ : Auto => twist σ.val (entries p)) ↔ _
  rw [← locus_range, zInducing_id.mem_zClosureOver_iff_polynomial equivariantOver_id]
  simp

lemma degree_eq_zdim (p : Tuple N) :
    degree p = ↑(zdim (zClosureOver qbar {p})) := by
  unfold degree
  calc
    _ = ↑(zdim (zClosureOver qbar {entries p})) :=
      zInducing_id.trdeg_zClosureOver_singleton equivariantOver_id (entries p)
    _ = _ := by
      rw [locus_range, locus_range, zdim_zClosure, zdim_zClosure]
      exact_mod_cast (show zdim (Set.range (entries ∘ (fun σ : Auto => twist σ.val p))) = _ by
        rw [Set.range_comp, regular_entries.zdim_image_of_injective injective_entries])

lemma exact_locus {p : Tuple N} {H : Subgroup (Tuple N)}
    (h : ∀ q, q ∈ zClosureOver qbar {p} ↔ p⁻¹ * q ∈ H) :
    ExactLocus p H := by
  obtain ⟨q,hq,hr⟩ := zClosed_zClosureOver.exists_isRationalPoint
    (definedOver_zClosureOver (K := qbar) (s := {p})) ⟨p,subset_zClosureOver rfl⟩
  refine ⟨q,hr,fun u => ?_⟩
  rw [← mem_locus_iff, h,
    ← H.mul_mem_cancel_left ((h q).mp hq), mul_assoc, mul_inv_cancel_left]

lemma degree_group {p : Tuple N} {H : Subgroup (Tuple N)}
    (h : ∀ q, q ∈ zClosureOver qbar {p} ↔ p⁻¹ * q ∈ zIdentityComponent H) :
    degree p = ↑(zdim (H : Set (Tuple N))) := by
  have e : zClosureOver qbar {p} = (p * ·) '' (zIdentityComponent H) := by
    ext
    rw [h]
    exact ⟨fun hx => ⟨_,hx,mul_inv_cancel_left ..⟩,
      by rintro ⟨_,hx,rfl⟩; rw [inv_mul_cancel_left]; exact hx⟩
  rw [degree_eq_zdim, e, (zInducing_mulLeft p).zdim_image, zdim_zIdentityComponent]

lemma conclusion (dim : DimensionClaim) [NumberField K] {X : Sys K m}
    (hx : X.ComparisonResults) {R : ∀ i, Fam (GK K) (N i)} {p : Tuple N}
    (h : ∀ i, QuotientOf j X (R i) (p i)) :
    Conclusion R p := by
  have ha := hx.toArithmeticComparison
  choose f hf ht hj using fun i => induce ha (h i)
  let r : X.group →* Tuple N := MonoidHom.pi f
  have hr : Regular r := regular_pi hf
  let d : GK K → X.group := fun g => tagPt X (.gal j g)
  have hd : zClosure (Set.range d) = Set.univ :=
    Set.eq_univ_of_forall (dense_gal ha j zClosed_zClosure
      (fun g => subset_zClosure (Set.mem_range_self (f := d) g)))
  have hc : zClosure (Set.range fun g i => R i g) = Set.range r := by
    simp_rw [← ht]
    exact zClosure_range_gal ha hr j
  have he : joint R = r.range := by
    rw [joint, ← zSubgroupClosure_zClosure, hc]
    exact (hr.zClosed_range_subgroup X.zClosed_group).zSubgroupClosure_eq
  have hh : ∀ q, q ∈ zClosureOver qbar {p} ↔ p⁻¹ * q ∈ zIdentityComponent (joint R) := by
    rw [he]
    exact locus hx hr p (fun σ => funext fun i => hj i σ)
  refine ⟨by rw [he]; exact hc, exact_locus hh, degree_group hh, fun t hi => ?_⟩
  have hind : Independent (N := N) (fun i g => f i (d g)) t := by simp_rw [d, ht]; exact hi
  rw [degree_group hh, he, MonoidHom.coe_range]
  exact congrArg _ (dim X.zClosed_group hd hf hind)
public theorem Claim.assemblyStep (dim : DimensionClaim) (hg : G.TheoremG) : Claim := by
  intro K _
  have g := hg.comparison
  have ctx : Context (Geometric Deep.comparisonPP K) :=
    ⟨g.tens K, fun hx => (g.comparison _ hx).toArithmeticComparison⟩
  refine ⟨coverage ctx (g.base g.tate bot_le), ?_⟩
  intro ℓ j I _ N R P h
  obtain ⟨_,_,hx,hq⟩ := simultaneous ctx h
  exact conclusion dim (g.comparison _ hx) hq

end OAI.NumberTheory.Transcendence.MumfordTate.HigherPeriods
