module

public import OAI.NumberTheory.Transcendence.Arith.Local.ModCyc
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.GroupFull
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.GroupSpec
import OAI.NumberTheory.Transcendence.MumfordTate.CForms.GroupGalois
import OAI.NumberTheory.Transcendence.Shared.TraceConjugacy
import OAI.NumberTheory.Transcendence.Groups.Motion.Power
import OAI.NumberTheory.Transcendence.Groups.Affine.Descent
import OAI.NumberTheory.Transcendence.Groups.BotTwist
import OAI.NumberTheory.Transcendence.Groups.Representation.Basic
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms

open Groups MixedTate.Modular.Weight Matrix Arith.Local Filter
open scoped ComplexConjugate


variable {J : Joint} {f g : Form} {P Q : G2}

lemma External.jump (E : External J f P) (σ : GalC) (h : Fixes σ qbar) :
    E.a (J.j σ) = (P⁻¹ * twist σ P).val := by
  obtain ⟨b,d,hb,hd,i,e,x⟩ := E.frame
  have e' := congrArg (twist σ) e
  rw [twist_matrix_mul,twist_matrix_mul,hb σ h,hd σ h] at e'
  apply mat_cancel_left i
  rw [← x]
  change (J.X.P⁻¹ * twist σ J.X.P).val * b = _
  apply mat_cancel_left (minj_gl J.X.P)
  rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel_left]
  rw [← Matrix.mul_assoc J.X.P.val b, e, Matrix.mul_assoc, ← Units.val_mul,
    mul_inv_cancel_left]
  exact e'

lemma jc_mem (σ : GalC) (h : Fixes σ qbar) : J.j σ ∈ J.MT := by
  have e : resBot σ = 1 := by ext x; exact (galCRes_coe σ x).trans (h x)
  simpa [e] using J.j_rho Pack.twoPrime σ

lemma period_conjugacy (E : External J f P) (E' : External J g Q)
    (B : G2) (h : ∀ x ∈ J.MT, E.a x * B.val = B.val * E'.a x) :
    ∃ B D : G2, IsRationalPoint qbar B ∧ IsRationalPoint qbar D ∧ P * B = D * Q := by
  let s := {x : G2 × G2 | ∀ σ : GalC, Fixes σ qbar →
      twist σ P * x.1 = x.2 * twist σ Q}
  have hc : ZClosed s := zClosed_setOf_forall fun _ => zClosed_setOf_forall fun _ =>
    (regular_const.mul regular_fst).zClosed_eq (regular_snd.mul regular_const)
  have hd : DefinedOver qbar s := by
    intro τ ht x hx σ hs
    have e := congrArg (twist τ) (hx _ (ht.inv.mul hs))
    rw [twist_mul,twist_mul, ← mul_twist, ← mul_twist,
      mul_inv_cancel_left] at e
    exact e
  have hn : s.Nonempty := by
    refine ⟨⟨B,P * B * Q⁻¹⟩, fun σ hs => ?_⟩
    have e : (P⁻¹ * twist σ P) * B = B * (Q⁻¹ * twist σ Q) :=
      Units.ext (by simpa only [E.jump σ hs,E'.jump σ hs, Units.val_mul] using h _ (jc_mem σ hs))
    simpa [mul_assoc] using congrArg (P * ·) e
  obtain ⟨⟨b,d⟩,h1,h2⟩ := hc.exists_isRationalPoint hd hn
  refine ⟨b,d,fun _ h => congrArg Prod.fst (h2 _ h),fun _ h => congrArg Prod.snd (h2 _ h),?_⟩
  simpa [one_twist] using h1 1 (fun _ => rfl)

lemma Pack.external_equiv [FrobeniusDensity] (R : Pack J f)
    (E : External J g P) (h : Twist f g) :
    ∃ B : G2, ∀ x ∈ J.MT, R.a x * B.val = B.val * E.a x := by
  rcases h with ⟨N,nz,χ,h⟩
  obtain ⟨ℓ,k⟩ := E.frob
  have ek : goodF (fun p σ => (E.a (J.gal ℓ σ)).trace = conj (g.a p)) := k
  let A : GQ →* Mat :=
    { toFun σ := gc χ σ • R.a (J.gal ℓ σ)
      map_one' := by simp
      map_mul' _ _ := by simp [mul_smul]; exact smul_comm .. }
  have span : Submodule.span ℂ (Set.range A) = ⊤ := by
    refine R.span _ (J.extend ℓ
      (R.reg.vMatrix.zClosed_mem _) (fun σ => ?_))
    have z : gc χ σ ≠ 0 := (Group.isUnit σ).map (gc χ) |>.ne_zero
    exact (Submodule.smul_mem_iff _ z).mp (Submodule.subset_span ⟨σ,rfl⟩)
  obtain ⟨B,e⟩ := trace_conjugacy A (E.a.comp (J.gal ℓ)) span (by
    simp only [A,MonoidHom.coe_mk,OneHom.coe_mk,trace_smul,
      smul_eq_mul,MonoidHom.comp_apply]
    refine goodF.all ?_ (J.closed_locally ℓ (gc_lc χ)
      (P := fun z x => z * (R.a x).trace = (E.a x).trace)
      (fun _ => (regular_const.mul R.reg_trace).zClosed_eq E.reg_trace))
    refine ((((R.trace_good ℓ).and ek).and (gc_good χ)).and (goodF.of_prime h.conj_a)).mono ?_
    rintro p σ ⟨⟨⟨e,e'⟩,q⟩,q'⟩
    rw [e,e',q,q'])
  obtain ⟨n,hn,ex⟩ := finite_pow (gc χ) (gc_lc χ {1})
  let s := {x | R.a x * B.val = B.val * E.a x}
  have hs : ZClosed s :=
    (R.reg.mul regular_const).zClosed_eq (regular_const.mul E.reg)
  have hs' : ∀ x : J.G, x ^ n ∈ s := by
    refine J.extend ℓ (hs.preimage (regular_id.pow n)) fun σ => ?_
    rw [← map_pow]
    have k' : A (σ^n) = R.a (J.gal ℓ (σ^n)) := by
      change gc χ (σ^n) • R.a (J.gal ℓ (σ^n)) = _
      rw [map_pow,ex,one_smul]
    have r := e (σ^n)
    rw [k'] at r
    exact r
  have c : ZConnected (J.MT : Set J.G) :=
    (zConnected_zIdentityComponent _).subgroupOf (zIdentityComponent_le _)
  refine ⟨B, fun _ hx => zClosure_minimal ?_ hs (c.subset_zClosure_image_pow hn.ne' hx)⟩
  rintro _ ⟨x,-,rfl⟩; exact hs' x

variable {geo : GeoPred} {t : Sys ⊥ Unit}

lemma unique_aux [Theory] [FrobeniusDensity] (inps : Inputs geo t)
    (h : Twist f g) (p : HasPeriod geo f P) (q : HasPeriod geo g Q) :
    ∃ B D : G2, IsRationalPoint qbar B ∧ IsRationalPoint qbar D ∧ P * B = D * Q := by
  obtain ⟨_,pf,_,hp⟩ := matched_period p
  obtain ⟨_,qg,_,hq⟩ := matched_period q
  rename_i f' _ g' _
  let need : Option Bool → Joint → Prop
    | none,J => Nonempty (Pack J f)
    | some false,J => Nonempty (External J f' P)
    | some true,J => Nonempty (External J g' Q)
  obtain ⟨J,hj⟩ := inps.simultaneous (fun M => M.regular_action) need (by
    rintro (_|(_|_))
    · obtain ⟨_,_,_,_,_,hg,l,a,c,_⟩ := inps.packets _ f.form
      exact ⟨_,_,hg,fun _ I => I.exists_pack l a c⟩
    · exact hp.support
    · exact hq.support)
  obtain ⟨R⟩ := hj none
  obtain ⟨E⟩ := hj (some false)
  obtain ⟨F⟩ := hj (some true)
  obtain ⟨a,u⟩ := R.external_equiv E pf
  obtain ⟨b,v⟩ := R.external_equiv F (h.trans qg)
  refine period_conjugacy E F (a⁻¹*b) fun x hx => a.isUnit.mul_right_inj.mp ?_
  rw [← mul_assoc,← u x hx,mul_assoc,← mul_assoc a.val _ (F.a x),
    ← Units.val_mul,mul_inv_cancel_left,v x hx]

open Kuga

/-- Assembly kernel. -/
public theorem Full.of_ks [Theory] [FrobeniusDensity] (i : Identification)
    (bridge : GroupBridge) {R : FrameRule ⊥ (RI ⊥)}
    (k : KS geo R) (x : Inputs geo t) : Full geo R where
  toClaims := bridge.claims x
  newform_definition := i
  newform_theory := inferInstance
  twistBy_unique f _ _ χ g g' h h' := by
    obtain ⟨e,k⟩ := (bridge.claims x).twist_compatible _ _ χ h
    obtain ⟨e',k'⟩ := (bridge.claims x).twist_compatible _ _ χ h'
    have n := e.symm.trans e'
    rcases g with ⟨m,g⟩
    rcases g' with ⟨m',g'⟩
    cases n
    refine congrArg (Form.mk m) (Theory.strong _ _ (primes_iff.mp ?_))
    filter_upwards [h,h',k,k'] with p a b e e'
    exact ⟨a.trans b.symm,e.trans e'.symm⟩
  kuga := k
  unique _ _ _ _ := unique_aux x
  exact_ks S f h _ _ _ r p := by
    have v := k.valid S f h r
    refine ⟨fun hp => ?_,fun e => ⟨_,v.indexed p e⟩⟩
    obtain ⟨q,e⟩ := v.exists_period
    obtain ⟨B,D,i,j,n⟩ := unique_aux x (.refl _) (P := q) ⟨_,v.indexed q e⟩ hp
    obtain ⟨w,a,b,d,hb,hd,s,y⟩ := e
    refine ⟨w,a,_,_,hb.mat_mul (isRationalPoint_gl_iff.mp i),
      hd.mat_mul (isRationalPoint_gl_iff.mp j),
      ⟨minj_mul s.inj (minj_gl _),?_⟩,msq_mul y (congrArg Units.val n)⟩
    rw [mulVecLin_mul,LinearMap.range_comp_of_range_eq_top,s.range]
    exact LinearMap.range_eq_top.mpr (msurj_gl B)

end OAI.NumberTheory.Transcendence.MumfordTate.CForms
