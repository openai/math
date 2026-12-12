module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.DatumSymplectic
import OAI.NumberTheory.Transcendence.Groups.Torus.Split
import OAI.NumberTheory.Transcendence.Groups.Group.Descent
import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean
import OAI.NumberTheory.Transcendence.Groups.RSys.Rational
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Density
import OAI.NumberTheory.Transcendence.Exponential.CM.PosDef
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Cayley

/-!
# Transitivity on symplectic domains and transfer

We give a fractional power argument valid for actual elements of closed
subgroups. To transport between positive compatible complex structures,
we only need an eighth root of their ratio.

This proves that a Lie slice in Siegel space is a homogeneous domain,
and furthermore that one can transport by real *squares* in the derived
group, useful to lift to a common covering.

Central projections transport complex orbits homeomorphically; and for
matches into symplectic groups we show that the domain is identified with
the symplectic domain, and clopen.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open Groups Matrix Exponential.Siegel Set
open scoped Matrix.Norms.Elementwise commutatorElement

attribute [local instance 100] LieRing.ofAssociativeRing

variable {l m n : Type} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)} {H : Subgroup (GL m ℂ)}
  {K : Subgroup (GL l ℂ)} {x y : HMap n} {g : ℕ}

open scoped ComplexOrder
open Module

/-! ## Fractional powers in algebraic groups -/

namespace Fractional

def pabs (r : ℝ) : ℂˣ →* ℂˣ where
  toFun z := Units.mk0 (Complex.ofReal (‖(z : ℂ)‖ ^ r))
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr z.ne_zero) _).ne')
  map_one' := by simp
  map_mul' x y := Units.ext (by simp [Real.mul_rpow])

lemma pabs_val (r : ℝ) (z : ℂˣ) : (pabs r z : ℂ) = Complex.ofReal (‖(z : ℂ)‖ ^ r) := rfl

def Rescales (r : ℝ) (s t : GL n ℂ) : Prop :=
  ∀ z : ℂˣ, ∀ v, s.val *ᵥ v = (z : ℂ) • v → t.val *ᵥ v = (pabs r z : ℂ) • v

lemma coord (b : Basis n ℂ (n → ℂ)) (A : Matrix n n ℂ)
    (d : n → ℂ) (h : ∀ i, A *ᵥ b i = d i • b i) (v : n → ℂ) (i : n) :
    b.coord i (A *ᵥ v) = d i * b.coord i v := by
  have : (b.coord i).comp (Matrix.toLin' A) = d i • b.coord i := by
    refine b.ext fun j => ?_
    simp [h]
    by_cases he : i = j <;> simp [he]
  exact DFunLike.congr_fun this v

lemma exists_rescales (hc : ZClosed (G : Set (GL n ℂ))) (r : ℝ) {s}
    (hs : s ∈ G) (hd : IsSS s.val) : ∃ t ∈ G, Rescales r s t := by
  let T := zSubgroupClosure ({s} : Set (GL n ℂ))
  have hT := hd.diagonalizable_closure
  let x : T := ⟨s,subset_zSubgroupClosure _ rfl⟩
  have hle : T ≤ G := (zSubgroupClosure_le_iff hc).mpr (singleton_subset_iff.mpr hs)
  have := (zClosed_zSubgroupClosure ({s} : Set (GL n ℂ))).affine_subgroup
  obtain ⟨t,ht⟩ := hT.charEval_bijective.2 ((pabs r).comp (charEval T x))
  refine ⟨_,hle t.prop,fun z v h => ?_⟩
  obtain ⟨b,χ,hr,e,-⟩ := hT.weight_basis
  apply b.repr.injective
  ext i
  change b.coord i _ = b.coord i _
  rw [coord b _ _ (e t),map_smul,smul_eq_mul]
  by_cases hv : b.coord i v = 0
  · simp [hv]
  have he : χ i x = z := Units.ext (mul_right_cancel₀ hv (by
    rw [← coord b _ (fun i => (χ i x : ℂ)) (e x)]
    change b.coord i (s.val *ᵥ _) = _
    rw [h,map_smul,smul_eq_mul]))
  rw [← he]
  exact congrArg (fun w : ℂˣ => (w : ℂ) * _) (DFunLike.congr_fun ht ⟨χ i,mem_characters.mpr (hr i)⟩)

def Positive (s : GL n ℂ) : Prop :=
  ∃ (b : Basis n ℂ (n → ℂ)) (z : n → ℂˣ), (∀ i, 0 < (z i : ℂ)) ∧
    ∀ i, s.val *ᵥ b i = (z i : ℂ) • b i

lemma positive {s : GL n ℂ} {M : Matrix n n ℂ} (hm : M.PosDef)
    (hs : (M * s.val).PosDef) : Positive s := by
  obtain ⟨_,b,z,e⟩ := eigenbasis_of_symmetric hm
    (show s.valᴴ * M = M * s.val by simpa [hm.1.eq] using hs.1.eq)
  have hz i : 0 < z i := by
    have h := hs.dotProduct_mulVec_pos (b.ne_zero i)
    rw [← mulVec_mulVec,e,mulVec_smul,dotProduct_smul,smul_eq_mul] at h
    exact (pos_of_mul_pos_left h (hm.dotProduct_mulVec_pos (b.ne_zero i)).le)
  let p := b.indexEquiv (Pi.basisFun ℂ n)
  refine ⟨b.reindex p, fun i => Units.mk0 _ (hz (p.symm i)).ne', fun i => hz _, ?_⟩
  simpa using (fun i => e (p.symm i))

lemma root (hc : ZClosed (G : Set (GL n ℂ))) {s : GL n ℂ}
    (hs : s ∈ G) (hr : IsRationalPoint ℝ s) (hp : Positive s)
    (k : ℕ) (hk : k ≠ 0) :
    ∃ t ∈ G, IsRationalPoint ℝ t ∧ t ^ k = s ∧ ∀ a, s * a * s = a → t * a * t = a := by
  obtain ⟨b,z,hz,e⟩ := hp
  let r := (k : ℝ)⁻¹
  obtain ⟨t,ht,h⟩ := exists_rescales hc r hs (isSS_of_basis b _ e)
  refine ⟨t,ht,real_point.mpr ?_,?_,?_⟩
  · apply Units.ext
    apply matrix_ext_basis b
    intro i
    have hvi : s.val *ᵥ twist cc (b i) = (z i : ℂ) • twist cc (b i) := by
      have := congrArg (twist cc) (e i)
      rw [twist_matrix_mulVec,twist_smul,
        show twist cc s.val = _ from congrArg Units.val (real_point.mp hr)] at this
      rw [this]
      congr 1
      exact Complex.conj_eq_iff_im.mpr (Complex.pos_iff.mp (hz i)).2.symm
    have := congrArg (twist cc) (h _ _ hvi)
    rw [twist_matrix_mulVec,cc_cc,twist_smul,cc_cc,pabs_val] at this
    rw [h _ _ (e i),pabs_val]
    exact this.trans (congrArg (· • b i) (Complex.conj_ofReal _))
  · apply Units.ext
    apply matrix_ext_basis b
    intro i
    have hh (l : ℕ) : (t ^ l).val *ᵥ b i = ((pabs r (z i) : ℂ)^l) • b i := by
      induction l with
      | zero => simp
      | succ l ih =>
        rw [pow_succ',Units.val_mul, ← mulVec_mulVec,ih,mulVec_smul,h _ _ (e i),
          smul_smul,pow_succ]
    obtain ⟨hx,hx'⟩ := Complex.pos_iff.mp (hz i)
    have he : ((z i).val.re : ℂ) = (z i).val := Complex.ext rfl hx'
    rw [hh,e,pabs_val, ← Complex.ofReal_pow,Real.rpow_inv_natCast_pow (norm_nonneg _) hk,
      ← he,Complex.norm_of_nonneg hx.le]
  · intro a ha
    apply Units.ext
    apply matrix_ext_basis b
    intro i
    have hs : s.val *ᵥ a.val *ᵥ b i = ((z i)⁻¹ : ℂˣ).val • (a.val *ᵥ b i) := by
      rw [Units.val_inv_eq_inv_val,eq_inv_smul_iff₀ (z i).ne_zero,
        ← mulVec_smul, ← mulVec_smul, ← e, mulVec_mulVec,mulVec_mulVec,
        ← Units.val_mul, ← Units.val_mul,ha]
    rw [Units.val_mul,Units.val_mul, ← mulVec_mulVec,h _ _ (e i),mulVec_smul,
      ← mulVec_mulVec,h _ _ hs,map_inv,Units.val_inv_eq_inv_val,smul_smul,
      mul_inv_cancel₀ (pabs r _).ne_zero,one_smul]

lemma conjugate (hc : ZClosed (G : Set (GL n ℂ))) {a b}
    (ha : a ∈ G) (hb : b ∈ G)
    (hr : IsRationalPoint ℝ (b⁻¹ * a))
    (hp : Positive (b⁻¹ * a)) (he : b*b = a*a) :
    ∃ t ∈ ⁅G,G⁆, IsRationalPoint ℝ t ∧ (t*t) * a * (t*t)⁻¹ = b := by
  have he' : b⁻¹ * a * a = b := by rw [mul_assoc, ← he,inv_mul_cancel_left]
  obtain ⟨u,hu,hr',hs,h⟩ := root hc (G.mul_mem (G.inv_mem hb) ha) hr hp 8 (by decide)
  have he := h a (by rw [he', ← mul_assoc, mul_inv_cancel, one_mul])
  have eq : a * u⁻¹ = u * a := by rw [mul_inv_eq_iff_eq_mul,he]
  refine ⟨u*u,?_,hr'.mul hr',?_⟩
  · have : ⁅u,a⁆ = u * u := by rw [commutatorElement_def,mul_assoc u,eq]; group
    exact this ▸ Subgroup.commutator_mem_commutator hu ha
  · conv_rhs => rw [← he', ← hs]
    have e := SemiconjBy.pow_right eq 4
    calc
      _ = u^4 * (a * (u⁻¹)^4) := by simp [pow_succ,mul_assoc]
      _ = _ := by rw [e.eq]; group

end Fractional

variable {τ z : Mat g} {L : Subgroup (GL (Idx g) ℂ)}

namespace SymGroup

/-- Transport by the square of a real point of the derived group. -/
lemma square (h : SymGroup L τ) (h' : SymGroup L z) :
    ∃ t ∈ ⁅L,L⁆, IsRationalPoint ℝ t ∧ conjH (t*t) (symH τ) = symH z := by
  have hp : Fractional.Positive ((symH z deligneI)⁻¹ * symH τ deligneI) := by
    apply Fractional.positive ((Exponential.posDef_map_ofReal_iff _).mpr h'.siegel.valid.2)
    change PosDef (cx _ * _)
    rw [cx_mul, ← symH_I h'.siegel,Units.val_mul,mul_assoc, Units.mul_inv_cancel_left,
      symH_I h.siegel, ← cx_mul]
    exact (Exponential.posDef_map_ofReal_iff _).mpr h.siegel.valid.2
  have hr := (real_point.mpr h'.hodge.real_I).inv.mul (real_point.mpr h.hodge.real_I)
  have hs : _ := Fractional.conjugate h.qred.closed (h.mem _) (h'.mem _) hr hp
  obtain ⟨t,ht,hr,he⟩ := hs (Units.ext (by
    rw [Units.val_mul, Units.val_mul,symH_I h.siegel,symH_I h'.siegel,
      cx_sq h.siegel.valid.1,cx_sq h'.siegel.valid.1]))
  refine ⟨t,ht,hr,funext fun s => Units.ext ?_⟩
  rw [conjH,Units.val_mul,Units.val_mul,symH_val h.siegel,symH_val h'.siegel,
    HMatrix.conj, ← symH_I h.siegel, ← Units.val_mul, ← Units.val_mul,he,
    symH_I h'.siegel]

lemma transitive (h : SymGroup L τ) (hz : z ∈ loc (lieLoc L)) :
    ∃ a ∈ ⁅L,L⁆, IsRationalPoint ℝ a ∧ conjH a (symH τ) = symH z := by
  obtain ⟨t,ht,hr,he⟩ := h.square (h.of_loc hz)
  exact ⟨_,Subgroup.mul_mem _ ht ht,hr.mul hr,he⟩

end SymGroup

lemma cm_iff_torus (h : IsSiegel τ) : IsCMPoint τ ↔ IsTorus (symMT τ) := by
  constructor
  · rintro ⟨_,_,_,_,hc⟩; exact isTorus_symMT_of_isCM h hc
  intro ht
  have hL := symMT_sym h
  obtain ⟨w,_,hw,hc⟩ := mem_closure_iff.mp
    (CMDensity.assemblyStep.density _ hL.loc_mem) univ isOpen_univ (mem_univ _)
  obtain ⟨a,ha,_,he⟩ := hL.transitive hw
  have hx : symH τ = symH w := by
    rw [← he]
    funext s
    rw [conjH,(ht.commute ((symMT τ).commutator_le_self ha) (hL.mem s)).eq]
    simp
  rwa [← symH_inv hw.1, ← hx, symH_inv h] at hc

lemma loc_connected {D : Loc g} (h : (loc D).Nonempty) : IsConnected (loc D) := by
  obtain ⟨_,⟨p⟩⟩ := loc_param h
  have he : p.param '' p.U = loc D := subset_antisymm
    (image_subset_iff.mpr (fun x hx => (p.left x hx).1))
    (fun w hw => ⟨_, p.right w hw⟩)
  exact he ▸ p.isConnected.image _ p.analytic.continuousOn

/-! ## Complex orbits -/

def orbit (G : Subgroup (GL n ℂ)) (x : HMap n) : Set (HMap n) :=
  {y | ∃ a ∈ G, conjH a x = y}

lemma realOrbit_subset : realOrbit G x ⊆ orbit G x := by
  rintro _ ⟨a,ha,_,rfl⟩; exact ⟨a,ha,rfl⟩

lemma orbit_of_domain : domain G x ⊆ orbit G x :=
  domain_subset.trans realOrbit_subset

lemma orbit_self (G : Subgroup (GL n ℂ)) (x : HMap n) : x ∈ orbit G x :=
  ⟨_,G.one_mem,conjH_one _⟩

lemma orbit_conj (hy : y ∈ orbit G x) {a} (ha : a ∈ G) :
    conjH a y ∈ orbit G x := by
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨_,G.mul_mem ha hb,conjH_mul a b x⟩

namespace HodgeMap

lemma orbit_mem (h : HodgeMap G x) (hy : y ∈ orbit G x) (s) : y s ∈ G := by
  obtain ⟨a,ha,rfl⟩ := hy
  exact G.mul_mem (G.mul_mem ha (h.mem s)) (G.inv_mem ha)

lemma orbit_diff (h : HodgeMap G x) (hy : y ∈ orbit G x) (s) :
    y s * (x s)⁻¹ ∈ ⁅G,G⁆ := by
  obtain ⟨a,ha,rfl⟩ := hy
  exact Subgroup.commutator_mem_commutator ha (h.mem s)

lemma orbit_der (h : HodgeMap G x) (d : QRed G) (hy : y ∈ orbit G x) :
    y ∈ orbit ⁅G,G⁆ x := by
  obtain ⟨a,ha,rfl⟩ := hy
  obtain ⟨u,hu,b,hb,rfl⟩ := d.mul_center ha
  have hz := (mem_subgroupCenter.mp hu).2
  refine ⟨b,hb,?_⟩
  rw [← hz b (G.commutator_le_self hb),conjH_mul]
  suffices conjH u x = x by rw [this]
  funext s
  rw [conjH, ← hz _ (h.mem s),mul_inv_cancel_right]

lemma orbit_group (h : HodgeMap G x) (hy : y ∈ orbit G x) :
    y 1 = 1 ∧ (∀ s t, y (s*t) = y s * y t) ∧ Regular y := by
  obtain ⟨a,ha,rfl⟩ := hy
  exact ⟨by simp [conjH,h.map_one], by simp [conjH,h.map_mul,mul_assoc],
    (regular_mulAut_conj a).comp h.regular⟩

lemma orbit_pow (h : HodgeMap G x) (hy : y ∈ orbit G x) (s) (k : ℕ) :
    y (s ^ k) = y s ^ k :=
  map_pow (⟨⟨y,(h.orbit_group hy).1⟩,(h.orbit_group hy).2.1⟩ : Deligne →* GL n ℂ) s k

end HodgeMap

namespace CentralProj
variable (p : CentralProj G H)

def der : CentralProj ⁅G,G⁆ ⁅H,H⁆ := p.sub G.commutator_le_self p.der_image

lemma cod_surj : Function.Surjective p.cod := by
  intro b
  obtain ⟨a,e⟩ := p.range.ge b.prop
  exact ⟨a,Subtype.ext e⟩

lemma cod_regular : Regular p.cod := p.regular.subtype_mk _

lemma der_cod (a : ↥⁅G,G⁆) : (p.der.cod a).val = p.proj a.val :=
  (p.proj_of_mem (G.commutator_le_self a.prop)).symm

private lemma lift_pow (d : QRed G) :
    ∃ k : ℕ, k ≠ 0 ∧ ∀ a ∈ G, ∃ f : ↥⁅H,H⁆ → GL n ℂ, Regular f ∧
      ∀ b : ↥⁅G,G⁆, f (p.der.cod b) = (b.val * a) ^ k := by
  let L := subgroupCenter G ⊓ ⁅G,G⁆
  have : Finite L := finite_coe_iff.mpr d.finite_center_der
  let k := Nat.card L
  refine ⟨k,Nat.card_pos.ne',fun a ha => ?_⟩
  let f (b : ↥⁅G,G⁆) := (b.val * a) ^ k
  have hf (b c : ↥⁅G,G⁆) (e : p.der.cod b = p.der.cod c) : f b = f c := by
    have he : p.proj b.val = p.proj c.val := by rw [← der_cod, ← der_cod,e]
    have hb := G.commutator_le_self b.prop
    have hz := p.inv_mul_center hb (G.commutator_le_self c.prop) he
    let z : L := ⟨_,hz, (b⁻¹ * c).prop⟩
    have hc u (hu : u ∈ G) : Commute u z.val := (mem_subgroupCenter.mp hz).2 u hu
    have hk : z.val ^ k = 1 := congrArg Subtype.val (pow_card_eq_one' (x := z))
    have hz' : b.val * z.val = c.val := mul_inv_cancel_left _ _
    dsimp [f]
    rw [← hz',mul_assoc,(hc _ ha).symm.eq, ← mul_assoc,
      (hc _ (G.mul_mem hb ha)).mul_pow,hk,mul_one]
  choose s hs using p.der.cod_surj
  have := d.der.closed.affine_subgroup
  have := (p.target d).der.closed.affine_subgroup
  refine ⟨f ∘ s,?_,fun _ => hf _ _ (hs _)⟩
  apply Regular.of_comp_surjective _ p.der.cod_regular p.der.cod_surj
  rw [show (f ∘ s) ∘ p.der.cod = f from funext fun _ => hf _ _ (hs _)]
  exact (regular_subtype_val.mul regular_const).pow _

lemma deligne_root (s : Deligne) {k : ℕ} (hk : k ≠ 0) : ∃ t : Deligne, t ^ k = s := by
  have h (z : ℂˣ) : ∃ w : ℂˣ, w ^ k = z := by
    obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq z.val (Nat.pos_of_ne_zero hk)
    have hn : u ≠ 0 := by rintro rfl; rw [zero_pow hk] at hu; exact z.ne_zero hu.symm
    exact ⟨Units.mk0 u hn,Units.ext hu⟩
  obtain ⟨x,hx⟩ := h s.1
  obtain ⟨y,hy⟩ := h s.2
  exact ⟨(x,y),Prod.ext hx hy⟩

lemma push_orbit (hx : HodgeMap G x) (hy : y ∈ orbit G x) :
    p.push y ∈ orbit H (p.push x) := by
  obtain ⟨a,ha,rfl⟩ := hy
  exact ⟨_,p.mem ha,(p.push_conj hx.mem ha).symm⟩

private lemma orbit_left (d : QRed G) (hx : HodgeMap G x) (s : Deligne) :
    ∃ f : orbit H (p.push x) → GL n ℂ, Continuous f ∧
      ∀ y (hy : y ∈ orbit G x), f ⟨p.push y,p.push_orbit hx hy⟩ = y s := by
  obtain ⟨k,hk,h⟩ := p.lift_pow d
  obtain ⟨t,rfl⟩ := deligne_root s hk
  obtain ⟨f,hf,e⟩ := h _ (hx.mem t)
  let diff (z : orbit H (p.push x)) : ↥⁅H,H⁆ :=
    ⟨_,(p.hodge d hx).orbit_diff z.prop t⟩
  have cd : Continuous diff :=
    (((continuous_apply _).comp continuous_subtype_val).mul continuous_const).subtype_mk _
  refine ⟨f ∘ diff,hf.continuous_euclidean.comp cd,fun y hy => ?_⟩
  let b : ↥⁅G,G⁆ := ⟨_,hx.orbit_diff hy t⟩
  have he : diff ⟨p.push y,p.push_orbit hx hy⟩ = p.der.cod b := by
    apply Subtype.ext
    rw [p.der_cod]
    change p.proj _ * _ = p.proj (y t * (x t)⁻¹)
    rw [p.proj_mul (hx.orbit_mem hy t) (G.inv_mem (hx.mem t)),p.proj_inv (hx.mem t)]
    rfl
  rw [Function.comp_apply,he,e,hx.orbit_pow hy]
  simp [b]

lemma push_inj (d : QRed G) (hx : HodgeMap G x) : InjOn p.push (orbit G x) := by
  intro y hy z hz he
  funext s
  obtain ⟨f,_,h⟩ := p.orbit_left d hx s
  rw [← h _ hy, ← h _ hz]
  exact congrArg f (Subtype.ext he)

lemma continuous_iff {X : Type*} [TopologicalSpace X] (d : QRed G) (hx : HodgeMap G x)
    {z : X → HMap n} (hz : ∀ t, z t ∈ orbit G x) :
    Continuous (fun t => p.push (z t)) ↔ Continuous z := by
  constructor
  · intro h
    apply continuous_pi
    intro s
    obtain ⟨f,hf,e⟩ := p.orbit_left d hx s
    simp_rw [fun t => (e _ (hz t)).symm]
    exact hf.comp (h.subtype_mk _)
  · intro h
    apply continuous_pi
    intro s
    change Continuous (fun t => p.proj (z t s))
    simp_rw [fun t => p.proj_of_mem (hx.orbit_mem (hz t) s)]
    exact p.regular.continuous_euclidean.comp (((continuous_apply _).comp h).subtype_mk _)

lemma orbit_lift (hx : HodgeMap G x) {z} (hz : z ∈ orbit H (p.push x)) :
    ∃ y ∈ orbit G x, p.push y = z := by
  obtain ⟨b,hb,rfl⟩ := hz
  obtain ⟨a,ha,rfl⟩ := p.surj hb
  exact ⟨_,⟨_,ha,rfl⟩,p.push_conj hx.mem ha⟩

lemma orbit_hodge (d : QRed G) (hx : HodgeMap G x) (hy : y ∈ orbit G x)
    (h : HodgeMap H (p.push y)) : HodgeMap G y := by
  obtain ⟨h1,hm,hr⟩ := hx.orbit_group hy
  refine ⟨hx.orbit_mem hy,h1,hm,hr,?_⟩
  let z : HMap n := fun s => twist cc (y (twist cc s.swap))
  have hz : z ∈ orbit G x := by
    obtain ⟨a,ha,rfl⟩ := hy
    exact ⟨_,d.rational _ (.rat cc) ha, funext fun s => by
      simp only [conjH,z,twist_mul,twist_inv,hx.real,cc_cc]⟩
  have he : y = z := by
    apply p.push_inj d hx hy hz
    funext s
    change _ = p.proj (twist cc _)
    rw [p.proj_twist d (hx.orbit_mem hy _)]
    change _ = twist cc (p.push y (twist cc _))
    rw [h.real,cc_cc]
  intro s
  conv_rhs => rw [he]
  exact (cc_cc _).symm

end CentralProj

/-! ## Matches with symplectic groups -/

lemma HodgeMap.realOrbit_of (h : HodgeMap G x) (hy : y ∈ realOrbit G x) : HodgeMap G y := by
  obtain ⟨a,ha,hr,rfl⟩ := hy
  simpa only [conj_self ha] using h.conj hr

lemma SymGroup.compatible (h : SymGroup L τ) {y}
    (hy : y ∈ orbit L (symH τ)) (hy' : HodgeMap L y) : CompatibleH L y := by
  obtain ⟨a,ha,rfl⟩ := h.hodge.orbit_der h.qred hy
  exact h.der_compatible ha hy' rfl

lemma SymGroup.orbit_of_loc (h : SymGroup L τ) (hz : z ∈ loc (lieLoc L)) :
    symH z ∈ orbit L (symH τ) := by
  obtain ⟨a,ha,_,he⟩ := h.transitive hz
  exact ⟨_,L.commutator_le_self ha,he⟩

namespace Match

variable (M : Match G L) (d : QRed G) (hx : HodgeMap G x) (h : SymGroup L τ)
  (fits : M.left.push x = M.right.push (symH τ))

include d hx h fits

lemma match_exists (hz : z ∈ loc (lieLoc L)) :
    ∃ a ∈ ⁅G,G⁆, IsRationalPoint ℝ a ∧ M.left.push (conjH a x) = M.right.push (symH z) := by
  obtain ⟨b,hb,hr,he⟩ := h.square (h.of_loc hz)
  have hm := L.commutator_le_self hb
  obtain ⟨a,ha,hr',he'⟩ := M.left.lift_sq_real d (M.right.der_mem hb) (M.right.proj_rat hm hr)
  refine ⟨a,ha,hr',?_⟩
  rw [← he,M.left.push_conj hx.mem (G.commutator_le_self ha),
    M.right.push_conj h.mem (L.mul_mem hm hm),he',M.right.proj_mul hm hm,fits]

lemma match_loc (hz : z ∈ loc (lieLoc L)) :
    ∃ y ∈ domain G x, M.left.push y = M.right.push (symH z) := by
  let S := loc (lieLoc L)
  choose a ha hr he using fun z : S => M.match_exists d hx h fits z.prop
  let f (z : S) := conjH (a z) x
  have hm (z) : f z ∈ realOrbit G x := ⟨_,G.commutator_le_self (ha z),hr z,rfl⟩
  have ho (z) := realOrbit_subset (hm z)
  have hc : Continuous f := by
    rw [← M.left.continuous_iff d hx ho]
    simp only [f,he]
    exact (M.right.continuous_iff h.qred h.hodge (fun z => h.orbit_of_loc z.prop)).mpr
      (continuous_symH continuous_subtype_val (fun z => z.prop.1))
  have hbase : x ∈ range f :=
    ⟨⟨τ,h.loc_mem⟩,M.left.push_inj d hx (ho _) (orbit_self _ _) ((he _).trans fits.symm)⟩
  have : ConnectedSpace S := isConnected_iff_connectedSpace.mp (loc_connected ⟨_,hz⟩)
  exact ⟨f ⟨z,hz⟩,(isPreconnected_range hc).subset_connectedComponentIn hbase
    (range_subset_iff.mpr hm) (mem_range_self _),he _⟩

lemma characterizes :
    (∀ y ∈ domain G x, ∃ z ∈ loc (lieLoc L), M.left.push y = M.right.push (symH z)) ∧
    IsClopen {y : realOrbit G x | y.val ∈ domain G x} := by
  let R := realOrbit G x
  have ho (y : R) := realOrbit_subset y.prop
  have he (y : R) := M.left.push_orbit hx (ho y)
  rw [fits] at he
  choose f hm he using fun y : R => M.right.orbit_lift h.hodge (he y)
  have hc : Continuous f := by
    rw [← M.right.continuous_iff h.qred h.hodge hm]
    simp only [he]
    exact (M.left.continuous_iff d hx ho).mpr continuous_subtype_val
  have hf (y) : CompatibleH L (f y) := by
    refine h.compatible (hm y) (M.right.orbit_hodge h.qred h.hodge (hm y) ?_)
    rw [he]
    exact M.left.hodge d (hx.realOrbit_of y.prop)
  let b : R := ⟨x,mem_realOrbit _ _⟩
  let U := {y | polarized (f y)}
  have hu : IsClopen U := clopen_polarized hc hf
  have hb : b ∈ U := by
    have : f b = symH τ :=
      M.right.push_inj h.qred h.hodge (hm b) (orbit_self _ _) ((he b).trans fits)
    exact show polarized (f b) by rw [this]; exact polarized_symH h.siegel
  have hsub : {y : R | y.val ∈ domain G x} ⊆ U := by
    intro y hy
    apply hu.connectedComponent_subset hb
    rw [mem_ofPred,domain,connectedComponentIn,dite_eq_left b.prop] at hy
    exact Subtype.val_injective.mem_set_image.mp hy
  have hit (y) (hy : y ∈ U) :
      ∃ z ∈ loc (lieLoc L), M.left.push y.val = M.right.push (symH z) := by
    obtain ⟨z,hz,hez⟩ := (hf y).of_polarized hy h
    exact ⟨z,hz,by rw [hez,he]⟩
  refine ⟨fun y hy => hit ⟨y,domain_subset hy⟩ (hsub hy),?_⟩
  have eq : {y : R | y.val ∈ domain G x} = U := by
    refine subset_antisymm hsub (fun y hy => ?_)
    obtain ⟨z,hz,ey⟩ := hit y hy
    obtain ⟨w,hw,ew⟩ := M.match_loc d hx h fits hz
    have : y.val = w := M.left.push_inj d hx (ho y) (orbit_of_domain hw) (ey.trans ew.symm)
    exact show _ ∈ domain G x by rwa [this]
  exact eq.symm ▸ hu

lemma exists_ident :
    ∃ e : loc (lieLoc L) ≃ₜ domain G x,
      ∀ z, M.left.push (e z).val = M.right.push (symH z.val) := by
  let S := loc (lieLoc L)
  let T := domain G x
  choose r hr er using fun z : S => M.match_loc d hx h fits z.prop
  choose s hs es using fun y : T => (M.characterizes d hx h fits).1 _ y.prop
  let f (z : S) : T := ⟨r z,hr z⟩
  let k (y : T) : S := ⟨s y,hs y⟩
  have ho (z : S) := h.orbit_of_loc z.prop
  have ho' (y : T) := orbit_of_domain y.prop
  have lft (z) : k (f z) = z := by
    have e := M.right.push_inj h.qred h.hodge (ho (k (f z))) (ho z)
      ((es (f z)).symm.trans (er z))
    exact Subtype.ext (by
      calc
        _ = _ := (symH_inv (k (f z)).prop.1).symm
        _ = _ := by rw [e,symH_inv z.prop.1])
  have rgt (y) : f (k y) = y :=
    Subtype.ext (M.left.push_inj d hx (ho' (f (k y))) (ho' y) ((er (k y)).trans (es y).symm))
  have cr : Continuous r := by
    rw [← M.left.continuous_iff d hx (fun z => orbit_of_domain (hr z))]
    simp only [er]
    exact (M.right.continuous_iff h.qred h.hodge ho).mpr
      (continuous_symH continuous_subtype_val (fun z => z.prop.1))
  have cs : Continuous s := by
    apply continuous_unsymH (fun y => (hs y).1)
    rw [← M.right.continuous_iff h.qred h.hodge (fun y => h.orbit_of_loc (hs y))]
    simp only [← es]
    exact (M.left.continuous_iff d hx ho').mpr continuous_subtype_val
  exact ⟨⟨⟨f,k,lft,rgt⟩,cr.subtype_mk _,cs.subtype_mk _⟩,er⟩

end Match

def CentralProj.refl (G : Subgroup (GL n ℂ)) : CentralProj G G where
  hom := G.subtype
  regular := regular_subtype_val
  rat := fun _ _ _ _ _ => rfl
  range := G.range_subtype
  central := by rw [Subgroup.ker_subtype]; exact bot_le

lemma SymGroup.image_domain (h : SymGroup L τ) :
    symH '' loc (lieLoc L) = domain L (symH τ) := by
  let M : Match L L := ⟨_,_,h.qred,.refl _,.refl _⟩
  obtain ⟨e,he⟩ := M.exists_ident h.qred h.hodge h rfl
  have hs (z) : (e z).val = symH z.val :=
    M.left.push_inj h.qred h.hodge (orbit_of_domain (e z).prop)
      (h.orbit_of_loc z.prop) (he z)
  apply subset_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact (hs ⟨z,hz⟩) ▸ (e ⟨z,hz⟩).prop
  · intro y hy
    obtain ⟨z,hz⟩ := e.surjective ⟨y,hy⟩
    exact ⟨_,z.prop,(hs z).symm.trans (congrArg Subtype.val hz)⟩

end OAI.NumberTheory.Transcendence.MixedTate.Jets
