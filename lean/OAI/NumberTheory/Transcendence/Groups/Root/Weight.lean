module

public import OAI.NumberTheory.Transcendence.Groups.Root.Defs
public import OAI.NumberTheory.Transcendence.Groups.Torus.Split
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Roots and coroots of reductive groups

Nondegeneracy of trace on reductive and torus Lie algebras gives
the familiar root vectors and brackets. This yields the sl₂ triples
and coroots.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.Root

attribute [local instance 100] LieRing.ofAssociativeRing

open Matrix Function

variable {n : Type} [Fintype n] [DecidableEq n]
variable {G L T : Subgroup (GL n ℂ)}

variable {χ ψ : T →* ℂˣ}

lemma diff_eq (χ : T →* ℂˣ) : diff χ = charLieDeriv χ := rfl

lemma diff_pairing (hr : Regular χ) (ν : ℂˣ →* T) (hν : Regular ν) :
    ∃ j : ℤ, diff χ (cocharLie ν hν) = j ∧ ∀ t, χ (ν t) = t ^ j := by
  obtain ⟨j,h⟩ := (regular_iff_zpowGroupHom _).mp (hr.monoidHom_comp hν)
  exact ⟨j, charLieDeriv_cocharLie _ hr _ hν _ h, DFunLike.ext_iff.mp h.symm⟩

lemma diff_int (ht : IsTorus T) (hr : Regular χ) (x : cocharacters T) :
    ∃ j : ℤ, diff χ (incl x) = j := by
  obtain ⟨ν,hν,e⟩ := ht.coe_mem_cocharacters.mp (show (incl x).val ∈ _ from x.prop)
  obtain ⟨j,hj,-⟩ := diff_pairing hr ν hν
  exact ⟨j, by rwa [← e]⟩

lemma incl_span [LieTheory] (ht : IsTorus T) :
    Submodule.span ℂ (Set.range (incl (T := T))) = ⊤ := by
  apply Submodule.map_injective_of_injective (lieOf T).toSubmodule.subtype_injective
  rw [Submodule.map_span, Submodule.map_subtype_top]
  refine Eq.trans ?_ ht.span_cocharacters
  congr 1
  ext
  constructor
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩; exact y.prop
  · exact fun hx => ⟨_, ⟨⟨_,hx⟩,rfl⟩,rfl⟩

lemma diff_mul (hr : Regular χ) (hs : Regular ψ) :
    diff (χ * ψ) = diff χ + diff ψ := by
  rw [diff, charDeriv_mul _ _ hr hs]
  rfl

lemma diff_one : diff (1 : T →* ℂˣ) = 0 := by simp [diff]

lemma diff_inv (hr : Regular χ) : diff χ⁻¹ = - diff χ := by
  rw [eq_neg_iff_add_eq_zero, ← diff_mul (show Regular (χ⁻¹ : T →* ℂˣ) from hr.inv) hr,
    show χ⁻¹ * χ = 1 from inv_mul_cancel χ, diff_one]

lemma eq_of_diff [TangentTheory] (ht : IsTorus T) (hr : Regular χ) (hs : Regular ψ)
    (e : diff χ = diff ψ) : χ = ψ := by
  have := ht.closed.affine_subgroup
  apply TangentTheory.eq_of_dmap ht.connected.univ_subgroup _ _ hr hs
  apply LinearMap.ext
  intro D
  rw [ZTangent.eq_smul_unitsDir (hr.dmapTo _ D), ZTangent.eq_smul_unitsDir (hs.dmapTo _ D),
    Regular.dmapTo_eval _ _ _ regular_units_val, Regular.dmapTo_eval _ _ _ regular_units_val]
  congr 1
  have := DFunLike.congr_fun e (tangentLie T D)
  simpa only [diff, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, charDeriv_eq] using this

def adjWeight (hle : T ≤ L) (χ : T →* ℂˣ) : Submodule ℂ (lieOf L) :=
  charWeight ((adjointRep L).comp (Subgroup.inclusion hle)) χ

lemma mem_adjWeight (hle : T ≤ L) (χ : T →* ℂˣ) (x : lieOf L) :
    x ∈ adjWeight hle χ ↔ InWeight L χ x.val := by
  simp only [adjWeight, mem_charWeight, MonoidHom.comp_apply, adjointRep_apply]
  constructor
  · intro h
    exact ⟨x.prop, fun t => (coe_lieConj (Subgroup.inclusion hle t) x).symm.trans
      (congrArg Subtype.val (h t))⟩
  · intro h t
    apply Subtype.ext
    rw [coe_lieConj]
    exact h.conj t

lemma iSup_adjWeight (ht : IsTorus T) (hle : T ≤ L) :
    ⨆ χ, adjWeight hle χ = ⊤ :=
  ht.diagonalizable.split (coeffRegular_adjointRep.comp (regular_subgroup_inclusion hle))

variable {e f h : Matrix n n ℂ}

lemma InWeight.regular (hle : T ≤ L) (he : InWeight L χ e) (hne : e ≠ 0) :
    Regular χ := by
  apply (coeffRegular_adjointRep.comp (regular_subgroup_inclusion hle)).regular_weight
  intro h
  exact hne (congrArg Subtype.val ((SetLike.ext_iff.mp h _).mp
    ((mem_adjWeight hle χ ⟨e,he.mem⟩).mpr he)))

lemma InWeight.act (hle : T ≤ L) (he : InWeight L χ e) (x : lieOf T) :
    ⁅x.val, e⁆ = diff χ x • e := by
  by_cases he0 : e = 0
  · simp [he0]
  have h := lieDeriv_charWeight
    (coeffRegular_adjointRep.comp (regular_subgroup_inclusion hle)).vRegular
    (he.regular hle he0) x ((mem_adjWeight hle χ ⟨e,he.mem⟩).mpr he)
  rw [lieDeriv_comp _ (vRegular_adjointRep L) _ (regular_subgroup_inclusion hle),
    lieDeriv_adjointRep] at h
  have h' := congrArg Subtype.val h
  change ⁅(lieMap _ _ x).val,e⁆ = diff χ x • e at h'
  rwa [coe_lieMap_inclusion] at h'

lemma InWeight.smul (he : InWeight L χ e) (c : ℂ) : InWeight L χ (c • e) where
  mem := (lieOf L).smul_mem c he.mem
  conj t := by rw [mul_smul_comm, smul_mul_assoc, he.conj, smul_comm]

lemma InWeight.bracket (he : InWeight L χ e) (hf : InWeight L ψ f) :
    InWeight L (χ * ψ) ⁅e,f⁆ where
  mem := (lieOf L).lie_mem he.mem hf.mem
  conj t := by
    rw [MonoidHom.mul_apply, Units.val_mul, mul_smul, ← lie_smul, ← smul_lie, ← he.conj,
      ← hf.conj]
    simp [LieRing.of_associative_ring_bracket, mul_sub, sub_mul, mul_assoc]

section

variable {A : Type} [Ring A] [Algebra ℂ A]

omit [Algebra ℂ A] in
private lemma leib (x y z : A) : ⁅x,y*z⁆ = ⁅x,y⁆ * z + y * ⁅x,z⁆ := by
  simp [LieRing.of_associative_ring_bracket, mul_sub, sub_mul, mul_assoc]

lemma nilpotent_shift [FiniteDimensional ℂ A] {x y : A} {c : ℂ} (hc : c ≠ 0)
    (h : ⁅x,y⁆ = c • y) : IsNilpotent y := by
  by_contra! hn
  have hi : (Set.range fun n : ℕ => (n : ℂ) * c).Infinite :=
    Set.infinite_range_of_injective fun i j e =>
      Nat.cast_injective (R := ℂ) (mul_right_cancel₀ hc e)
  exact hi ((LieAlgebra.ad ℂ A x).finite_hasEigenvalue.subset (by
    rintro _ ⟨i,rfl⟩
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := y^i)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h0 => hn ⟨i,h0⟩⟩
    change ⁅x,y^i⁆ = ((i : ℂ) * c) • _
    induction i with
    | zero => simp [LieRing.of_associative_ring_bracket]
    | succ i ih =>
      rw [pow_succ, leib, ih, h, smul_mul_assoc, mul_smul_comm, Nat.cast_succ, add_mul,
        one_mul, add_smul]))

private lemma heisenberg {x y z : A} (hy : IsNilpotent y) (h : ⁅x,y⁆ = z)
    (hxz : ⁅x,z⁆ = 0) (hyz : ⁅y,z⁆ = 0) : IsNilpotent z := by
  have hc : z*y = y*z := (sub_eq_zero.mp hyz).symm
  have d (i : ℕ) : ⁅x,y^(i+1)⁆ = ((i:ℂ)+1) • (y^i * z) := by
    induction i with
    | zero => simpa
    | succ i ih =>
      rw [pow_succ, leib, ih, h, smul_mul_assoc, mul_assoc, hc, ← mul_assoc, ← pow_succ,
        add_smul ((i+1 : ℕ) : ℂ), Nat.cast_succ, one_smul]
  have dz (i : ℕ) : ⁅x,z^i⁆ = 0 := by
    induction i with
    | zero => simp [LieRing.of_associative_ring_bracket]
    | succ i ih => rw [pow_succ, leib, ih, hxz, zero_mul, mul_zero, add_zero]
  suffices ∀ i j : ℕ, y^i * z^j = 0 → IsNilpotent z from
    hy.elim fun i hi => this i 0 (by rw [hi, zero_mul])
  intro i
  induction i with
  | zero => exact fun j hj => ⟨j, by simpa using hj⟩
  | succ i hi =>
    intro j hj
    have : ⁅x,y^(i+1) * z^j⁆ = 0 := by rw [hj, lie_zero]
    rw [leib,d,dz,mul_zero,add_zero,smul_mul_assoc,mul_assoc,← pow_succ'] at this
    exact hi _ ((smul_eq_zero.mp this).resolve_left (by exact_mod_cast Nat.succ_ne_zero i))

end

structure Base (L T : Subgroup (GL n ℂ)) : Prop where
  closed : ZClosed (SetLike.coe L)
  connected : ZConnected (SetLike.coe L)
  reductive : Reductive L
  torus : IsMaxTorus L T

lemma InWeight.trace_act (hle : T ≤ L) (he : InWeight L χ e) (f : Matrix n n ℂ)
    (x : lieOf T) :
    (⁅e,f⁆ * x.val).trace = diff χ x * (e * f).trace := by
  rw [← smul_eq_mul (diff χ x), ← trace_smul, ← smul_mul_assoc, ← he.act hle,
    LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket,
    sub_mul, sub_mul, trace_sub, trace_sub, trace_mul_cycle e, trace_mul_cycle e x.val f]

lemma InWeight.trace_orthogonal (he : InWeight L χ e) (hf : InWeight L ψ f)
    (hne : ψ ≠ χ⁻¹) : (e*f).trace = 0 := by
  by_contra h
  apply hne
  refine MonoidHom.ext fun t => ?_
  apply mul_left_cancel (a := χ t)
  rw [MonoidHom.inv_apply, mul_inv_cancel]
  apply Units.ext
  rw [Units.val_mul, Units.val_one]
  apply mul_right_cancel₀ h
  rw [one_mul, mul_assoc, ← smul_eq_mul, ← smul_eq_mul (ψ t : ℂ), ← trace_smul,
    ← trace_smul, ← mul_smul_comm, ← smul_mul_assoc, ← hf.conj, ← he.conj]
  simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [trace_mul_comm, mul_assoc, mul_assoc, Units.inv_mul, mul_one]

lemma eq_of_trace_torus [LieTheory] (ht : IsTorus T) {x y : Matrix n n ℂ}
    (hx : x ∈ lieOf T) (hy : y ∈ lieOf T)
    (h : ∀ z : lieOf T, (x*z.val).trace = (y*z.val).trace) :
    x = y := by
  rw [← sub_eq_zero]
  apply ht.closed.lieMore.trace_ext ht.reductive (sub_mem hx hy)
  intro z hz
  rw [sub_mul, trace_sub]
  exact sub_eq_zero.mpr (h ⟨z,hz⟩)

namespace Base

variable [TorusTheory] (b : Base L T)
include b

lemma weight_one : InWeight L (1 : T →* ℂˣ) e ↔ e ∈ lieOf T := by
  constructor
  · intro he
    apply TorusTheory.centralizer b.closed b.reductive b.torus he.mem
    intro t ht
    simpa using he.conj ⟨t,ht⟩
  · intro he
    refine ⟨lieOf_mono b.torus.le he, fun t => ?_⟩
    have hle : T ≤ subgroupCenter T := fun _ hx =>
      mem_subgroupCenter.mpr ⟨hx,fun _ hy => b.torus.commute hy hx⟩
    have hf := (b.torus.closed.lieAPI.mem_lieOf_subgroupCenter
      ⟨e,he⟩).mp (lieOf_mono hle he) t
    simpa using congrArg Subtype.val hf

lemma commute {x y : Matrix n n ℂ} (hx : x ∈ lieOf T) (hy : y ∈ lieOf T) :
    Commute x y :=
  sub_eq_zero.mp (show ⁅x,y⁆ = 0 by
    simpa [diff_one] using (b.weight_one.mpr hy).act b.torus.le ⟨x,hx⟩)

lemma pairing (he : InWeight L χ e) (hne : e ≠ 0) :
    ∃ f, InWeight L χ⁻¹ f ∧ (e*f).trace ≠ 0 := by
  by_contra! hn
  apply hne
  apply b.closed.lieMore.trace_ext b.reductive he.mem
  intro y hy
  have hy' : (⟨y,hy⟩ : lieOf L) ∈ ⨆ ψ, adjWeight b.torus.le ψ := by
    rw [iSup_adjWeight b.torus.toIsTorus b.torus.le]; trivial
  refine Submodule.iSup_induction (motive := fun z => (e*z.val).trace = 0) _ hy' ?_ ?_ ?_
  · intro ψ z hz
    rw [mem_adjWeight] at hz
    rcases eq_or_ne ψ χ⁻¹ with rfl|h
    · exact hn z hz
    · exact he.trace_orthogonal hz h
  · simp
  · intro x z hx hz
    simp [mul_add,hx,hz]

lemma mem_bracket (he : InWeight L χ e) (hf : InWeight L χ⁻¹ f) :
    ⁅e,f⁆ ∈ lieOf T :=
  b.weight_one.mp (by rw [← mul_inv_cancel χ]; exact he.bracket hf)

lemma bracket_zero (he : InWeight L χ e) (hf : InWeight L χ⁻¹ f)
    (h : (e*f).trace = 0) : ⁅e,f⁆ = 0 := by
  apply b.torus.closed.lieMore.trace_ext b.torus.reductive (b.mem_bracket he hf)
  exact fun x hx => (he.trace_act b.torus.le f ⟨x,hx⟩).trans (by rw [h,mul_zero])

lemma exists_diff_ne_zero (hr : IsRoot L χ) : ∃ x, diff χ x ≠ 0 := by
  by_contra! hn
  exact hr.ne (eq_of_diff b.torus.toIsTorus hr.regular regular_const
    (by rw [diff_one]; exact LinearMap.ext hn))

lemma nilpotent (hr : IsRoot L χ) (he : InWeight L χ e) : IsNilpotent e := by
  obtain ⟨x,hx⟩ := b.exists_diff_ne_zero hr
  exact nilpotent_shift hx (he.act b.torus.le x)

lemma diff_bracket_ne_zero (hr : IsRoot L χ)
    (he : InWeight L χ e) (hf : InWeight L χ⁻¹ f) (hp : (e*f).trace ≠ 0) :
    diff χ ⟨⁅e,f⁆,b.mem_bracket he hf⟩ ≠ 0 := by
  intro hz
  let y : lieOf T := ⟨_, b.mem_bracket he hf⟩
  change diff χ y = 0 at hz
  have hn : IsNilpotent y.val := by
    obtain ⟨x,hx⟩ := b.exists_diff_ne_zero hr
    refine heisenberg (y := f) ?_ (x := e) rfl ?_ ?_
    · exact nilpotent_shift (by rw [diff_inv hr.regular]; simpa)
        (hf.act b.torus.le x)
    · rw [← lie_skew, he.act b.torus.le, hz, zero_smul, neg_zero]
    · rw [← lie_skew, hf.act b.torus.le, diff_inv hr.regular, LinearMap.neg_apply, hz,
        neg_zero, zero_smul, neg_zero]
  obtain ⟨x,hx⟩ := b.exists_diff_ne_zero hr
  have ht : (⁅e,f⁆ * x.val).trace = 0 :=
    (isNilpotent_trace_of_isNilpotent ((b.commute y.prop x.prop).isNilpotent_mul_right hn)).eq_zero
  rw [he.trace_act b.torus.le] at ht
  exact mul_ne_zero hx hp ht

lemma exists_coroot (hr : IsRoot L χ) : ∃ h, IsCoroot L χ h := by
  obtain ⟨e,hne,he⟩ := hr.exists_ne
  obtain ⟨f,hf,hp⟩ := b.pairing he hne
  let y : lieOf T := ⟨_, b.mem_bracket he hf⟩
  let c := 2 / diff χ y
  let x := c • y
  have hx : diff χ x = 2 := by
    rw [map_smul, smul_eq_mul]
    exact div_mul_cancel₀ 2 (b.diff_bracket_ne_zero hr he hf hp)
  have htr : IsSl2Triple x.val e (c • f) := by
    constructor
    · intro hy
      rw [show x = 0 from Subtype.ext hy, map_zero] at hx
      norm_num at hx
    · rw [lie_smul]; rfl
    · rw [he.act b.torus.le, hx]
      simp [two_smul]
    · rw [(hf.smul c).act b.torus.le, diff_inv hr.regular, LinearMap.neg_apply, hx]
      simp [two_smul]
  exact ⟨⟨_, TorusTheory.sl2 b.torus.toIsTorus x.prop htr⟩,
    hr, e, c • f, he, hf.smul _, htr⟩

omit [TorusTheory] in
lemma diff_coroot {h : cocharacters T} (hh : IsCoroot L χ h) :
    diff χ (incl h) = 2 := by
  obtain ⟨e,f,he,_,ht⟩ := hh.triple
  apply smul_left_injective ℂ ht.e_ne_zero
  dsimp only
  rw [← he.act b.torus.le]
  change ⁅h.val,e⁆ = _
  simpa [two_smul] using ht.3

omit [TorusTheory] in
lemma trace_coroot {h : cocharacters T} (hh : IsCoroot L χ h) (x : lieOf T) :
    2 * (h.val * x.val).trace = diff χ x * (h.val * h.val).trace := by
  obtain ⟨e,f,he,_,ht⟩ := hh.triple
  have ht' := he.trace_act b.torus.le f
  simp_rw [ht.2] at ht'
  have he' : (h.val * h.val).trace = 2 * (e*f).trace :=
    (ht' (incl h)).trans (by rw [b.diff_coroot hh])
  rw [he', ht', mul_left_comm]

lemma eq_coroot {h k : cocharacters T} (hh : IsCoroot L χ h)
    (hk : diff χ (incl k) = 2)
    (ht : ∀ x : lieOf T, 2 * (k.val*x.val).trace = diff χ x * (k.val*k.val).trace) :
    h = k := by
  have e₁ := b.trace_coroot hh (incl k)
  have e₂ := ht (incl h)
  rw [b.diff_coroot hh] at e₂
  rw [hk] at e₁
  replace e₁ : (h.val * k.val).trace = _ := mul_left_cancel₀ two_ne_zero e₁
  replace e₂ : (k.val * h.val).trace = _ := mul_left_cancel₀ two_ne_zero e₂
  apply Subtype.ext
  apply eq_of_trace_torus b.torus.toIsTorus (incl h).prop (incl k).prop
  intro x
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 from two_ne_zero)
  change 2 * (h.val * _).trace = 2 * (k.val * _).trace
  rw [b.trace_coroot hh, ht, ← e₁, ← e₂, trace_mul_comm h.val]

lemma exists_unique_coroot (hr : IsRoot L χ) : ∃! h, IsCoroot L χ h := by
  obtain ⟨h,hh⟩ := b.exists_coroot hr
  exact ⟨h,hh,fun _ hk => b.eq_coroot hk (b.diff_coroot hh) (b.trace_coroot hh)⟩

lemma root_inv (hr : IsRoot L χ) : IsRoot L χ⁻¹ := by
  obtain ⟨_,hh⟩ := b.exists_coroot hr
  obtain ⟨_,f,_,hf,ht⟩ := hh.triple
  exact ⟨(inv_ne_one (a := χ)).mpr hr.ne, hr.regular.inv, f, ht.f_ne_zero, hf⟩

end Base

end OAI.NumberTheory.Transcendence.Groups.Root
