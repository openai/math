module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.BettiParabolic
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import OAI.NumberTheory.Transcendence.Modularity.Aut.GDecomp
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveDisks
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
public import Mathlib.NumberTheory.Modular
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# Free groups and ordinary lifting

We show that subgroups of SL₂(ℤ) acting freely on ℍ are free groups.
Consequence for Betti symbols: across equivariant coefficient surjections,
one can lift ordinary cocycles at sufficiently small level. We give a direct
proof via loop data, without spectral sequences or any Manin presentation.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Pat

open Function

/-! ## A subgroup lemma for free products -/

section

variable {G J : Type} [Group G] [Group J]

private theorem free_embedding [IsFreeGroup G] (f : J →* G) (hf : Injective f) :
    IsFreeGroup J :=
  IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hf).symm

private theorem label {X : Type} [MulAction G X]
    (free : ∀ (g : G) (x : X), g • x = x → g = 1) :
    ∃ p : X → G, ∀ (g : G) x, p (g • x) = g * p x := by
  let q := Quotient.mk (MulAction.orbitRel G X)
  have reach (x) : ∃ a : G, a • (q x).out = x :=
    Quotient.exact (Quotient.out_eq (q x)).symm
  choose p hp using reach
  refine ⟨p, fun g x => ?_⟩
  rw [← inv_mul_eq_one]
  apply free _ (q (g • x)).out
  rw [mul_smul, inv_smul_eq_iff, hp, mul_smul,
    show q (g • x) = q x from Quotient.sound ⟨g, rfl⟩, hp]

open Monoid

attribute [local simp] Function.End.mul_def Function.End.one_def

private theorem free_stabilizer {I X : Type} [MulAction G X] (x₀ : X)
    (A : I → Subgroup G) (hb : Bijective (CoprodI.lift (fun i => (A i).subtype)))
    (free : ∀ i (a : A i) (x : X), a • x = x → a = 1) :
    IsFreeGroup (MulAction.stabilizer G x₀) := by
  choose p hp using fun i => label (free i)
  let b i x := FreeGroup.of (p i x).val
  let twist (i) (a : A i) (y : X × FreeGroup G) :=
    (a • y.1, b i (a • y.1) * (b i y.1)⁻¹ * y.2)
  let paint (i) : (A i) →* Function.End (X × FreeGroup G) :=
    { toFun := twist i
      map_one' := by funext y; simp [twist]
      map_mul' := by
        intro a a'
        funext y
        change twist i (a * a') y = twist i a (twist i a' y)
        simp [twist, mul_smul, mul_assoc] }
  let e := MulEquiv.ofBijective _ hb
  let act := (CoprodI.lift paint).comp e.symm.toMonoidHom
  let read := FreeGroup.lift (id : G → G)
  have spec (g : G) (x : X) :
      ∃ w : FreeGroup G, read w = g ∧ ∀ z, act g (x, z) = (g • x, w * z) := by
    obtain ⟨m, rfl⟩ := e.surjective g
    induction m using CoprodI.induction_on generalizing x with

    | one => exact ⟨1, by simp, by simp⟩
    | mul m n ih jh =>
      obtain ⟨v, hv, a⟩ := jh x
      obtain ⟨w, hw, c⟩ := ih (e n • x)
      refine ⟨w * v, by rw [map_mul, map_mul, hv, hw], fun z => ?_⟩
      rw [map_mul, map_mul]
      change act (e m) (act (e n) (x, z)) = ((e m * e n) • x, (w * v) * z)
      rw [a, c, mul_smul, mul_assoc]
    | of i a =>
      have ev : e (CoprodI.of a) = a.val := CoprodI.lift_of (fun i => (A i).subtype) a
      refine ⟨b i (a • x) * (b i x)⁻¹, ?_, fun z => ?_⟩
      · simp [read, b, hp, ev]
      · change CoprodI.lift paint (e.symm _) _ = _
        rw [e.symm_apply_apply, CoprodI.lift_of, ev]
        rfl

  let H := MulAction.stabilizer G x₀
  let fn (g : H) := (act g.val (x₀, 1)).2
  have fn_spec (g : H) :
      read (fn g) = g.val ∧ ∀ z, act g.val (x₀, z) = (x₀, fn g * z) := by
    obtain ⟨w, hw, a⟩ := spec g.val x₀
    simp [fn, a, hw, show g.val • x₀ = x₀ from g.prop]
  let lift : H →* FreeGroup G :=
    { toFun := fn
      map_one' := by simp [fn]
      map_mul' := fun g k => by
        change (act (g.val * k.val) (x₀, 1)).2 = _
        rw [map_mul]
        change (act g.val (act k.val (x₀, 1))).2 = _
        rw [(fn_spec k).2, (fn_spec g).2, mul_one] }
  exact free_embedding lift (fun g k eq =>
    Subtype.ext ((fn_spec g).1.symm.trans ((congrArg read eq).trans (fn_spec k).1)))

/-- If G acting on Y decomposes as free product of subgroups,
each fixing a point, any group acting freely via G is free.

Proof by labeling: on the coset space, each factor acts freely. For each
factor one can label the moves by elements of `FreeGroup G`, evaluating
back to G, compatibly with composition within the factor (use paths from
a point chosen per orbit). Hence labels for the whole free product action.
At the identity coset this embeds the stabilizer into a free group, so
apply Nielsen-Schreier. -/
private theorem free_action {I Y : Type} [MulAction G Y] [Nonempty Y]
    (A : I → Subgroup G)
    (hb : Bijective (CoprodI.lift (fun i => (A i).subtype)))
    (fix : ∀ i, ∃ y : Y, ∀ a ∈ A i, a • y = y)
    (f : J →* G) (free : ∀ j (y : Y), f j • y = y → j = 1) :
    IsFreeGroup J := by
  have inj : Injective f := (injective_iff_map_eq_one f).mpr fun j e =>
    free j (Classical.ofNonempty) (by simp [e])
  have : IsFreeGroup f.range := by
    rw [← MulAction.stabilizer_quotient f.range]
    refine free_stabilizer _ A hb (fun i a x => ?_)
    obtain ⟨y, hy⟩ := fix i
    induction x using QuotientGroup.induction_on with
    | H g =>
      intro h
      obtain ⟨j, ej⟩ := (QuotientGroup.eq (a := g) (b := a.val * g)).mp h.symm
      have : j = 1 := free j (g⁻¹ • y) (by simp [ej, mul_smul, hy _ a.prop])
      subst j
      exact Subtype.ext (by simpa [inv_mul_eq_one] using ej.symm)
  exact IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective inj).symm

end

/-! ## Modular group -/

open scoped MatrixGroups
open UpperHalfPlane

namespace FreeMod

open ModularGroup Monoid

local notation "L" => SL(2, ℤ)

private abbrev deck := (MulAction.toPermHom L ℍ).range
private abbrev q : L →* deck := (MulAction.toPermHom L ℍ).rangeRestrict

private theorem apply (g) (z : ℍ) : q g • z = g • z := rfl

private theorem q_neg (g) : q (-g) = q g :=
  Subtype.ext (Equiv.ext (fun z => SL_neg_smul g z))

private def place : Bool → ℍ
  | false => I
  | true => ρ

private def fix (i : Bool) := MulAction.stabilizer deck (place i)

private theorem qs : Surjective q := MonoidHom.rangeRestrict_surjective _

private theorem fixed_false : q S ∈ fix false := stabilizer_I.mpr (by simp)
private theorem fixed_true : q (S * T) ∈ fix true := stabilizer_ρ.mpr (by simp)
private theorem fixed_other : q (T⁻¹ * S) ∈ fix true := stabilizer_ρ.mpr (by simp)

private abbrev assembly := CoprodI.lift (fun i => (fix i).subtype)

private theorem surj : Surjective assembly := by
  let H := assembly.range.comap q
  have inH (i) {g} (h : q g ∈ fix i) : g ∈ H :=
    ⟨CoprodI.of (M := fun i => (fix i : Type)) (i := i) ⟨_, h⟩, CoprodI.lift_of _ _⟩
  have hS := inH _ fixed_false
  have full : ⊤ ≤ H := by
    rw [← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le,
      Set.insert_subset_iff, Set.singleton_subset_iff]
    exact And.intro hS ((H.mul_mem_cancel_left hS).mp (inH _ fixed_true))
  intro x
  obtain ⟨g, rfl⟩ := qs x
  exact full (Subgroup.mem_top g)

private theorem reS (z : ℍ) : (S • z).re = -z.re / Complex.normSq z := by
  rw [modular_S_smul, ←coe_re, coe_mk, Complex.inv_re]
  simp

private theorem normSq_pos (z : ℍ) : 0 < Complex.normSq z :=
  Complex.normSq_pos.mpr z.ne_zero

private theorem three : 3 ≤ Cardinal.mk (fix true) := by
  let tri : Fin 3 → fix true := ![1, ⟨_, fixed_true⟩, ⟨_, fixed_other⟩]
  have number (i) : ((tri i).val • I).re = - (i.val : ℝ) / 2 := by
    fin_cases i
    · change ((1 : deck) • I).re = _
      simp
    · change ((S * T) • I).re = _
      rw [mul_smul, reS, Complex.normSq_apply, coe_re, coe_im, re_T_smul, im_T_smul]
      norm_num
    · change ((T⁻¹ * S) • I).re = _
      rw [mul_smul, re_T_inv_smul, reS]
      norm_num
  have inj : Injective tri := by
    intro i j e
    have : (i.val : ℝ) = j.val := by
      have h := number i
      rw [e, number] at h
      linarith
    exact Fin.ext (by exact_mod_cast this)
  simpa using Cardinal.mk_le_of_injective inj

private theorem alternatives (x : deck) (hx : x ∈ fix false) :
    x = 1 ∨ x = q S := by
  obtain ⟨g, rfl⟩ := qs x
  have h := stabilizer_I.mp (show g • I = I from hx)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl <;> simp [q_neg]

private theorem choices (x : deck) (hx : x ∈ fix true) :
    x = 1 ∨ x = q (S * T) ∨ x = q (T⁻¹ * S) := by
  obtain ⟨g, rfl⟩ := qs x
  have h := stabilizer_ρ.mp (show g • ρ = ρ from hx)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [q_neg]

private def side : Bool → Set ℍ
  | false => {z | 0 < z.re}
  | true => {z | z.re < 0}

private theorem inj : Injective assembly := by
  refine CoprodI.lift_injective_of_ping_pong _ (Or.inr ⟨true, three⟩) side ?_ ?_ ?_
  · rintro (_ | _)
    · exact ⟨T • I, show 0 < (T • I).re by rw [re_T_smul]; simp⟩
    · exact ⟨T⁻¹ • I, show (T⁻¹ • I).re < 0 by rw [re_T_inv_smul]; simp⟩
  · have d : Disjoint (side false) (side true) :=
      Set.disjoint_left.mpr (fun z (h : 0 < z.re) => lt_asymm h)
    rintro (_|_) (_|_) h <;> try contradiction
    · exact d
    · exact d.symm

  · rintro i j hij ⟨x, hx⟩ hn _ ⟨z, hz, rfl⟩
    change x • z ∈ side i
    have ne : x ≠ 1 := fun e => hn (Subtype.ext e)
    cases i <;> cases j <;> try contradiction
    · rw [(alternatives x hx).resolve_left ne, apply]
      change z.re < 0 at hz
      change 0 < (S • z).re
      rw [reS]
      exact div_pos (neg_pos.mpr hz) (normSq_pos _)
    · change 0 < z.re at hz
      change (x • z).re < 0
      rcases (choices x hx).resolve_left ne with h|h
      · rw [h, apply, mul_smul, reS, re_T_smul]
        exact div_neg_of_neg_of_pos (by linarith) (normSq_pos _)
      · rw [h, apply, mul_smul, re_T_inv_smul, reS]
        exact sub_neg.mpr (lt_trans
          (div_neg_of_neg_of_pos (by linarith) (normSq_pos _)) zero_lt_one)

/-- A subgroup acting freely on ℍ is a free group. -/
theorem freeSL (H : Subgroup L) (h : ∀ g ∈ H, ∀ z : ℍ, g • z = z → g = 1) :
    IsFreeGroup H :=
  free_action fix ⟨inj, surj⟩ (fun i => ⟨place i, fun _ ha => ha⟩)
    (q.comp H.subtype) (fun g y hy => Subtype.ext (h _ g.prop y hy))

end FreeMod

open GLQr GLAd
open CongruenceSubgroup MixedTate.Elliptic.MCurve

/-! ## Loop groups at small level -/

variable {H : Subgroup GLAd} {M : ℕ} {g : GLAd}

private theorem loop_le (hM : 3 ≤ M) (hn : H ≤ Kp M) (hg : g ∈ K) :
    loop H g ≤ (Gamma M).map sl := by
  let : NeZero M := ⟨by omega⟩
  intro x hx
  refine (ad_mem_Kp M x).mp ?_
  simpa [mul_assoc] using
    (Subgroup.mem_normalizer_iff.mp (Kp_normal M hg) _).mp (hn (mem_loop.mp hx))

theorem loop_free (hM : 3 ≤ M) (hn : H ≤ Kp M) (hg : g ∈ K) :
    IsFreeGroup (loop H g) := by
  have : IsFreeGroup (Gamma M) :=
    FreeMod.freeSL _ (fun _ hx _ => (IsNeat.gamma hM le_rfl).free hx)
  have : IsFreeGroup ((Gamma M).map sl) :=
    IsFreeGroup.ofMulEquiv (Subgroup.equivMapOfInjective _ _ injective_sl)
  exact free_embedding (Subgroup.inclusion (loop_le hM hn hg)) (Subgroup.inclusion_injective _)

open ModularGroup in
theorem loop_upper (hM : 3 ≤ M) (hn : H ≤ Kp M) (hg : g ∈ K) :
    loop H g ⊓ upper ≤ Subgroup.zpowers (sl T) := by
  rintro a ⟨ha, u⟩
  obtain ⟨x, hx, rfl⟩ := loop_le hM hn hg ha
  change sl x ∈ upper at u
  rw [mem_upper, sl_entry, Int.cast_eq_zero] at u
  let z : ℍ := ⟨2 * Complex.I, by simp⟩
  have hz : 1 < z.im := by rw [←coe_im]; norm_num [z]
  obtain ⟨_, e⟩ := exists_eq_T_zpow_of_c_eq_zero u
  obtain ⟨n, rfl⟩ := translate_high (IsNeat.gamma hM le_rfl) 1 x
    (by rw [one_mul, inv_one, mul_one]; exact hx) z hz (by rw [e, im_T_zpow_smul]; exact hz)
  exact ⟨n, (map_zpow ..).symm⟩

theorem loop_generator (hM : 3 ≤ M) (hn : H ≤ Kp M) (hg : g ∈ K) :
    ∃ t : loop H g, t.val ∈ upper ∧
      ∀ a : loop H g, a.val ∈ upper → a ∈ Subgroup.zpowers t := by
  let U := loop H g ⊓ upper
  have : IsCyclic U :=
    isCyclic_of_injective (Subgroup.inclusion (loop_upper hM hn hg))
      (Subgroup.inclusion_injective _)
  obtain ⟨t, ht⟩ := IsCyclic.exists_generator (α := U)
  refine ⟨⟨_, t.prop.1⟩, t.prop.2, fun a ha => ?_⟩
  obtain ⟨n, e⟩ := ht ⟨a, a.prop, ha⟩
  exact ⟨n, Subtype.ext (congrArg (Subtype.val : U → _) e)⟩

/-! ## Ordinary lifting -/

variable {R S V W G : Type} [CommRing R] [CommRing S] [Group G]
  [AddCommGroup V] [AddCommGroup W] [Module R V] [Module S W]

open Multiplicative SemidirectProduct

private def aut (τ : Representation R G V) : G →* MulAut (Multiplicative V) where
  toFun g := AddEquiv.toMultiplicative
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv R V) (τ.toHomUnits g)).toAddEquiv
  map_one' := MulEquiv.ext fun x => by
    change τ 1 (toAdd x) = toAdd x
    simp
  map_mul' a b := MulEquiv.ext fun x => by
    change τ (a * b) (toAdd x) = τ a (τ b (toAdd x))
    simp

private theorem lift_right [IsFreeGroup G]
    {τ : Representation R G V} {ν : Representation S G W} (i : V →+ W)
    (hi : ∀ g v, i (τ g v) = ν g (i v)) (hs : Surjective i)
    (c : G → W) (law : ∀ a b, c (a * b) = ν b⁻¹ (c a) + c b) :
    ∃ d : G → V, (∀ a b, d (a * b) = τ b⁻¹ (d a) + d b) ∧ ∀ a, i (d a) = c a := by
  let sectionHom : G →* Multiplicative W ⋊[aut ν] G :=
    { toFun := fun a => ⟨ofAdd (c a⁻¹), a⟩
      map_one' := SemidirectProduct.ext (by simpa using (law 1 1).symm) rfl
      map_mul' := fun a b => SemidirectProduct.ext (by
        change c (a * b)⁻¹ = c a⁻¹ + ν a (c b⁻¹)
        rw [mul_inv_rev, law, inv_inv, add_comm]) rfl }

  let m : Multiplicative V ⋊[aut τ] G →* Multiplicative W ⋊[aut ν] G :=
    SemidirectProduct.map (AddMonoidHom.toMultiplicative i) (.id _) (fun g =>
      MonoidHom.ext fun x => hi g (toAdd x))
  choose v hv using fun a => hs (c a⁻¹)
  let u : G →* Multiplicative V ⋊[aut τ] G :=
    IsFreeGroup.lift fun j => ⟨ofAdd (v (IsFreeGroup.of j)), IsFreeGroup.of j⟩
  have e : m.comp u = sectionHom := by
    refine IsFreeGroup.ext_hom (fun j => ?_)
    unfold u
    rw [MonoidHom.comp_apply, IsFreeGroup.lift_of]
    exact SemidirectProduct.ext (hv _) rfl
  have eq (a) : m (u a) = sectionHom a := DFunLike.congr_fun e a
  have er (a) : (u a).right = a := congrArg SemidirectProduct.right (eq a)
  refine ⟨fun a => toAdd (u a⁻¹).left, ?_, fun a => ?_⟩
  · intro a b
    dsimp only
    rw [mul_inv_rev, map_mul, mul_left, er, toAdd_mul, add_comm]
    rfl
  · exact (show i _ = c a⁻¹⁻¹ from
      congrArg (fun x => toAdd x.left) (eq a⁻¹)).trans (congrArg c (inv_inv a))

theorem meets_K (A : Subgroup GLQr) (hu : upper ≤ A) (H : Subgroup GLAd) :
    Meets A H (K : Set GLAd) := by
  intro g
  obtain ⟨a, ha, hk⟩ := GLAd.exists_upper g
  exact ⟨_, hk, a⁻¹, A.inv_mem (hu (mem_upper.mpr ha)), by simp [mul_assoc]⟩

theorem ordinary_lift
    (hM : 3 ≤ M) (hn : H ≤ Kp M)
    {τ : Representation R H V} {ν : Representation S H W} (i : V →+ W)
    (hi : ∀ g v, i (τ g v) = ν g (i v)) (hs : Surjective i)
    {c} (hc : IsCocycle c) (hl : IsLevel ν c) :
    ∃ d, IsCocycle d ∧ IsLevel τ d ∧ i ∘ d = c := by
  refine lift_of_loop i hi hs hc hl (meets_K _ le_top H) ?_
  intro x hx
  let t := turn H x
  let := loop_free hM hn hx
  obtain ⟨d, law, e⟩ := lift_right (τ := τ.comp t) (ν := ν.comp t) i
    (fun a => hi _) hs (fun a => c (a, x)) (fun a b => by
      rw [MonoidHom.comp_apply, map_inv]
      exact hc.loopLaw hl x _ a.prop _ b.prop)

  classical
  simp only [MonoidHom.comp_apply, map_inv] at law
  refine ⟨fun a => if h : a ∈ loop H x then d ⟨a, h⟩ else 0, ?_, ?_⟩
  · intro a ha b hb
    simp only [ha, hb, (loop _ _).mul_mem ha hb, dite_true]
    exact law ⟨_, ha⟩ ⟨_, hb⟩
  · intro a ha
    simp only [dite_eq_left ha]
    exact e ⟨_, ha⟩

end OAI.NumberTheory.Transcendence.Modularity.Pat
