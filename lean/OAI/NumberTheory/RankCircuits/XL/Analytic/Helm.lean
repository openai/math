module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Content
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Generic
public import OAI.NumberTheory.RankCircuits.XL.Reef.Uniform
import Mathlib.Algebra.AlgebraicCard
import OAI.Algebra.Order.MultiplicationBounds

/-!
# Elliptic torsion at the generic point

We evaluate at a τ with transcendental j. Thus checking all identities
reduces to checking at this one fiber. We reuse the project's earlier
period uniformization results (core EC and XL Reef).

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

open UpperHalfPlane ModularForm

variable [Weighted]

omit [Weighted] in
lemma roots_cyc (N : ℕ) [NeZero N] : HasRoots cycConst N :=
  fun _ => mem_cyc_of_pow_eq_one (NeZero.ne N)

lemma spot_cyc {τ : ℍ} (hτ : Transcendental ℚ (j τ)) (x : Xcyc) :
    spot τ x ≤ 1 := by
  by_contra! h
  obtain ⟨N,hN,hm⟩ := full_cover x
  have : NeZero N := ⟨hN.ne'⟩
  have hx : (x : X) ∈ fiber N cycConst := mem_fiber.mpr ⟨hm,x.prop⟩
  obtain ⟨z,hz,hp⟩ := flat_pin (roots_cyc N) ((spot_place τ).flat _) ⟨_,hx,h⟩
  change spot τ (pin z) < 1 at hp
  cases z with
  | none =>
      rw [pin,map_inv₀,inv_lt_one₀ ((spot τ).pos jX_ne)] at hp
      exact (jX_light.spot_le τ).not_gt hp
  | some c =>
      have e : c = j τ := res_unique (spot_place τ) hp (spot_pin τ)
      change IsAlgebraic cycConst c at hz
      rw [e] at hz
      let i := IsScalarTower.toAlgHom ℚ cycConst ℂ
      have : Algebra.IsAlgebraic ℚ cycConst :=
        ⟨fun a => (isAlgebraic_algHom_iff i i.injective).mp (alg_cyc a.prop)⟩
      exact hτ (hz.isIntegral.trans_isAlgebraic ℚ)

lemma sight : ∃ τ, Transcendental ℚ (j τ) ∧ ∃ ι : Xcyc →+* ℂ,
    ∀ x : Xcyc, Light (x : X) → ι x = face x τ := by
  obtain ⟨a,ha⟩ : ∃ a : ℂ, Transcendental ℚ a := by
    by_contra! h
    have := Complex.ofReal_injective.uncountable
    exact Set.not_countable_univ ((Algebraic.countable ℚ ℂ).mono (fun a _ => not_not.mp (h a)))
  obtain ⟨τ,rfl⟩ := j_surj a
  choose r hr using fun x => spot_residue (spot_cyc ha x)
  have hv := spot_place τ
  have un {x c} (h : spot τ ((x : Xcyc) - constX c) < 1) : r x = c :=
    res_unique hv (hr x) h
  let ι : Xcyc →+* ℂ :=
    { toFun := r
      map_zero' := un (by simp)
      map_one' := un (by simp)
      map_add' := fun x y => un (by
        rw [Subfield.coe_add,map_add,add_sub_add_comm]
        exact lt_of_le_of_lt (hv.nonarch _ _) (max_lt (hr x) (hr y)))
      map_mul' := fun x y => un (by
        have sub (a b c d : X) : a*b-c*d = (a-c)*b + c*(b-d) := by ring
        rw [Subfield.coe_mul,map_mul,sub]
        apply lt_of_le_of_lt (hv.nonarch _ _)
        rw [map_mul,map_mul]
        exact max_lt (OAI.OrderedMultiplication.mul_lt_one_of_left_lt (spot τ |>.nonneg _) (hr x) (spot_cyc ha y))
          (OAI.OrderedMultiplication.mul_lt_one_of_right_lt (hv.trivial_le _) (spot τ |>.nonneg _) (hr y))) }
  refine ⟨τ,ha,ι,fun x hx => un ?_⟩
  rw [(hx.sub (.const _)).spot_lt,hx.face_sub (.const _),face_const,Pi.sub_apply,sub_self]

lemma weight_prop : ∃ u : ℍ → ℂ, Wired 3 cycConst 1 u ∧ ∀ z, u z ≠ 0 := by
  have d := apart_std (N := 3) le_rfl
  let v := asRow (east 3)
  have h : v + v ≠ 0 := by decide +revert
  refine ⟨_, (wired_torsion (roots_cyc 3) (Or.inr rfl) (asRow_ne d.left)).div
    (d.wired (roots_cyc 3)) d.tx_ne, fun z => ?_⟩
  exact div_ne_zero ((torsionY_zero z).not.mpr h) (d.tx_ne z)

open OAI.NumberTheory.Transcendence (tatePeriod tatePeriod_ne_zero)

structure WeightField (ι : Xcyc →+* ℂ) (τ : ℍ) (a : ℂ) : Prop where
  transcendental : Transcendental ℚ (j τ)
  ne : a ≠ 0
  sweep {N : ℕ} [NeZero N] (k : ℕ) {f} (hf : Wired N cycConst k f) :
    f τ / a ^ k ∈ ι.fieldRange

lemma weight_field : ∃ ι τ a, WeightField ι τ a := by
  obtain ⟨τ,ht,ι,hι⟩ := sight
  obtain ⟨u,hu,hn⟩ := weight_prop
  refine ⟨ι,τ,u τ,ht,hn τ,?_⟩
  intro N _ k f hf
  have h : Wired (3*N) cycConst 0 (f / u ^ k) :=
    ((hf.level (dvd_mul_left ..)).div ((hu.pow k).level (dvd_mul_right ..))
      (fun z => pow_ne_zero _ (hn z))).cast (by simp)
  have hw := works h.weak
  exact ⟨⟨_, (mem_fiber.mp h.fiber).2⟩, (hι _ hw.light).trans (congrFun hw.face_shape τ)⟩

structure Fleet (ι : Xcyc →+* ℂ) (T : EC.Theta) : Prop where
  transcendental : Transcendental ℚ (pairJ T.pair)
  a : T.A ∈ ι.fieldRange
  b : T.B ∈ ι.fieldRange
  coords {N : ℕ} [NeZero N] (P : Col N) :
    T.x (EC.Grid.pair P) ∈ ι.fieldRange ∧ T.y (EC.Grid.pair P) ∈ ι.fieldRange

open PeriodPair

lemma fleet : ∃ ι T, Fleet ι T := by
  obtain ⟨ι,τ,a,h⟩ := weight_field
  have := tatePeriod_ne_zero
  let T : EC.Theta := ⟨τ,tatePeriod*a,mul_ne_zero this h.ne,default⟩
  have eqτ : T.tau = τ := rfl
  have eqs : T.s = tatePeriod*a := rfl
  refine ⟨ι,T,?_,?_,?_,?_⟩
  · rw [T.scale.pairJ_eq,eqτ,← j_pairJ]
    exact h.transcendental
  · rw [EC.Theta.A,T.scale.g₂,std_g₂,eqτ,eqs,
      show -(_ / (tatePeriod*a)^4) / 4 = -(E₄ τ / a^4) / 48 by field_simp; ring]
    exact div_mem (neg_mem (h.sweep 4 (wired_E4 _))) (ofNat_mem _ _)
  · rw [EC.Theta.B,T.scale.g₃,std_g₃,eqτ,eqs,
      show -(_ / (tatePeriod*a)^6) / 4 = (E₆ τ / a^6) / 864 by field_simp; ring]
    exact div_mem (h.sweep 6 (wired_E6 _)) (ofNat_mem _ _)
  · intro N _ P
    by_cases hP : P = 0
    · simp [hP]
    let v : Row N := ![P.2,P.1]
    have hv : v ≠ 0 := fun e => hP (Prod.ext (congrFun e 1) (congrFun e 0))
    let z := EC.Z.mk ((P.1.val:ℝ)/N) ((P.2.val:ℝ)/N)
    have hp : (EC.Grid.pair P : EC.Pt) = EC.pr z := by
      simpa [z] using EC.Grid.pair_intCast (n := N) P.1.val P.2.val
    have hc : T.coord z = arg v τ := by
      rw [EC.Theta.coord_def,eqτ,arg]
      simp only [z,EC.Z.u_mk,EC.Z.v_mk,Complex.ofReal_div,Complex.ofReal_natCast]
      change _ = ((P.2.val:ℂ)*τ + (P.1.val:ℂ))/N
      ring
    rw [hp,T.x_coord,T.y_coord,hc,eqτ,eqs]
    constructor
    · have h2 := h.sweep 2 (wired_torsion (roots_cyc N) (Or.inl rfl) hv)
      rw [mul_pow,div_mul_eq_div_div]
      exact h2
    · have h3 := h.sweep 3 (wired_torsion (roots_cyc N) (Or.inr rfl) hv)
      rw [mul_pow,mul_comm 2,div_mul_eq_div_div,div_mul_eq_div_div]
      exact div_mem h3 (ofNat_mem _ _)

open Reef WeierstrassCurve

omit [Weighted] in
lemma Fleet.inject {ι T} (h : Fleet ι T) (E : WeierstrassCurve Xcyc) [E.IsElliptic]
    (b : Berth T (E.map ι)) (n : ℕ) [NeZero n] :
    ∃ P : Col n →+ Pt E, Function.Injective P := by
  have he : E.map ι = E.map ι := rfl
  let f := Pt.map ι he
  let g : Col n →+ Pt (E.map ι) := b.equiv.toAddMonoidHom.comp
    ((EC.grid n).subtype.comp EC.Grid.pair)
  have lift (p : Col n) : ∃ q, f q = g p :=
    Pt.exists_map ι he ((b.x_equiv _).symm ▸ (h.coords p).1)
      ((b.y_equiv _).symm ▸ (h.coords p).2)
  choose P hp using lift
  have inj : Function.Injective f := Pt.map_injective ..
  let Q : Col n →+ Pt E :=
    { toFun := P
      map_zero' := inj (by rw [hp,map_zero,map_zero])
      map_add' := fun a b => inj (by rw [map_add,hp,hp,hp,map_add]) }
  refine ⟨Q, fun x y e => ?_⟩
  have he' : g x = g y := (hp x).symm.trans ((congrArg f e).trans (hp y))
  exact EC.Grid.pair_bijective.1 (Subtype.ext (b.equiv.injective he'))

lemma generic_of_fleet : Generic where
  curve := by
    intro dec
    have e : dec = Classical.typeDecidableEq _ := Subsingleton.elim ..
    subst dec
    obtain ⟨ι,T,h⟩ := fleet
    obtain ⟨u,hu⟩ := h.a
    obtain ⟨v,hv⟩ := h.b
    let E : WeierstrassCurve Xcyc := ⟨0,0,0,u,v⟩
    have b : Berth T (E.map ι) := ⟨map_zero _,map_zero _,map_zero _,hu,hv⟩
    have hd : (E.map ι).Δ = disc T.pair.g₂ T.pair.g₃ := by
      simp only [Δ,b₂,b₄,b₆,b₈,b.a₁,b.a₂,b.a₃,b.a₄,b.a₆,EC.Theta.A,EC.Theta.B,disc]
      ring
    have : E.IsElliptic := by
      rw [isElliptic_iff,isUnit_iff_ne_zero,← map_ne_zero ι,← map_Δ,hd]
      exact disc_ne _
    refine ⟨E,this,⟨rfl,rfl,rfl⟩,?_,fun n hn => ?_⟩
    · -- As in OAI.NumberTheory.Transcendence.Modularity.EC.Short short_j.
      have hc : (E.map ι).c₄ = 12 * T.pair.g₂ := by
        rw [c₄,b₂,b₄,b.a₁,b.a₂,b.a₃,b.a₄,EC.Theta.A]; ring
      have he : ι E.j = pairJ T.pair := by
        rw [← map_j,WeierstrassCurve.j,hc,Units.val_inv_eq_inv_val,pairJ,invariant]
        change (E.map ι).Δ⁻¹ * _ = _
        rw [hd]; ring
      intro ha
      apply h.transcendental
      rw [← he]
      exact IsAlgebraic.algHom ι.toRatAlgHom ha
    · have : NeZero n := ⟨hn⟩
      exact h.inject E b n

end FieldChart

theorem generic [OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted] : Generic :=
  FieldChart.generic_of_fleet

end OAI.NumberTheory.RankCircuits.XL.Analytic
