module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Rod

/-!
# The Hauptmodul and its edges

Read a finite cusp-tip as the constant coefficient after turning.
Subtracting the tip from h gives a bar. Thus edges are coordinates.

For coupled Gauss at all primes away from this level,
each edge remains a unit and nonconstant in reduction. Distinct
tips stay separate.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

variable {x : X} {w : AbsoluteValue X ℝ} {c d : ℂ}

lemma res_unique (hw : XPlace w) (hc : w (x-constX c) < 1) (hd : w (x-constX d) < 1) :
    c = d := by
  by_contra e
  apply (hw.trivial _ (sub_ne_zero.mpr e)).not_lt
  rw [map_sub, show constX c - constX d = (x-constX d) - (x-constX c) by abel,
    sub_eq_add_neg (x - _)]
  exact (hw.nonarch ..).trans_lt (max_lt hd (by rw [w.map_neg]; exact hc))

lemma res_le (hw : XPlace w) (hc : w (x-constX c) < 1) : w x ≤ 1 := by
  rw [← sub_add_cancel x (constX c)]
  exact (hw.nonarch ..).trans (max_le hc.le (hw.trivial_le c))

lemma res_at_far (hc : far (x-constX c) < 1) :
    (qxp x).coeff 0 = c :=
  res_unique far_place (far_sub_coeff (res_le far_place hc)) hc

lemma far_lead_eq (hc : far (x-constX c) < 1) (hn : c ≠ 0) :
    wickLead x = c := by
  have e : far x = 1 := by
    refine (res_le far_place hc).eq_or_lt.resolve_right (fun h => ?_)
    exact hn (res_unique far_place hc (by simpa))
  exact res_unique far_place (wickLead_res e) hc

lemma far_turn_cusp (γ) : Cusp (turn far γ) :=
  (cusp_turn ..).mpr (show 1 < far jX by rw [far_jX]; exact notch_gt _)

variable [Weighted] {b : ℕ}

open ModularGroup

lemma far_haupt (hb : Pedestal b) : far (haupt b) = notch b := by
  simpa only [sgAct_one] using (bar_haupt hb).pole

lemma tip_zero (hb : Pedestal b) : 0 ∈ tips b := by
  have : NeZero b := ⟨by have := hb.large; omega⟩
  refine mem_tips.mpr ⟨_, turn_place far_place S, far_turn_cusp _, ?_⟩
  rw [map_zero,sub_zero]
  exact (bar_haupt hb).zero_lt

lemma tip_bar (hb : Pedestal b) (hc : c ∈ tips b) :
    ∃ γ, Bar b 1 γ (haupt b - constX c) := by
  have : NeZero b := ⟨by have := hb.large; omega⟩
  obtain ⟨w,hw,hc,l⟩ := mem_tips.mp hc
  have h := bar_haupt hb
  obtain ⟨γ,e⟩ := agree_cusp b hw hc
  have n : ¬ Still b γ := by
    have le := (e h.full).mp (res_le hw l)
    intro s
    rw [turn_apply,s.preserves hb h.full,far_haupt hb] at le
    exact (notch_gt b).not_ge le
  have nk : ¬ Still b (1*γ⁻¹) := by rwa [one_mul, Still.inv_iff]
  obtain ⟨d,hd⟩ := h.shift hb nk
  have eq : c = d := res_unique hw l ((e.lt hd.full).mpr hd.zero_lt)
  exact ⟨γ,eq.symm ▸ hd⟩

lemma edge_bar (hb : Pedestal b) (h : Edge b x) :
    ∃ γ δ, Bar b γ δ x := by
  rcases h with rfl | ⟨c,hc,rfl⟩
  · exact ⟨_,_,(bar_haupt hb).inv⟩
  exact ⟨_,tip_bar hb hc⟩

lemma tip_mem (hb : Pedestal b) {K} (hK : HasRoots K b) (hc : c ∈ tips b) :
    c ∈ K := by
  obtain ⟨γ,h⟩ := tip_bar hb hc
  have m := sub_mem ((bar_haupt hb).mem hK) (h.mem hK)
  rwa [sub_sub_cancel,constX_mem_fiber] at m

lemma cusp_iff (hb : Pedestal b) (hw : XPlace w) :
    Cusp w ↔ ∃ t, Edge b t ∧ w t < 1 := by
  constructor
  · intro hc
    rcases le_or_gt (w (haupt b)) 1 with le|gt
    · obtain ⟨c,h⟩ := residue hw le
      exact ⟨_, .tip (mem_tips.mpr ⟨_,hw,hc,h⟩),h⟩
    · exact ⟨_, .inv_haupt, by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ gt⟩
  · rintro ⟨t,ht,l⟩
    obtain ⟨_,_,h⟩ := edge_bar hb ht
    exact of_not_not fun hc => l.ne (h.inside hw hc)

lemma tip_finite (hb : Pedestal b) : (tips b).Finite := by
  have : NeZero b := ⟨by have := hb.large; omega⟩
  apply ((finite_sg_orbit (haupt b)).image (fun x => (qxp x).coeff 0)).subset
  intro c hc
  obtain ⟨γ,h⟩ := tip_bar hb hc
  have l := h.zero_lt
  rw [map_sub,sg_const] at l
  exact ⟨_,⟨γ,rfl⟩,res_at_far l⟩

lemma edge_coord (hb : Pedestal b) (h : Edge b x) : Coordinate b x := by
  obtain ⟨_,_,r⟩ := edge_bar hb h
  exact r.coordinate hb

lemma edge_mem (hb : Pedestal b) (h : Edge b x) {K} (hK : HasRoots K b) :
    x ∈ fiber b K := by
  obtain ⟨_,_,r⟩ := edge_bar hb h
  exact r.mem hK

variable {v : AbsoluteValue ℂ ℝ} {q : Primes}

lemma tip_diff (hb : Pedestal b) (hv : Reduces v q) (hq : ¬ q.val ∣ b)
    (hc : c ∈ tips b) (hd : d ∈ tips b) (hne : c ≠ d) : v (c-d) = 1 := by
  have : NeZero b := ⟨by have := hb.large; omega⟩
  obtain ⟨γ,h⟩ := tip_bar hb hc
  obtain ⟨_,r⟩ := tip_bar hb hd
  have l : far (sgAct γ (haupt b - constX d) - constX (c-d)) < 1 := by
    rw [← sg_const γ (c-d),← map_sub,map_sub constX]
    convert h.zero_lt using 3
    abel
  rw [← far_lead_eq l (sub_ne_zero.mpr hne)]
  exact (r.rotate γ).lead_unit hv hq

namespace Bar

open HahnSeries

variable {γ δ : SG}

private lemma safe_aux (h : Bar b γ δ x) (hv : Reduces v q) (hq : ¬ q.val ∣ b)
    (hf : far x ≠ 1) (c : ℂ) :
    1 ≤ gaussV v (x - constX c) := by
  have n : (qxp x).order ≠ 0 := fun e => hf (by
    rw [far_def, ← order_eq_orderTop_of_ne_zero ((map_ne_zero _).mpr h.ne), e]
    exact mag_zero)
  have l := ((h.light.sub (.const c)).peak hv.nonarch).upper (qxp x).order
  rwa [map_sub,coeff_sub,qxp_constX,C_apply,coeff_single,ite_eq_right n,sub_zero,
    ← wickLead_eq,h.lead_unit hv hq] at l

lemma safe (h : Bar b γ δ x) (hb : Pedestal b)
    (hv : Reduces v q) (hq : ¬ q.val ∣ b) (c : ℂ) :
    1 ≤ gaussV v (x - constX c) := by
  have : NeZero b := ⟨by have := hb.large; omega⟩
  by_cases s : Still b γ
  · apply h.safe_aux hv hq _ c
    rw [← s.preserves hb h.full,h.pole]
    exact (notch_gt b).ne'
  obtain ⟨d,r⟩ := h.shift hb (η := 1) (by rwa [inv_one,mul_one])
  have l := r.zero_lt
  rw [sgAct_one] at l
  have step := r.safe_aux hv hq l.ne (c-d)
  rwa [map_sub constX, sub_sub, add_comm, sub_add_cancel] at step

end Bar

lemma gauss_circuit (N : ℕ) [NeZero N] (hv : Reduces v q) (a : CX) :
    ∃ u γ, Reduces u q ∧
      ∀ x ∈ full N, gaussV v (a • x) = gaussV u (sgAct γ x) := by
  obtain ⟨d,⟨k,hk⟩,_,e⟩ := gauss_ride_integral hv.nonarch a
  obtain ⟨γ,_,f⟩ := opposite_model N hk.symm
  let u := v.comp d.base.toRingEquiv.toRingHom.injective
  have hu : Reduces u q := by
    exact ⟨fun x y => by change v (d.base _) ≤ _; rw [map_add]; exact hv.nonarch ..,
      by change v (d.base _) < _; rw [map_natCast]; exact hv.small⟩
  refine ⟨u,γ,hu, fun x hx => ?_⟩
  rw [e,f x hx]
  exact gauss_diag hv.nonarch hu.nonarch _ (fun _ => rfl) _

lemma edge_safe (hb : Pedestal b) (hv : Reduces v q) (hq : ¬ q.val ∣ b)
    (hx : Edge b x) (a : CX) :
    gaussV v (a • x) = 1 ∧ ∀ c, 1 ≤ gaussV v (a • x - constX c) := by
  have : NeZero b := ⟨by have := hb.large; omega⟩
  obtain ⟨_,_,h⟩ := edge_bar hb hx
  obtain ⟨u,γ,hu,e⟩ := gauss_circuit b hv a
  refine ⟨(e x h.full).trans (h.gauss_turn hu hq _), fun c => ?_⟩
  obtain ⟨c,rfl⟩ := a.base.surjective c
  rw [← smul_constX,← smul_sub,e _ (sub_mem h.full (constX_mem_full ..)),
    map_sub (sgAct γ),sg_const]
  exact (h.rotate γ).safe hb hu hq c

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
