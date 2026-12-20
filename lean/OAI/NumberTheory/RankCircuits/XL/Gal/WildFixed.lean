module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Still
public import OAI.NumberTheory.RankCircuits.XL.Gal.Winds

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North

namespace Still

open Resid Filter

variable {p q : Nat.Primes} {r : LRes p q} {d : GLoc q → Mat (ZMod p)}
variable (hd : r.Jet d)

/-- The affine action of a perturbation. -/
def act (g : GLoc q) (x : sl p) := hd.coc g + r.adj g x

lemma act_mul (g h : GLoc q) (x : sl p) :
    act hd (g*h) x = act hd g (act hd h x) := by
  simp only [act, hd.coc_mul, map_mul, Module.End.mul_apply, map_add, add_assoc]

lemma act_one (x : sl p) : act hd 1 x = x := by
  have : hd.coc 1 = 0 := Subtype.ext (by rw [Jet.coc_val, hd.one, zero_mul]; rfl)
  rw [act, this, zero_add, map_one]
  rfl

lemma act_continuous (x : sl p) : Continuous (fun g => act hd g x) :=
  hd.isCocycle.1.add (r.adj_continuous x)

def permutations : GLoc q →* Equiv.Perm (sl p) where
  toFun g :=
    { toFun := act hd g
      invFun := act hd g⁻¹
      left_inv x := by rw [← act_mul, inv_mul_cancel, act_one]
      right_inv x := by rw [← act_mul, mul_inv_cancel, act_one] }
  map_one' := Equiv.ext (act_one hd)
  map_mul' g h := Equiv.ext (act_mul hd g h)

lemma wild_p_group : IsPGroup (q : ℕ) ((wild q).map (permutations hd)) := by
  rintro ⟨_,g,hg,rfl⟩
  have : ∀ᶠ n : ℕ in atTop, ∀ x, act hd (g ^ (q : ℕ)^n) x = x :=
    eventually_all.mpr fun x =>
      (((act_continuous hd x).tendsto 1).comp (wild_tendsto hg))
        ((isOpen_discrete {x}).mem_nhds (act_one hd x))
  obtain ⟨n,hn⟩ := this.exists
  refine ⟨n, Subtype.ext ?_⟩
  change (permutations hd g) ^ (q : ℕ)^n = 1
  rw [← map_pow]
  exact Equiv.ext hn

lemma wild_card (hne : q ≠ p) :
    (Nat.card ((wild q).map (permutations hd)) : ZMod p) ≠ 0 := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (wild_p_group hd)
  rw [hn, Nat.cast_pow]
  exact pow_ne_zero _ fun h => hne (Subtype.ext
    ((Nat.prime_dvd_prime_iff_eq p.2 q.2).mp ((ZMod.natCast_eq_zero_iff ..).mp h)).symm)

lemma fix_average {ι : Type} [Fintype ι] (u : ι → sl p) (hc : (Fintype.card ι : ZMod p) ≠ 0)
    (g : GLoc q) (e : ι → ι) (he : Function.Injective e)
    (h : ∀ i, act hd g (u i) = u (e i)) :
    act hd g ((Fintype.card ι : ZMod p)⁻¹ • (∑ i, u i)) =
      (Fintype.card ι : ZMod p)⁻¹ • (∑ i, u i) := by
  have hs := Fintype.sum_bijective e (Finite.injective_iff_bijective.mp he) _ _ h
  simp only [act, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← map_sum] at hs
  apply smul_right_injective _ hc
  dsimp only
  rw [act, smul_add, ← map_smul, smul_inv_smul₀ hc, Nat.cast_smul_eq_nsmul]
  exact hs

lemma wild_fix (hne : q ≠ p) {g : GLoc q} {x} (hx : act hd g x = x) :
    ∃ y, act hd g y = y ∧ ∀ w ∈ wild q, act hd w y = y := by
  let π := permutations hd
  let H := (wild q).map π
  cases nonempty_fintype H
  let u (a : H) := a.val x
  have hc : (Fintype.card H : ZMod p) ≠ 0 := by
    rw [← Nat.card_eq_fintype_card]
    exact wild_card hd hne
  refine ⟨(Fintype.card H : ZMod p)⁻¹ • (∑ a, u a), ?_, fun w hw => ?_⟩
  · have conj (a) (ha : a ∈ H) : π g * a * (π g)⁻¹ ∈ H := by
      obtain ⟨v,hv,rfl⟩ := ha
      exact ⟨_, Subgroup.Normal.conj_mem inferInstance v hv g, by rw [map_mul, map_mul, map_inv]⟩
    let e (a : H) : H := ⟨_, conj _ a.property⟩
    apply fix_average hd u hc g e
      (fun _ _ h => Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val h))))
    intro a
    change π g (a.val x) = (π g * a.val * (π g)⁻¹) x
    have ex : (π g)⁻¹ x = x := by
      apply (π g).injective
      exact ((π g).apply_symm_apply x).trans hx.symm
    rw [Equiv.Perm.mul_apply, ex]; rfl
  · let v : H := ⟨π w, w, hw, rfl⟩
    exact fix_average hd u hc w (v * ·) (fun _ _ => mul_left_cancel) (fun _ => rfl)

lemma fix_iff (g : GLoc q) (x : sl p) :
    act hd g x = x ↔ d g = r.swing x g := by
  rw [act, ← eq_sub_iff_add_eq, ← r.swing_coc]
  constructor
  · intro h
    rw [← hd.coc_mul_rho, h, Jet.coc_mul_rho]
  · intro h
    apply Subtype.ext
    rw [Jet.coc_val, Jet.coc_val, h]

lemma regular_tau (h : ¬r.ScalarI) :
    ∃ w ∈ wild q, ¬Scalar (r.rho (tau q * w)) := by
  by_contra! hall
  let P g := Scalar (r.rho g)
  have closed : IsClosed {g | P g} := (isClosed_discrete {A | Scalar A}).preimage r.continuous
  have mul g k (hg : Scalar (r.rho g)) (hk : Scalar (r.rho k)) :
      Scalar (r.rho (g*k)) := by rw [map_mul]; exact hg.mul hk
  have ht : P (tau q) := by simpa using hall 1 (one_mem _)
  have h1 : Scalar (r.rho 1) := (map_one r.rho).symm ▸ scalar_one
  have hinv := inv closed h1 mul ht
  refine h (inertia_ind P (fun w hw => ?_) ht closed mul)
  simpa using mul _ _ hinv (hall w hw)

include hd in
lemma fixed_profile (hne : q ≠ p) (hp : (2 : ZMod p) ≠ 0)
    (h : ¬r.ScalarI) (ht : ∀ g ∈ inertia q, (d g).trace = 0) :
    Fixed r d := by
  obtain ⟨w,hw,hn⟩ := regular_tau h
  have hi := (inertia q).mul_mem (tau_mem q) (wild_le_inertia q hw)
  obtain ⟨x,hx⟩ := regular hp hd hn (ht _ hi)
  obtain ⟨y,hy,hwy⟩ := wild_fix hd hne ((fix_iff hd _ _).mpr hx.symm)
  rw [act_mul, hwy w hw] at hy
  exact ⟨y, fun g hg => (fix_iff hd _ _).mp
    (inertia_ind _ hwy hy (isClosed_eq (act_continuous hd y) continuous_const)
      (fun _ _ a b => by rw [act_mul, b, a]) g hg)⟩

theorem profile_chart (hne : q ≠ p) (hp : (2 : ZMod p) ≠ 0)
    {b : Gauge r} (hb : b.Sharp) (h : ¬r.ScalarI)
    {V : Lifting r} (hv : V.Solid) :
    Nonempty (Chart b {W | W.profile = V.profile}) := by
  apply chart hne hb
  intro e he
  obtain ⟨_,_,z,hz,T,rfl⟩ := b.mem_spray.mp he
  apply fixed_profile T.isJet hne hp h
  intro g hg
  obtain ⟨a,ha⟩ := hv.tr g
  apply (T.jet_trace g).match_d (T.ink_tick a)
  intro i
  rw [Function.comp_apply, b.slice_tr, ha]
  exact congrFun (hz i) ⟨g,hg⟩

end Still

end OAI.NumberTheory.RankCircuits.XL.Gal
