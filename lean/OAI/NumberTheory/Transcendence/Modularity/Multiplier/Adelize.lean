module

public import OAI.NumberTheory.Transcendence.Modularity.Multiplier.Spec
public import OAI.NumberTheory.Transcendence.Modularity.Multiplier.Interpolation
public import OAI.NumberTheory.Transcendence.Modularity.Aut.GReduction

/-!
# Passing the interpolation multipliers to the adeles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Multiplier

open Nat (Primes)
open UpperHalfPlane
open scoped MatrixGroups
open MixedTate.Elliptic MixedTate.Elliptic.MCurve
open ModularForm
open scoped Matrix Manifold

variable {p : Primes} {N : ℕ} [NeZero N]

/-! ## Matching q-expansions -/

open LaurentSeries


theorem ExpInt.over {f : ℍ → ℂ} (hf : ExpInt p f) {s : ℂ⸨X⸩} (h : HasExpansion N f s) :
    Over (O p) s := by
  obtain ⟨m,t,ht,ot⟩ := hf
  have e := ht.expand ⟨N,NeZero.pos N⟩
  rw [mul_comm] at e
  intro i
  rw [← coeff_expand_mul m, (h.expand m).unique e]
  exact ot.expand ..

def OnQ (p : Primes) (f : ℍ → ℂ) : Prop :=
  Regular f ∧ ∀ r, Integral p (Q r f)

theorem Clean.onQ {f : ℍ → ℂ} (hf : Clean p 0 f) (hp : Period N f) (hd : MDiff f) :
    OnQ p f := by
  have h : MixedTate.Modular.HasQ N f (fun n => (qExpansion N f).coeff n) :=
    hasSum_qExpansion (level_pos N) hp hd hf.bounded
  have w : Width N f := ⟨NeZero.pos N,_,h⟩
  refine ⟨w.regular, fun r => ?_⟩
  by_cases hr : Q r f = 0
  · exact hr ▸ .zero _
  obtain ⟨n,rfl⟩ := w.support hr
  rw [Q_eq_of_hasQ h w.pos,← coeff_coe_powerSeries]
  exact hf.integral.over (hasExpansion_qExpansion hp hd hf.bounded) _

theorem OnQ.zero : OnQ p 0 :=
  ⟨.zero, fun r => by rw [map_zero]; exact .zero _⟩


variable {k : ℕ} {H : ℍ → ℂ}

theorem Family.onQ {f : Rows N → ℍ → ℂ} (hf : Family p k H f) (v) :
    OnQ p (f v) := by
  refine (hf.clean v).onQ (period_of_gamma (N:=N) (k:=k) ?_) (hf.holo v)
  intro γ hγ
  rw [hf.slash]
  have : turn γ v = v := by
    change act (MixedTate.Modular.red N γ).toGL v = v
    rw [show MixedTate.Modular.red N γ = 1 from hγ,map_one,act_one]
  rw [this]

/-! ## Covariant families on GL modulo q -/

variable {q : Primes}

abbrev G (q : Primes) := GL (Fin 2) (ZMod q)

abbrev sl (q : Primes) (γ : SL(2, ℤ)) : G q := (MixedTate.Modular.red q γ).toGL

/-- A multiplier on K, factored through reduction. -/
structure Cov (k : ℕ) (F : G q → ℍ → ℂ) : Prop where
  regular (a) : Regular (F a)
  slash (a) (γ : SL(2, ℤ)) : F (sl q γ * a) ∣[(k:ℤ)] γ = F a

namespace Cov

variable {F Y : G q → ℍ → ℂ}

theorem lift [Extension] (h : Cov k F) :
    ∃ f, Multiplier k f ∧ ∀ x : GLAd.K, f x.val = F (GLAd.red q x) := by
  apply Extension.extend k (F ∘ GLAd.red q)
  · exact fun s => (isOpen_discrete (F ⁻¹' s)).preimage (GLAd.continuous_red q)
  · exact fun x => h.regular _
  intro γ x y e z
  have hy : y = GLQr.adSl γ * x := Subtype.ext (by rw [e,Subgroup.coe_mul,GLQr.val_adSl])
  simp only [hy, Function.comp_apply,map_mul]
  rw [show GLAd.red q (GLQr.adSl γ) = sl q γ from GLQr.red_adSl ..,
    ← h.slash (GLAd.red q x) γ, SL_slash_apply, zpow_neg, zpow_natCast,
    mul_comm _ (_ * _), mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (denom_ne_zero _ _)), mul_one]

theorem translate (h : Cov k F) (b : G q) : Cov k (fun a => F (a*b)) where
  regular a := h.regular _
  slash a γ := by rw [mul_assoc,h.slash]

theorem smul (h : Cov k F) (c : ℂ) : Cov k (fun a => c • F a) where
  regular a := (h.regular _).smul _
  slash a γ := by rw [SL_smul_slash,h.slash]

theorem sum {ι : Type*} [Fintype ι] {f : ι → G q → ℍ → ℂ}
    (h : ∀ i, Cov k (f i)) : Cov k (fun a => ∑ i, f i a) where
  regular a := regularAlgebra.sum_mem (fun i _ => (h i).regular a)
  slash a γ := by rw [SlashAction.sum_slash]; exact Finset.sum_congr rfl fun i _ => (h i).slash ..

end Cov

/-- Last-row marking. -/
def bot (q : Primes) : Rows q :=
  ⟨Pi.single 1 1, fun h => by simpa using congrFun h 1⟩

def bottom (a : G q) := act a (bot q)

theorem bottom_val (a : G q) (j) : (bottom a).val j = a 1 j := by
  change (Pi.single 1 1 ᵥ* a.val) _ = _
  rw [Matrix.single_vecMul,one_smul]; rfl

open Matrix.SpecialLinearGroup

theorem ex_bottom (v : Rows q) : ∃ a : G q, a.det = 1 ∧ bottom a = v := by
  have h : IsCoprime (v.val 0) (v.val 1) := by
    rw [Semifield.isCoprime_iff]
    by_contra! hh
    exact v.property (row_ext hh.1 hh.2)
  obtain ⟨a,h0,h1⟩ := h.exists_SL2_row 1
  refine ⟨a.toGL, ?_, Subtype.ext (row_ext (by rw [bottom_val]; exact h0)
    (by rw [bottom_val]; exact h1))⟩
  simp

theorem bottom_mul (a b : G q) : bottom (a*b) = act b (bottom a) := act_mul ..

theorem bottom_n (u : ZMod q) : bottom (G2.n _ u) = bot q :=
  Subtype.ext (row_ext (by rw [bottom_val,G2.val_n]; rfl)
    (by rw [bottom_val,G2.val_n]; rfl))

theorem eq_n {a : G q} (ha : a.det = 1) (e : bottom a = bot q) :
    G2.n _ (a 0 1) = a := by
  have e0 : a 1 0 = 0 := by rw [← bottom_val,e]; rfl
  have e1 : a 1 1 = 1 := by rw [← bottom_val,e]; rfl
  have h := congrArg Units.val ha
  rw [Matrix.GeneralLinearGroup.val_det_apply,Matrix.det_fin_two,e0,e1,mul_one,mul_zero,
    sub_zero,Units.val_one] at h
  ext i j
  rw [G2.val_n]
  fin_cases i <;> fin_cases j <;> simp [h,e0,e1]


def detOne (q : Primes) := Finset.univ.filter (fun a : G q => a.det = 1)

theorem bottom_card (v : Rows q) :
    ((detOne q).filter (fun a => bottom a = v)).card = q.val := by
  obtain ⟨a,ha,rfl⟩ := ex_bottom v
  refine Eq.trans ?_ (Finset.card_univ.trans (ZMod.card q.val))
  refine Finset.card_bij' (fun b _ => (b*a⁻¹) 0 1) (fun u _ => G2.n _ u * a)
    (fun _ _ => Finset.mem_univ _) (fun u _ => ?_) (fun b hb => ?_) (fun u _ => ?_)
  · simp [detOne,ha,bottom_mul,bottom_n]
    rfl
  · simp only [detOne,Finset.mem_filter] at hb
    rw [eq_n,inv_mul_cancel_right]
    · rw [map_mul,map_inv,hb.1.2,ha,inv_one,one_mul]
    · rw [bottom_mul,hb.2,← bottom_mul,mul_inv_cancel]
      exact act_one _
  · rw [mul_inv_cancel_right,G2.val_n]; rfl

variable {f : Rows q → ℍ → ℂ}

def basisFun (f : Rows q → ℍ → ℂ) (a : G q) :=
  if a⁻¹.det = 1 then f (bottom a⁻¹) else 0

theorem Family.int_basis (h : Family p k H f) (a) : OnQ p (basisFun f a) := by
  unfold basisFun
  split
  exacts [h.onQ _,.zero]


theorem Family.cov (h : Family p k H f) : Cov k (basisFun f) where
  regular a := (h.int_basis a).1
  slash a γ := by
    have hd : (sl q γ)⁻¹.det = 1 := by simp [sl]
    rw [basisFun,basisFun,mul_inv_rev,map_mul,hd,mul_one]
    split
    · rw [h.slash]
      change f (act (sl q γ) _) = _
      rw [← bottom_mul,inv_mul_cancel_right]
    · rw [SlashAction.zero_slash]

def factor (q : Primes) : ℂ := 2*q.val

theorem Family.total (h : Family p k H f) :
    ∑ a, basisFun f a = factor q • H := by
  calc
    _ = ∑ a : G q, if a.det = 1 then f (bottom a) else 0 :=
      Fintype.sum_equiv (Equiv.inv _) _ _ (fun _ => rfl)
    _ = ∑ a ∈ detOne q, f (bottom a) := (Finset.sum_filter ..).symm
    _ = _ := by
      rw [← Finset.sum_fiberwise_of_maps_to' (t:=Finset.univ) (fun _ _ => Finset.mem_univ _)]
      simp only [Finset.sum_const,bottom_card,← Finset.smul_sum,h.sum]
      ext z
      simp [factor]
      ring

/-! ## Matching reduction at q -/

open GLAd

def enter (q : Primes) : GLq.K q →* K :=
  ((single q).comp (GLq.K q).subtype).codRestrict _ fun x =>
    (single_mem_K q x.val).mpr x.property

theorem enter_same (x : GLq.K q) : (enter q x).val q = x.val :=
  R.single_same _ _ _

theorem red_ker (q : Primes) (x : K) :
    red q x = 1 ↔ x.val q ∈ GLq.Kp q 1 := by
  rw [← mem_Kp_red,mem_Kp,q.property.factorization]
  constructor
  · intro h
    simpa using h q
  · intro h r
    by_cases e : q = r
    · subst r
      simpa
    · rw [Finsupp.single_eq_of_ne (by exact fun h => e (Subtype.ext h.symm)),GLq.Kp_zero]
      exact (mem_K _).mp x.property r

theorem red_same (q : Primes) {x y : K} (e : x.val q = y.val q) : red q x = red q y := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul,red_ker,Subgroup.coe_mul,Subgroup.coe_inv,
    RestrictedProduct.mul_apply,RestrictedProduct.inv_apply,e,inv_mul_cancel]
  exact one_mem _

theorem surj_enter (q : Primes) : Function.Surjective (fun x => red q (enter q x)) := by
  intro a
  obtain ⟨x,rfl⟩ := surjective_red q a
  exact ⟨comp q x, red_same q ((enter_same _).trans (val_comp q x))⟩


theorem quotient_iff (x y : GLq.K q) :
    (x : TraceIndex q) = y ↔ red q (enter q x) = red q (enter q y) := by
  rw [QuotientGroup.eq]
  conv_rhs =>
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul, ← map_inv, ← map_mul, red_ker, enter_same]
  rfl

def traceEquiv (q : Primes) : TraceIndex q ≃ G q :=
  Equiv.ofBijective (fun a => red q (enter q a.out)) ⟨by
    intro x y h
    exact x.out_eq.symm.trans (((quotient_iff ..).mpr h).trans y.out_eq), by
    intro a
    obtain ⟨x,rfl⟩ := surj_enter q a
    exact ⟨x,(quotient_iff ..).mp (Quotient.out_eq _)⟩⟩

theorem Family.trace [Extension] (h : Family p k H f) :
    ∃ g, TraceTo p q k (factor q • H) g := by
  obtain ⟨g,hg,e⟩ := h.cov.lift
  refine ⟨g,⟨hg,?_,?_,?_⟩⟩
  · intro b a ha hq
    let y : K := ⟨a,ha⟩
    rw [← one_smul ℂ (g b)]
    refine hg.right a 1 (fun x hx => ?_) b
    change g ((⟨x,hx⟩ : K)*y).val = 1 • g (⟨x,hx⟩ : K).val
    rw [e,e,map_mul,(red_ker q y).mpr hq,mul_one,one_smul]
  · intro x hx r
    change Integral _ (Q r (g (⟨x,hx⟩ : K).val))
    rw [e]
    exact (h.int_basis _).2 r
  · intro _
    rw [← h.total]
    exact Fintype.sum_equiv (traceEquiv q) _ _ fun a => e (enter q _)

theorem coprime (hne : q ≠ p) : p.val.Coprime q.val :=
  (Nat.coprime_primes p.property q.property).mpr (fun h => hne (Subtype.ext h.symm))

theorem odd (hq : 2 < q.val) : Odd q.val :=
  Nat.odd_iff.mpr (q.property.eq_two_or_odd.resolve_left hq.ne')

theorem TraceTheorem.assemblyStep [Weighted] [Extension] : TraceTheorem where
  exists_trace p := by
    refine ⟨12 ^ C p,D p,by positivity,by unfold D; omega,fun q hq hne => ?_⟩
    obtain ⟨f,h⟩ := discr_family (coprime hne) (odd hq) hq
    have eq : factor q • (12 ^ C p * discriminant ^ D p) =
        (((12 ^ C p : ℕ) : ℂ) * (2 * q.val)) • (discriminant ^ D p) := by
      ext z; simp [factor]; ring
    rw [← eq]
    exact h.trace
/-! ## Character-weighted averaging -/

private theorem extendWeight {A B : Type*} [Group A] [Group B] (i : A →* B)
    (χ : A →* ℂ) (hχ : ∀ a, χ a ^ p.val = 1) (htriv : ∀ a, i a = 1 → χ a = 1) :
    ∃ w : B → ℂ, (∀ b, w b ^ p.val = 1) ∧ ∀ b a, w (b * i a) = w b * χ a := by
  let s (b : B) := (b : B ⧸ i.range).out
  have h (b : B) : ∃ a, i a = (s b)⁻¹ * b :=
    QuotientGroup.eq.mp (Quotient.out_eq (b : B ⧸ i.range))
  choose t ht using h
  refine ⟨fun b => χ (t b), fun b => hχ _, fun b a => ?_⟩
  have e : s b = s (b * i a) := by
    unfold s; rw [QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact ⟨a,rfl⟩)]
  rw [← map_mul]
  have u : i (t b * a) = i (t (b * i a)) := by rw [map_mul,ht,ht,e,mul_assoc]
  have r := htriv ((t b * a)⁻¹ * t (b * i a)) (by rw [map_mul,map_inv,u,inv_mul_cancel])
  rw [← mul_one (χ (t b * a)), ← r, ← map_mul,mul_inv_cancel_left]


variable {χ : GLq.I q →* ℂ} {w : G q → ℂ} {F : G q → ℍ → ℂ}

def WEq (χ : GLq.I q →* ℂ) (w : G q → ℂ) : Prop :=
  ∀ (y : K) (hy : y.val q ∈ GLq.I q) (b : G q), w (b * red q y) = w b * χ ⟨_,hy⟩

theorem weight (hχ : ∀ a, χ a ^ p.val = 1)
    (htriv : ∀ a : GLq.I q, a.val ∈ GLq.Kp q 1 → χ a = 1) :
    ∃ w, (∀ b, w b ^ p.val = 1) ∧ WEq χ w := by
  let i : GLq.I q →* G q :=
    ((red q).comp (enter q)).comp (Subgroup.inclusion (GLq.K0_le q 1))
  have hi (a : GLq.I q) (ha : i a = 1) : χ a = 1 := by
    have h := (red_ker q (enter q (Subgroup.inclusion (GLq.K0_le q 1) a))).mp ha
    rw [enter_same] at h
    exact htriv a h
  obtain ⟨w,hw,e⟩ := extendWeight i χ hχ hi
  refine ⟨w,hw,fun y hy b => ?_⟩
  rw [← e]
  have : i ⟨_,hy⟩ = red q y := red_same q (enter_same _)
  rw [this]

def average (w : G q → ℂ) (F : G q → ℍ → ℂ) (a : G q) :=
  (factor q)⁻¹ • ∑ b, w b • F (a * b⁻¹)

theorem Cov.average (h : Cov k F) (w) : Cov k (average w F) :=
  (Cov.sum (fun b => (h.translate b⁻¹).smul (w b))).smul _

theorem avg_eq (hw : WEq χ w) (F : G q → ℍ → ℂ) (a : G q) (y : K)
    (hy : y.val q ∈ GLq.I q) :
    average w F (a * red q y) = χ ⟨_,hy⟩ • average w F a := by
  rw [average,average,smul_comm (χ _), Finset.smul_sum (r:=χ _)]
  refine congrArg _ (Fintype.sum_equiv (Equiv.mulRight (red q y)) _ _ ?_).symm
  intro b
  rw [Equiv.coe_mulRight, hw y hy, mul_inv_rev, mul_assoc, mul_inv_cancel_left,
    smul_smul,mul_comm]

theorem factor_ne (q : Primes) : factor q ≠ 0 := by
  exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr q.property.ne_zero)

theorem Family.avg_one (h : Family p k H f) (a : G q) :
    average (fun _ => 1) (basisFun f) a = H := by
  simp only [average,one_smul]
  rw [show (∑ b, basisFun f (a * b⁻¹)) = ∑ b, basisFun f b from
      Equiv.sum_comp ((Equiv.inv _).trans (Equiv.mulLeft a)) _,
    h.total,inv_smul_smul₀ (factor_ne q)]

/-! ## Congruence -/

def Near (p : Primes) (ζ x y : ℂ) := pnorm p (x - y) ≤ pnorm p (ζ-1)

variable {ζ : ℂ}

namespace Near

variable {x y z : ℂ}

theorem refl (x : ℂ) : Near p ζ x x := by simp [Near]

theorem trans (h : Near p ζ x y) (g : Near p ζ y z) : Near p ζ x z := by
  rw [Near, ← sub_add_sub_cancel x y z]
  exact (pnorm_na p ..).trans (max_le h g)

theorem mul_right (h : Near p ζ x y) (hz : Integral p z) : Near p ζ (x*z) (y*z) := by
  rw [Near, ← sub_mul, map_mul]
  exact (mul_le_of_le_one_right ((pnorm p).nonneg _) hz).trans h

theorem mul_left (h : Near p ζ x y) (hz : Integral p z) : Near p ζ (z*x) (z*y) := by
  rw [mul_comm z,mul_comm z]
  exact h.mul_right hz

theorem sum {ι : Type*} (s : Finset ι) {x y : ι → ℂ} (h : ∀ i, Near p ζ (x i) (y i)) :
    Near p ζ (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  rw [Near, ← Finset.sum_sub_distrib]
  apply Finset.sum_induction _ (fun a => pnorm p a ≤ pnorm p (ζ-1))
  · exact fun _ _ h g => (pnorm_na p ..).trans (max_le h g)
  · rw [map_zero]; exact (pnorm p).nonneg _
  · exact fun i _ => h i

theorem root (hζ : IsPrimitiveRoot ζ p.val) (hx : x^p.val = 1) : Near p ζ x 1 := by
  obtain ⟨i,_,rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
  rw [Near, ← geom_sum_mul, map_mul]
  refine mul_le_of_le_one_left ((pnorm p).nonneg _) (Integral.sum ?_)
  have hz : Integral p ζ := (pnorm_root p p.property.ne_zero hζ.pow_eq_one).le
  exact fun i _ => hz.pow i

theorem prime (hζ : IsPrimitiveRoot ζ p.val) : pnorm p (p.val:ℂ) ≤ pnorm p (ζ-1) := by
  have h := sum (Finset.range p.val) (x:=fun i => ζ^i) (y:=fun _ => 1)
    (fun i => root hζ (by rw [pow_right_comm,hζ.pow_eq_one,one_pow]))
  rwa [Near,geom_sum_eq (hζ.ne_one p.property.one_lt),hζ.pow_eq_one,sub_self,zero_div,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,zero_sub,AbsoluteValue.map_neg] at h

end Near


theorem Family.near (h : Family p k H f) (hζ : IsPrimitiveRoot ζ p.val)
    (hw : ∀ b, w b ^ p.val = 1) (hu : pnorm p (factor q) = 1) (a : G q) (r : ℚ) :
    Near p ζ (Q r (average w (basisFun f) a)) (Q r H) := by
  rw [← h.avg_one a]
  simp only [average,map_smul,map_sum,smul_eq_mul]
  exact (Near.sum _ (fun b => (Near.root hζ (hw b)).mul_right
    ((h.int_basis _).2 r))).mul_left (by simp [Integral,hu])

theorem unit_factor (hp : 2 < p.val) (hne : q ≠ p) : pnorm p (factor q) = 1 := by
  have h : p.val.Coprime 2 := (Nat.coprime_primes p.property Nat.prime_two).mpr hp.ne'
  rw [factor,map_mul,pnorm_nat (coprime hne),mul_one]
  simpa using pnorm_nat h

theorem eisClean (p : Primes) (n : ℕ) :
    Clean p 0 ((240:ℂ)⁻¹ • (⇑E₄ ^ n - 1)) := by
  induction n with
  | zero =>
    simp only [pow_zero, sub_self,smul_zero]
    exact .const (.zero _)
  | succ n ih =>
    have h := ih.mul (.e4 p)
    rw [zero_add] at h
    convert h.add ((Clean.e4' p).mono zero_le_one) using 1
    rw [pow_succ,smul_mul_assoc,← smul_add,sub_mul,one_mul,sub_add_sub_cancel]


theorem eis_near (hp : p.val ∣ 240) (hζ : IsPrimitiveRoot ζ p.val)
    (n : ℕ) (r : ℚ) :
    Near p ζ (Q r (⇑E₄ ^ n)) (if r = 0 then 1 else 0) := by
  have h := (eisClean p n).onQ (N:=1)
    (fun z => congrArg (fun a => (240:ℂ)⁻¹ • (a ^ n - 1)) (weakE4.period z))
    (mdifferentiable_const.mul ((weakE4.holo.pow n).sub mdifferentiable_const))
  rw [Near,← Q_const, ← map_sub, show (fun _ : ℍ => (1:ℂ)) = 1 by rfl,
    ← smul_inv_smul₀ (by norm_num : (240:ℂ) ≠ 0) (⇑E₄ ^ n - 1),
    map_smul,smul_eq_mul,map_mul]
  refine (mul_le_of_le_one_right ((pnorm p).nonneg _) (h.2 r)).trans ?_
  obtain ⟨i,hi⟩ := hp
  rw [show (240:ℂ) = p.val * (i:ℂ) by exact_mod_cast hi,map_mul]
  exact (mul_le_of_le_one_right ((pnorm p).nonneg _) (Integral.natCast p i)).trans (Near.prime hζ)

theorem rat_norm (p : Primes) (d : ℚ) : pnorm p (d:ℂ) = ‖(d:ℚ_[p])‖ := by
  rw [pnorm_def,map_ratCast]
  simpa using PadicAlgCl.norm_extends p d

set_option backward.isDefEq.respectTransparency false in
theorem near_rat (hζ : IsPrimitiveRoot ζ p.val) (hk : p.val - 1 ∣ k) (d : ℚ)
    (hd : ‖(d:ℚ_[p])‖ = 1) : Near p ζ ((d:ℂ)^k) 1 := by
  let y : ℤ_[p] := ⟨_, hd.le⟩
  have hu : IsUnit y := PadicInt.isUnit_iff.mpr hd
  have hp : PadicInt.toZMod (y^k-1) = 0 := by
    obtain ⟨i,rfl⟩ := hk
    rw [map_sub,map_one,map_pow,pow_mul,ZMod.pow_card_sub_one_eq_one
      (hu.map PadicInt.toZMod).ne_zero,one_pow,sub_self]
  have h : ‖y^k-1‖ < 1 := PadicInt.not_isUnit_iff.mp (fun u => (u.map PadicInt.toZMod).ne_zero hp)
  have h' : ‖y^k-1‖ ≤ (p.val:ℝ)⁻¹ := by
    simpa using (PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one (y^k-1) 0).mp (by simpa)
  refine le_trans ?_ (Near.prime hζ)
  rw [show (d:ℂ)^k-1 = ((d^k-1 : ℚ):ℂ) by push_cast; rfl, rat_norm, pnorm_prime]
  rw [PadicInt.norm_def] at h'
  simpa [y] using h'


theorem near_transfer [Extension] {g : GLAd → ℍ → ℂ} (hg : Multiplier k g)
    (hζ : IsPrimitiveRoot ζ p.val) (hk : p.val - 1 ∣ k)
    (h : ∀ (y : K) (r : ℚ), Near p ζ (Q r (g y.val)) (if r = 0 then 1 else 0))
    (x : GLAd) (hx : x p ∈ GLq.K p) (r : ℚ) :
    Near p ζ (Q r (g x)) (if r = 0 then 1 else 0) := by
  obtain ⟨y,d,s,u,n,hd,hn,hu,hr,he,eq⟩ := hg.Q_transfer p x hx r
  have hd' : Integral p (d:ℂ) := (rat_norm p d).trans_le hd.le
  rw [eq]
  refine (((h y s).mul_right (pnorm_root p hn hu).le).mul_left (hd'.pow k)).trans ?_
  simp only [← hr]
  split
  · rename_i h0
    rw [he h0,one_mul,mul_one]
    exact near_rat hζ hk d hd
  · rw [zero_mul,mul_zero]
    exact .refl _

theorem DiamondTheorem.assemblyStep [Weighted] [Extension] : DiamondTheorem where
  exists_diamond p hp q hq hne χ hχ htriv := by
    obtain ⟨w,hw,e⟩ := weight hχ htriv
    obtain ⟨f,h⟩ := HasNum.eis_family (coprime hne) (odd hq) hq
    obtain ⟨g,hg,eg⟩ := (h.cov.average w).lift
    refine ⟨4*m q, Nat.mul_pos (by decide) (m_spec (odd hq) hq).1,
      g, ⟨hg, ?_, ?_⟩⟩
    · intro x a ha hi
      let y : K := ⟨a,ha⟩
      refine hg.right a _ (fun b hb => ?_) x
      change g ((⟨b,hb⟩ : K)*y).val = _ • g (⟨b,hb⟩ : K).val
      rw [eg,eg,map_mul]
      exact avg_eq e _ _ y hi
    · intro ζ hζ
      have hk : p.val-1 ∣ 4 := by rcases hp with h|h <;> rw [h]; decide
      have hm : p.val ∣ 240 := by rcases hp with h|h <;> rw [h] <;> decide
      refine near_transfer hg hζ (dvd_mul_of_dvd_left hk _) (fun y r => ?_)
      rw [eg]
      exact (h.near hζ hw (unit_factor (by omega) hne) _ r).trans (eis_near hm hζ _ r)

end OAI.NumberTheory.Transcendence.Modularity.Multiplier
