module

public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Action
public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Spanning

/-!
# Functions on the period orbit

The IA filtration gives translations in successive weights.
Orbit points satisfy all rational relations of the initial values.
Using this in weight ≤ 2 gives important seed information on the
cocycle. In depth one we obtain a more precise transformation law
for the displacements; we only need to know the law along certain
elements, for which we can explicitly calculate the transformed loop
generators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves Series
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
namespace Actor

variable {A : Words ℂ Bool} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
variable (a : Actor A Γ)
variable {m n d e : ℕ} {s t : Γ}


theorem period_ne : period ≠ 0 := by simp [period,Real.pi_ne_zero]

def Z (s : Γ) := A * a.ψ (1 + a.Δ a.ι s)

theorem transfer_point (s : Γ) (p : MvPolynomial (Option (List Bool)) ℚ)
    (h : MvPolynomial.aeval (tuple A period) p = 0) :
    MvPolynomial.aeval (tuple (a.Z s) (a.ι (a.χ s) * period)) p = 0 := by
  rw [Z,← map_h]; exact a.transfer s p h

theorem transfer_zero {w : List Bool} (h : A w = 0) (s : Γ) : a.Z s w = 0 := by
  simpa [tuple] using a.transfer_point s (MvPolynomial.X (some w)) (by simpa [tuple])

@[simp] theorem Z_one : a.Z 1 = A := by simp [Z]

@[simp] theorem Z_c : a.Z a.c = A := by simp [Z]

@[simp] theorem Z_mul_c (s : Γ) : a.Z (s*a.c) = a.Z s := by
  rw [Z,cocycle]; simp [Z]

include a in
theorem aug_assoc : aug A = 1 := a.kz.nil

@[simp] theorem aug_Z (s) : aug (a.Z s) = 1 := by simp [Z,a.aug_assoc,a.aug_ψ]

theorem Z_diff (s t) :
    a.Z s - a.Z t = A * a.ψ (a.Δ a.ι s - a.Δ a.ι t) := by
  rw [Z,Z,←mul_sub,←map_sub]; simp

theorem Z_base (s) :
    a.Z s - A = A * a.ψ (a.Δ a.ι s) := by simpa using a.Z_diff s 1

theorem Z_extend (s t) :
    a.Z (s*t) - a.Z s = a.Z s * a.ψ (a.act a.ι s (a.Δ a.ι t)) := by
  rw [Z_diff,extend_right,map_mul,← mul_assoc,Z]

theorem augPsi : Aug a.ψ := by intro i; rw [a.aug_ψ,aug_X]

theorem ψ_leading (i : Bool) :
    (a.ψ (X i) - period • X i).OrderGE 2 := by
  rw [← high_iff]
  have hx : High allWords 2
      (exp (period • X i) - (1 + period • X i) : NC ℂ) := by
    rw [high_iff]
    refine next (by simp : OrderGE _ 1) ?_
    intro w hw
    obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp hw; simp
  cases i with
  | false => simpa [← a.ψ_X] using hx
  | true =>
    have eq := a.ψ_Y
    rw [map_add,map_one] at eq
    refine conjugate a.aug_assoc eq hx ?_
    have h : (A - 1).OrderGE 1 := by simp [a.aug_assoc]
    have hp : (period • X true : NC ℂ).OrderGE 1 := by simp
    rw [high_iff]
    exact (hp.mul h).sub (h.mul hp)

/-- First-order displacement on the orbit. -/
theorem displacement (hs : (a.delta s).OrderGE d) {w : List Bool} (hw : w.length ≤ d) :
    a.Z s w - A w = period ^ w.length * a.ι (a.delta s w) := by
  rw [← Series.sub_apply,Z_base,← map_delta,leading_apply a.augPsi period a.ψ_leading
    (hs.map _) a.aug_assoc hw,map_apply]

theorem delta_zero (hs : (a.delta s).OrderGE d)
    {w : List Bool} (hw : w.length ≤ d) (h : a.Z s w = A w) :
    a.delta s w = 0 := by
  have e := a.displacement hs hw
  rw [h,sub_self] at e
  apply a.injective; rw [map_zero]
  exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ period_ne)

theorem IA.translate_Z {a : Actor A Γ} (hs : a.IA d s) (t)
    {w : List Bool} (hw : w.length ≤ d) :
    a.Z (s*t) w = a.Z t w + period ^ w.length * a.ι (a.delta s w) := by
  rw [add_comm,← sub_eq_iff_eq_add,← Series.sub_apply,Z_diff,
    leading_apply a.augPsi period a.ψ_leading (translate_order hs.ker (hs.map _) _)
      a.aug_assoc hw,
    agree (translate_top hs.ker (hs.map _) _) (by omega), Δ_apply]

theorem IA.fixed {a : Actor A Γ} (hs : a.IA d s) (t)
    {w : List Bool} (hw : w.length < d) :
    a.Z (s*t) w = a.Z t w := by
  rw [hs.translate_Z t hw.le, hs.ord w hw]; simp

/-! ## First terms -/

theorem delta_two (s) : (a.delta s).OrderGE 2 := by
  refine next (a.order_one _ _) ?_
  intro w hw
  refine a.delta_zero (a.order_one _ _) hw.le ?_
  obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp hw
  rw [a.transfer_zero (a.kz.letter i),a.kz.letter]

/-- Bracket of the two letters. -/
def bracketXY (R : Type*) [CommRing R] : NC R :=
  W [false,true] - W [true,false]

theorem bracket_order (R : Type*) [CommRing R] : (bracketXY R).OrderGE 2 :=
  (orderGE_W _).sub (orderGE_W _)

@[simp] theorem map_bracket {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S) :
    Series.map ρ (bracketXY R) = bracketXY S := by simp [bracketXY]

include a in
theorem first_value {w : List Bool} (hw : w.length = 2) :
    24 * A w = period^2 * bracketXY ℂ w := by
  have he : 24 * A [false,true] = period^2 := by
    rw [a.kz.digit_two,period,mul_pow,Complex.I_sq]; ring
  have hs := a.kz.shuffle [true] [false]
  rw [a.kz.letter,zero_mul,shuffleSum_cons_cons] at hs
  rcases w with _|⟨i,w⟩
  · simp at hw
  obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp (show w.length=1 by simpa using hw)
  by_cases e : i = j
  · subst j
    have hz : A [i,i] = 0 := a.kz.replicate i (by decide : 2 ≠ 0)
    cases i <;> simp [bracketXY,hz]
  simp at hs
  cases i <;> cases j <;> simp_all [bracketXY]
  linear_combination 24 * hs - he

theorem Z_first (s : Γ) {w : List Bool} (hw : w.length = 2) :
    24 * a.Z s w = (a.ι (a.χ s) * period)^2 * bracketXY ℂ w := by
  have hb : algebraMap ℚ ℂ (bracketXY ℚ w) = bracketXY ℂ w := by
    rw [← map_apply,map_bracket]
  have h := a.transfer_point s
    (24 * MvPolynomial.X (some w) - MvPolynomial.X none ^2 * MvPolynomial.C (bracketXY ℚ w))
  simp only [map_sub,map_mul,map_ofNat,map_pow,MvPolynomial.aeval_X,MvPolynomial.aeval_C,
    tuple,hb,sub_eq_zero] at h
  exact h (a.first_value hw)

theorem Z_xy (s : Γ) :
    a.Z s [false,true] = (a.ι (a.χ s) * period)^2/24 := by
  have h := a.Z_first s (w := [false,true]) rfl
  simp [bracketXY] at h
  linear_combination h/24

theorem ker_ia (h : a.χ s = 1) : a.IA 3 s := by
  refine ⟨h,next (a.delta_two s) (fun w hw => a.delta_zero (a.delta_two s) hw.le ?_)⟩
  apply mul_left_cancel₀ (by norm_num : (24 : ℂ) ≠ 0)
  rw [a.Z_first s hw,h,map_one,one_mul,a.first_value hw]

theorem delta_g :
    (a.delta a.g - bracketXY ℤ_[2]).OrderGE 3 := by
  refine next ((a.delta_two _).sub (bracket_order _)) ?_
  intro w hw
  rw [Series.sub_apply,sub_eq_zero]
  apply a.injective
  rw [← map_apply a.ι (bracketXY _),map_bracket]
  apply mul_left_cancel₀ (pow_ne_zero w.length period_ne)
  rw [← a.displacement (a.delta_two _) hw.le,hw]
  have h := a.Z_first a.g hw
  rw [a.χ_g,map_ofNat] at h
  linear_combination h/24 - a.first_value hw/24

theorem Δ_g {R : Type*} [CommRing R] (ρ : ℤ_[2] →+* R) :
    (a.Δ ρ a.g - bracketXY R).OrderGE 3 := by
  simpa using a.delta_g.map ρ

/-! ## Depth one -/

def depth : Probe where
  sees _ := True
  factor := fun _ => ⟨trivial,trivial⟩
  rank := List.count true
  rank_add _ _ := List.count_append

theorem Z_depth (s) : High depth 1 (a.Z s - 1) := by
  intro w _ hw
  change w.count true < 1 at hw
  rw [Series.sub_apply]
  by_cases h : w = []
  · rw [h,← aug_apply,aug_Z]; simp
  have e : w = List.replicate w.length false := by
    rw [List.eq_replicate_length]
    rintro (_|_) hi
    · rfl
    · have := List.count_pos_iff.mpr hi; omega
  rw [a.transfer_zero (by rw [e,a.kz.replicate false (by simpa)])]
  simp [h]

/-- A prescribed form for the loop formulas. -/
structure Twist (L : ℂ) (B : NC ℂ) (F : Change ℂ) : Prop where
  augFn : Aug F
  one : aug B = 1
  dep : High depth 1 (B - 1)
  x : F (1 + X false) = exp (L • X false)
  y : B * F (1 + X true) = exp (L • X true) * B

section twist
variable {L : ℂ} {B C : NC ℂ} {F G : Change ℂ}

theorem expY_depth (L : ℂ) :
    High depth 1 (exp (L • X true) - 1 : NC ℂ) := by
  intro w _ hw
  change w.count true < 1 at hw
  by_cases h : w = []
  · rw [h,←aug_apply]; simp
  rw [Series.sub_apply,exp,univariate_smul_X_apply,ite_eq_right]
  · simp [h]
  · rintro ⟨e,_⟩
    apply_fun List.count true at e
    simp at e
    have := List.length_pos_iff.mpr h
    omega

theorem Twist.no_conjugation (h : Twist L B F) :
    High depth 2 (F (X true) - (exp (L • X true)-1)) := by
  have eq := h.y
  rw [map_add,map_one] at eq
  exact conjugate h.one eq (by simp) (((expY_depth L).mul h.dep).sub (h.dep.mul (expY_depth L)))

theorem Twist.diff (h : Twist L B F) (h' : Twist L C G) (f) :
    High depth 2 (F f - G f) := by
  refine difference_const h.augFn h'.augFn ?_ _
  rintro (_|_)
  · have e := h.x.trans h'.x.symm
    simp at e
    simp [e]
  · simpa using h.no_conjugation.sub h'.no_conjugation

theorem scale_exp (k : ℂ) (i) :
    scale k (exp (L • X i)) = exp ((k*L) • X i) := by
  rw [scale,subst_exp,map_smul,subst_X,← mul_smul,mul_comm]

theorem aug_scale (k : ℂ) (f) : aug (scale k f) = aug f :=
  aug_subst _ _ _

theorem Twist.scaled (h : Twist L B F) (k : ℂ) :
    Twist (k*L) (scale k B) ((scale k).comp F) where
  augFn i := by rw [AlgHom.comp_apply,aug_scale,h.augFn i]
  one := by rw [aug_scale,h.one]
  dep := by
    rw [← map_one (scale k),← map_sub]
    intro w hw hl
    rw [scale_apply,h.dep _ hw hl,mul_zero]
  x := by rw [AlgHom.comp_apply,h.x,scale_exp]
  y := by rw [AlgHom.comp_apply,← map_mul,h.y,map_mul,scale_exp]

end twist

theorem twistBase : Twist period A a.ψ where
  augFn := a.augPsi
  one := a.aug_assoc
  dep := by simpa using a.Z_depth 1
  x := a.ψ_X
  y := a.ψ_Y

def Acts (s : Γ) (k : ℂ) : Prop :=
  Twist (k * period) (a.Z s) (a.ψ.comp (a.act a.ι s))

theorem aug_comp (s) : Aug (a.ψ.comp (a.act a.ι s)) := by
  intro i; rw [AlgHom.comp_apply,a.aug_ψ,a.augAct]

theorem loop_pow (k : ℕ) (i) :
    (exp (period • X i) : NC ℂ)^k = exp (((k:ℂ)*period) • X i) := by
  rw [← exp_nsmul,mul_smul,Nat.cast_smul_eq_nsmul]

theorem acts_nat {k : ℕ} (h : a.Inertia a.ι s (fun i => (1 + X i)^k)) :
    a.Acts s k where
  augFn := a.aug_comp s
  one := a.aug_Z s
  dep := a.Z_depth s
  x := by rw [AlgHom.comp_apply,h.1,map_pow,a.ψ_X,loop_pow]
  y := by
    have hs : SemiconjBy A (a.ψ (1 + X true)) (exp (period • X true)) := a.ψ_Y
    rw [AlgHom.comp_apply,Z,mul_assoc,←map_mul,h.2,map_mul,map_pow,←mul_assoc,
      hs.pow_right k,loop_pow,mul_assoc]

theorem acts_ker (h : a.χ s = 1) : a.Acts s 1 := by
  rw [← Nat.cast_one (R:=ℂ)]
  exact a.acts_nat (by simpa using a.inertia_one a.ι h)

theorem acts_g : a.Acts a.g 5 := by simpa using a.acts_nat (a.inertia_g a.ι)

theorem loop_inv (i) :
    (exp ((-1*period) • X i) : NC ℂ) * exp (period • X i) = 1 := by
  rw [neg_one_mul,neg_smul,← exp_add ((Commute.refl (period • X i : NC ℂ)).neg_left)]
  simp

theorem acts_c : a.Acts a.c (-1) where
  augFn := a.aug_comp a.c
  one := a.aug_Z a.c
  dep := a.Z_depth a.c
  x := by
    rw [AlgHom.comp_apply]
    symm
    refine left_inv_eq_right_inv (loop_inv false) ?_
    rw [←a.ψ_X,←map_mul,a.act_c,map_one]
  y := by
    rw [AlgHom.comp_apply,Z_c]
    have e : exp ((-1*period) • X true) * A * a.ψ (1 + X true) = A := by
      rw [mul_assoc,a.ψ_Y,← mul_assoc,loop_inv,one_mul]
    conv => lhs; lhs; rw [← e]
    rw [mul_assoc,← map_mul,a.act_c,map_one,mul_one]

variable {a}

theorem Acts.compare {k : ℂ} (h : a.Acts s k) (t : Γ) :
    High depth 2 (a.Z (s*t) - a.Z s - scale k (a.Z t - A)) := by
  have hz : High depth 1 (a.Z (s*t) - a.Z s) := by
    simpa using (a.Z_depth (s*t)).sub (a.Z_depth s)
  have hs := a.twistBase.scaled k
  have hg : High depth 1 (a.Z s - scale k A) := by
    simpa using h.dep.sub hs.dep
  rw [Z_extend] at hz ⊢
  rw [Z_base,map_mul]
  have hd := h.diff hs (a.Δ a.ι t)
  rw [AlgHom.comp_apply,AlgHom.comp_apply] at hd
  convert! (hg.mul (hz.cancel h.one)).add (hd.left (scale k A)) using 1
  rw [sub_mul,mul_sub]; abel

section displacement

/-- Displacement function. -/
def move (a : Actor A Γ) (w : List Bool) (s : Γ) := a.Z s w - A w

variable {w : List Bool} (hw : w.count true = 1)
include hw

theorem Acts.move {k : ℂ} (h : a.Acts s k) (t : Γ) :
    a.move w (s*t) = a.move w s + k ^ w.length * a.move w t := by
  have e := h.compare t w trivial (show w.count true < 2 by omega)
  rw [Series.sub_apply,Series.sub_apply,scale_apply,Series.sub_apply] at e
  unfold Actor.move
  linear_combination e

theorem move_add (hs : a.χ s = 1) (t) :
    a.move w (s*t) = a.move w s + a.move w t := by
  rw [(a.acts_ker hs).move hw,one_pow,one_mul]

theorem move_div (h : a.χ s = a.χ t) :
    a.move w (s/t) = a.move w s - a.move w t := by
  rw [eq_sub_iff_add_eq, ← move_add hw (χ_div h), div_mul_cancel]

theorem move_pow (hs : a.χ s = 1) (k : ℕ) :
    a.move w (s^k) = k * a.move w s := by
  induction k with
  | zero => simp [move]
  | succ k ih =>
    rw [pow_succ',move_add hw hs,ih,Nat.cast_succ]; ring

theorem move_comm (hs : a.χ s = 1) (ht : a.χ t = 1) :
    a.move w (comm s t) = 0 := by
  rw [comm,move_div hw (a.χ_swap ..),move_add hw hs,move_add hw ht]; abel

/-- For odd weight, if the displacement is nontrivial it is already
nontrivial on the IA step of corresponding weight. First use c, then
repeatedly use g and the resonance-free weight shift. -/
theorem exists_move_ia (ho : Odd w.length) (h : ∃ s, a.move w s ≠ 0) :
    ∃ s, a.IA w.length s ∧ a.move w s ≠ 0 := by
  suffices ∀ d ≤ w.length, ∃ s, a.IA d s ∧ a.move w s ≠ 0 from this _ le_rfl
  intro d hd
  induction d with
  | zero =>
    obtain ⟨s,hs⟩ := h
    refine ⟨comm a.c s, ⟨a.χ_comm ..,orderGE_zero _⟩, ?_⟩
    have hc : a.move w a.c = 0 := by simp [move]
    have he : a.move w (s*a.c) = a.move w s := by simp [move]
    rw [comm,move_div hw (a.χ_swap ..),a.acts_c.move hw,hc,ho.neg_one_pow,he,
        zero_add,neg_one_mul,← neg_add',← two_mul]
    simp [hs]
  | succ d ih =>
    obtain ⟨s,hs,hne⟩ := ih (by omega)
    refine ⟨_,hs.raise,?_⟩
    have hk := hs.pow (5^d)
    have ne : (5:ℂ)^w.length - 5^d ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast (pow_lt_pow_right₀ (by decide : 1 < 5) hd).ne'
    rw [move_div hw (by rw [map_mul,map_mul,hs.ker,hk.ker,mul_one,one_mul]),
      a.acts_g.move hw,move_add hw hk.ker,move_pow hw hs.ker,
      Nat.cast_pow,Nat.cast_ofNat,add_comm,add_sub_add_right_eq_sub,← sub_mul]
    exact mul_ne_zero ne hne

end displacement

end Actor
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
