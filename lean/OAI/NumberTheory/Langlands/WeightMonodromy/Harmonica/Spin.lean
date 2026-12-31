module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Cell

/-!
# Gaussian wheel

Bounded-loss rotation built from reversible shears.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

open Real Filter

open LT.Shift (few_count count fl few_floor)

public abbrev Digit (N : ℕ) := ZMod N × ZMod N

namespace Spin

open SetTheory.Langlands

variable {N : ℕ} {X : Type}

@[expose] public section

def val (x : ZMod N) : ℝ := x.valMinAbs

def center (m : Digit N) : ℂ := ⟨val m.1,val m.2⟩

def snap (N : ℕ) (z : ℂ) : Digit N := (⌊z.re⌋, ⌊z.im⌋)

def dust (B : ℝ) : ℕ := count (B+1) * count (B+1)

def bits : ℕ := count 3 * count 3

lemma adds (N : ℕ) : FewAdd bits (snap N) := by
  exact ((few_floor.precomp Complex.reAddGroupHom).postcomp
    (Int.castRingHom (ZMod N))).pair
    ((few_floor.precomp Complex.imAddGroupHom).postcomp (Int.castRingHom (ZMod N)))

lemma tiny (N : ℕ) {B : ℝ} {f : X → ℂ} (h : ∀ x, ‖f x‖ ≤ B) :
    Few (dust B) (fun x => snap N (f x)) := by
  refine Few.pair ?_ ?_
  · refine (few_count (f := fun x => ⌊(f x).re⌋) fun x => ?_).map _
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (fl (f x).re), abs_le.mp (Complex.abs_re_le_norm (f x)), h x]
  · refine (few_count (f := fun x => ⌊(f x).im⌋) fun x => ?_).map _
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (fl (f x).im), abs_le.mp (Complex.abs_im_le_norm (f x)), h x]

lemma size [NeZero N] (x : ZMod N) : |val x| ≤ (N:ℝ)/2 := by
  rw [le_div_iff₀ (by norm_num)]
  unfold val
  exact_mod_cast (show |x.valMinAbs| *2 ≤ (N:ℤ) from by
    rcases x.valMinAbs_mem_Ioc with ⟨l,u⟩; rw [abs_eq_max_neg]; omega)

end

private def Slur (k : ℕ) (b : ℝ) (f : X → ℝ) : Prop :=
  ∃ g, Few k g ∧ ∀ x, |f x - g x| ≤ b

private lemma plus {f g : X → ℝ} {k l : ℕ} {b c : ℝ}
    (h : Slur k b f) (i : Slur l c g) :
    Slur (k*l) (b+c) (fun x => f x + g x) := by
  obtain ⟨u,hu,eu⟩ := h
  obtain ⟨v,hv,ev⟩ := i
  refine ⟨_,hu.add hv,fun x => ?_⟩
  rw [add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add (eu _) (ev _))

private lemma times {f : X → ℝ} {k : ℕ} {b c : ℝ} (hc : |c| ≤ 1)
    (h : Slur k b f) : Slur k b (fun x => c * f x) := by
  obtain ⟨u,hu,eu⟩ := h
  refine ⟨_,hu.map (c * ·),fun x => ?_⟩
  rw [← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (eu x)

variable [NeZero N]

private def sh (a : ℝ) (x y : ZMod N) := x + (⌊a * val y⌋ : ZMod N)

private lemma slip {a : ℝ} (ha : |a| ≤ 1) (x y : X → ZMod N) :
    Slur (count 3) 1 (fun t =>
      val (x t) + a * val (y t) - val (sh a (x t) (y t))) := by
  have h (t) : (N:ℤ) ∣ (x t).valMinAbs + ⌊a * val (y t)⌋ - (sh a (x t) (y t)).valMinAbs := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [ZMod.coe_valMinAbs, sh]
  choose q e using h
  have eq t : (N:ℝ)*q t = val (x t) + ⌊a * val (y t)⌋ - val (sh a (x t) (y t)) := by
    unfold val
    exact_mod_cast (e t).symm
  refine ⟨_,(few_count (f := q) ?_).map (fun z => (N:ℝ)*z),?_⟩
  · intro t
    have m : 1 ≤ (N:ℝ) := by exact_mod_cast NeZero.pos N
    have g := (show |a * val (y t)| ≤ (N:ℝ)/2 by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans (size _))
    rw [abs_le]
    constructor <;> apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) by linarith) <;>
      rw [eq] <;> linarith [abs_le.mp g, abs_le.mp (size (x t)),
        abs_le.mp (size (sh a (x t) (y t))), abs_le.mp (fl (a * val (y t)))]
  · intro t
    rw [eq, abs_le]
    constructor <;> linarith [abs_le.mp (fl (a * val (y t)))]

private def hor (a : ℝ) : Equiv.Perm (Digit N) where
  toFun x := (sh a x.1 x.2, x.2)
  invFun x := (x.1 - (⌊a * val x.2⌋ : ZMod N), x.2)
  left_inv x := by simp [sh]
  right_inv x := by simp [sh]

private def ver (b : ℝ) : Equiv.Perm (Digit N) :=
  (Equiv.prodComm ..).trans ((hor b).trans (Equiv.prodComm ..))

omit [NeZero N] in
private lemma to_floor {z : X → ZMod N} {f : X → ℝ} {k b}
    (h : Slur k b (fun x => f x - val (z x))) :
    Few (k * count (b+2)) (fun x => (⌊f x⌋ : ZMod N) - z x) := by
  obtain ⟨u,hu,eu⟩ := h
  have small x : |((⌊f x⌋ - (z x).valMinAbs - ⌊u x⌋ : ℤ) : ℝ)| ≤ b+2 := by
    push_cast
    have t := abs_le.mp (eu x)
    unfold val at t
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (fl (f x)), abs_le.mp (fl (u x))]
  refine (hu.map₂ (few_count small) (fun r i => ((i+⌊r⌋ : ℤ) : ZMod N))).congr ?_
  intro x
  rw [sub_add_cancel, Int.cast_sub, ZMod.coe_valMinAbs]

@[expose] public def triple : ℕ :=
  let k := count 3
  (k * (k*k) * k * count (1+(1+1)+1+2)) * (k*k * count (1+1+2))

private lemma positive (N : ℕ) [NeZero N] (ρ : ℂ) (unit : ‖ρ‖ = 1)
    (h : 0 ≤ ρ.re) :
    ∃ e : Equiv.Perm (Digit N), Few triple (fun m => snap N (ρ * center m) - e m) := by
  let b := ρ.im
  let a := -b/(1 + ρ.re)
  have hb : |b| ≤ 1 := unit ▸ Complex.abs_im_le_norm _
  have pos : 0 < 1 + ρ.re := by linarith
  have ha : |a| ≤ 1 := by
    rw [show a = _ from rfl, abs_div, abs_neg, abs_of_pos pos, div_le_one pos]
    linarith
  have co : ρ.re = 1 + a*b := by
    have eq := Complex.sq_norm ρ
    rw [Complex.normSq_apply, unit] at eq
    unfold a b
    field_simp
    linarith
  have si : -ρ.im = a*(1+ρ.re) := by
    unfold a b; rw [div_mul_cancel₀ _ pos.ne']
  let x (m : Digit N) := sh a m.1 m.2
  let y (m : Digit N) := sh b m.2 (x m)
  let z (m : Digit N) := sh a (x m) (y m)
  have u := slip ha (X := Digit N) Prod.fst Prod.snd
  have v := plus (times hb u) (slip hb Prod.snd x)
  have w := plus (plus u (times ha v)) (slip ha x y)
  use ((hor a).trans (ver b)).trans (hor a)
  unfold triple
  refine Few.pair (to_floor (z := z) (f := fun m => (ρ * center m).re) ?_)
    (to_floor (z := y) (f := fun m => (ρ * center m).im) ?_)
  · convert w using 1
    funext m
    rw [Complex.mul_re, sub_eq_add_neg (ρ.re * _), ← neg_mul, si, co]
    simp only [center,z,y,x]
    ring
  · convert v using 1
    funext m
    rw [Complex.mul_im, co]
    simp only [center,y,x]
    rw [show ρ.im = b from rfl]
    ring

@[expose] public def fine := triple + bits*triple

public theorem rotates (N : ℕ) [NeZero N] (ρ : ℂ) (unit : ‖ρ‖ = 1) :
    ∃ e : Equiv.Perm (Digit N), Few fine (fun m => snap N (ρ * center m) - e m) := by
  by_cases h : 0 ≤ ρ.re
  · obtain ⟨e,t⟩ := positive N ρ unit h
    exact ⟨e,t.weaken (Nat.le_add_right ..)⟩
  obtain ⟨e,t⟩ := positive N (-ρ) (by simpa) (by simp; linarith)
  refine ⟨e.trans (Equiv.neg _), Few.weaken ?_ (Nat.le_add_left ..)⟩
  have z := (adds N).errors (fun m : Digit N => ρ * center m) (fun m => -ρ * center m)
  refine (z.map₂ t (fun u v => snap N 0 - u - v)).congr fun m => ?_
  rw [show ρ * center m + -ρ * center m = 0 by ring]
  change _ = _ - -e m
  abel

end Spin
end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica
