module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Spin
public import OAI.ArithmeticGeometry.Langlands.Codec.Carries

/-!
# Archimedean slate
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

open Real Filter

open NumberField

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

@[expose] public section

variable (E) in
structure Slate where
  emb : E →+* ℂ
  unit : 𝓞 E
  value : emb unit = Complex.I

namespace Slate

open ArithmeticGeometry.Langlands SetTheory.Langlands

variable (S : Slate E)

def pair (x y : ℤ) : 𝓞 E := x + S.unit * y

lemma emb_pair (x y) : S.emb (S.pair x y) = ⟨x,y⟩ := by
  simp [pair, S.value]; apply Complex.ext <;> simp

lemma house_unit : house (S.unit:E) ≤ 1 := by
  have h : (S.unit:E)^2 = -1 := by
    apply S.emb.injective
    rw [map_pow,map_neg,map_one,S.value,Complex.I_sq]
  rw [house, pi_norm_le_iff_of_nonneg zero_le_one]
  intro σ
  change ‖σ S.unit‖ ≤ 1
  have e := congrArg (fun x => ‖σ x‖) h
  simp only [map_pow,norm_pow,map_neg,map_one,norm_neg,norm_one] at e
  nlinarith

lemma house_pair (x y) : house (S.pair x y:E) ≤ |(x:ℝ)| + |(y:ℝ)| := by
  simp [pair]
  refine (house_add_le ..).trans (add_le_add (by simp) ((house_mul_le ..).trans ?_))
  rw [house_intCast,Int.cast_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) S.house_unit

def stone (z : ℂ) := S.pair ⌊z.re⌋ ⌊z.im⌋

lemma accuracy (z : ℂ) : ‖S.emb (S.stone z) - z‖ ≤ 2 := by
  rw [stone, emb_pair]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  exact (add_le_add (LT.Shift.fl z.re) (LT.Shift.fl z.im)).trans (by norm_num)

lemma bulk (z : ℂ) : house (S.stone z:E) ≤ 2*‖z‖ + 2 := by
  refine (S.house_pair ..).trans ?_
  have e (x : ℝ) : |(⌊x⌋:ℝ)| ≤ |x|+1 := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (LT.Shift.fl x), abs_le.mp (le_refl |x|)]
  linarith [e z.re,e z.im,Complex.abs_re_le_norm z,Complex.abs_im_le_norm z]

variable {N n : ℕ}

def puck (m : Digit N) := S.pair m.1.valMinAbs m.2.valMinAbs

lemma hit (m : Digit N) : S.emb (S.puck m) = Spin.center m := S.emb_pair ..

lemma small [NeZero N] (m : Digit N) : house (S.puck m : E) ≤ N :=
  (S.house_pair ..).trans ((add_le_add (Spin.size _) (Spin.size _)).trans (by linarith))

def ear (u : ℂ) : (𝓞 E) →+ ℂ where
  toFun z := S.emb z / u
  map_zero' := by simp
  map_add' := by simp [add_div]

lemma struck (m : Digit N) (z : 𝓞 E) (u : ℂ) :
    S.ear u (z * S.puck m) = S.ear u z * Spin.center m := by
  rw [← S.hit]
  simp [ear]
  ring

variable (c : Codec E K) (u : ℂ)

def play (N : ℕ) (x : Word K n) : Digit N :=
  Spin.snap N (S.ear u (c.τ x))

def debt := c.carry * Spin.bits * Spin.bits

lemma adds : FewAdd (debt c) (S.play c u N (n:=n)) :=
  ((Spin.adds _).precomp (S.ear u)).comp (c.fewAdd_τ n)

def Song (μ : ℂ) (v : Digit N → Digit N) : Prop :=
  Few (Spin.fine + 1) (fun m => Spin.snap N (μ * Spin.center m) - v m)

lemma song_zero : Song 0 (0 : Digit N → Digit N) := by
  simp only [Song,zero_mul,Pi.zero_apply,sub_zero]
  exact (Few.const _).weaken (Nat.le_add_left ..)

lemma song [NeZero N] (μ : ℂ) (unit : ‖μ‖ = 1) :
    ∃ e : Equiv.Perm (Digit N), Song μ e := by
  obtain ⟨e,t⟩ := Spin.rotates N μ unit
  exact ⟨e,t.weaken (Nat.le_add_right ..)⟩

def dues := (c.carryBound 1 * Spin.bits) * (Spin.dust 1 * Spin.bits) * (Spin.fine + 1)

lemma track [NeZero N] {μ : ℂ} {v : Digit N → Digit N} (h : Song μ v)
    (z : 𝓞 E) (room : house (z:E) * N ≤ c.base ^ n)
    (drift : ‖S.ear u z - μ‖ * N ≤ 1) :
    Few (dues c) (fun m => S.play c u N (c.red n z * c.red n (S.puck m)) - v m) := by
  let f (m : Digit N) := z * S.puck m
  have bound m : house (f m : E) ≤ 1 * c.base ^ n := by
    rw [one_mul]
    change house ((algebraMap (𝓞 E) E) (_*_)) ≤ _
    rw [map_mul]
    exact (house_mul_le ..).trans
      ((mul_le_mul_of_nonneg_left (S.small m) (house_nonneg _)).trans room)
  have carry := ((Spin.adds N).precomp (S.ear u)).differences (c.few_τ_red bound)
  let g (m : Digit N) := μ * Spin.center m
  have err m : ‖S.ear u (f m) - g m‖ ≤ 1 := by
    unfold f g
    rw [struck, ← sub_mul, norm_mul]
    have low : ‖Spin.center m‖ ≤ N :=
      S.hit m ▸ (norm_embedding_le_house _ S.emb).trans (S.small m)
    exact (mul_le_mul_of_nonneg_left low (norm_nonneg _)).trans drift
  have diff := (Spin.tiny N err).sub ((Spin.adds N).sub_errors (fun m => S.ear u (f m)) g)
  unfold Song at h
  refine ((carry.add diff).add h).congr fun m => ?_
  rw [play, ← map_mul]
  change _ = Spin.snap N (S.ear u (c.τ (c.red n (f m)))) - v m
  unfold g
  abel

end Slate
end
end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica
