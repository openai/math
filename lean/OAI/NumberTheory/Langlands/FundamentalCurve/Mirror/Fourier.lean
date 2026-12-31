module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Badge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Isolate

/-! Deck Fourier sum for the kernel of multiplication by n. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space


namespace Fourier

variable {ι : Type} {n : ℤ}

abbrev Keys (ι : Type) (n : ℤ) := ι → Code.Grid n

def point (k : Keys ι n) (i : ι) := grid n 0 (k i)

lemma point_zero : point (0 : Keys ι n) = 0 := by
  ext i : 1
  simp [point,grid,preimagePoint]
  left; ext <;> simp

variable [NeZero n]

lemma unique : Function.Injective (redV ∘ point (ι:=ι) (n:=n)) :=
  fun _ _ e => funext fun i => grid_injective _ (congrFun e i)

lemma periodic (k : Keys ι n) : Periods (n • point k) := by
  intro i
  simpa [point] using grid_red_mul 0 (k i)

lemma key {x : ι → P} (hx : Periods (n • x)) :
    ∃ k : Keys ι n, redV (point k) = redV x := by
  choose k hk using fun i => grid_cover (show n • red (x i) = red 0 from by
    rw [← map_zsmul]
    simpa using red_eq_zero.mpr (hx i))
  exact ⟨k,funext hk⟩

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma shift {x : ι → P} (hx : Periods (n • x)) :
    ∃ e : Equiv.Perm (Keys ι n), ∀ k, redV (point (e k)) = redV x + redV (point k) := by
  choose f hf using fun k : Keys ι n => key (x := x + point k) (by
    rw [smul_add]; exact hx.add (periodic k))
  simp_rw [map_add] at hf
  have inj : Function.Injective f := fun i j e => unique (add_left_cancel (a := redV x) (by
    simp only [Function.comp_apply]; rw [← hf,← hf,e]))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),hf⟩


variable [Phases] [PhaseLaws]

lemma fourier_vanish {l : ι → P} (hl : Periods l)
    (x : ι → P) (hx : Periods (n • x)) (hne : pairing l x ^ 2 ≠ 1) :
    ∑ k : Keys ι n, pairing l (point k)^2 = 0 := by
  obtain ⟨e,he⟩ := shift hx
  by_contra hn
  refine hne ((mul_eq_right₀ hn).mp ?_)
  calc
    _ = ∑ k : Keys ι n, pairing l (point (e k))^2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      obtain ⟨m,hm,hm'⟩ := redV_eq (show redV (x + point k) = redV (point (e k)) by
        rw [he,map_add])
      rw [hm', pairing_add_right,mul_pow,pairing_periods_sq hl hm,mul_one,
        pairing_add_right,mul_pow]
    _ = _ := Equiv.sum_comp e (fun k => pairing l (point k)^2)

omit [Phases] [PhaseLaws] in
lemma card : (Fintype.card (Keys ι n) : ℤ) = (n^2)^(Fintype.card ι) := by
  rw [Fintype.card_fun, Nat.cast_pow, grid_card]

variable [Division] [TorsionData] [UnaryLaws]

lemma vanish {k : Keys ι n} (hk : k ≠ 0) :
    ∑ j : Keys ι n, pairing (n • point k) (point j)^2 = 0 := by
  by_contra h
  refine hk (unique ?_)
  simp only [Function.comp_apply,point_zero,map_zero]
  refine funext (fun i => red_eq_zero.mpr ((phase_detect _).mpr (fun l hl => ?_)))
  let x : ι → P := Pi.single i (l/n)
  have e : (n : P)*(l/n) = l := mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n)
  have hx : Periods (n • x) := by
    intro j
    by_cases hji : j = i
    · simp [x,hji,e,hl]
    · simp [x,hji]
  have hp : pairing (n • point k) x^2 = 1 := not_not.mp fun ne =>
    h (fourier_vanish (periodic k) x hx ne)
  rw [pairing_single_right, Pi.smul_apply,zsmul_eq_mul,phase_int,e] at hp
  rw [phase_swap,inv_pow,hp,inv_one]


lemma isolate {V : Type*} [AddCommGroup V] [Module K0 V] (v : Keys ι n → V)
    (h : ∀ j : Keys ι n, ∑ k, pairing (n • point k) (point j)^2 • v k = 0) :
    v 0 = 0 := by
  rw [← smul_eq_zero_iff_right (show (Fintype.card (Keys ι n) : K0) ≠ 0 by
    exact_mod_cast Fintype.card_pos.ne')]
  have hh := congrArg (fun f : Keys ι n → V => ∑ j, f j) (funext h)
  rw [Finset.sum_const_zero, Finset.sum_comm] at hh
  simp_rw [← Finset.sum_smul] at hh
  rw [Finset.sum_eq_single 0] at hh
  · simpa [point_zero] using hh
  · intro k _ hk; rw [vanish hk, zero_smul]
  · simp


end Fourier

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
