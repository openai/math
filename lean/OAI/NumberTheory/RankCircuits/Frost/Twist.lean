module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import OAI.NumberTheory.RankCircuits.Frost.Spin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frost

open DeskTheory
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {S : Scene}
variable {P : Setup K S} {α β A B : Type}

open Real Square NumberField Module
variable {L : Type}

local notation "D" => (finrank ℚ K : ℝ)
local notation "C" => (D * Nat.card L)
local notation "ΣK" => Gal(K/ℚ)



abbrev Fork (K L : Type) [Field K] [NumberField K] := Gal(K/ℚ) → Matrix L L K

def Denomu (a : Fork K L) (d : ℕ) :=
  0 < d ∧ ∀ σ, Integral ((d : K) • a σ)

lemma one_denom (a : Fork K L) (h : ∀ σ, Integral (a σ)) : Denomu a 1 :=
  ⟨one_pos, fun σ => by simpa using h σ⟩

variable [Fintype L]

lemma exists_denomu (a : Fork K L) : ∃ d, Denomu a d := by
  obtain ⟨t,tn,h⟩ := exists_recast (fun i : ΣK × L × L => a i.1 i.2.1 i.2.2)
  let d := Ideal.absNorm (Ideal.span {t})
  obtain ⟨v,hv⟩ : t ∣ (d : 𝓞 K) := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem _)
  refine ⟨d, Nat.pos_of_ne_zero ?_, ?_⟩
  · exact mt (Ideal.absNorm_eq_zero_iff.trans Ideal.span_singleton_eq_bot).mp tn
  intro σ i j
  convert (show IsIntegral ℤ ((v * recast t (a σ i j) : 𝓞 K) : K) from
    (v * recast t (a σ i j)).property) using 1
  have hd : (d : K) = (t:K)*v := by exact_mod_cast hv
  change (d : K) * a σ i j = (v : K) * (recast t (a σ i j) : K)
  rw [show (recast t (a σ i j) : K) = (t : K)*a σ i j from h (σ,i,j),hd]
  ring

def twist (a : Fork K L) (d : ℕ) (σ : ΣK) (p : Rod K L × Rod K L) : Rod K L :=
  d • p.2 - Track.act ((d : K) • a σ) p.1

variable {a : Fork K L} {d : ℕ}

lemma twist_K (hd : Denomu a d) (σ : ΣK) (p) (i) :
    (twist a d σ p i : K) = d * maskMap a p σ i := by
  change ((d • p.2 i - _ : 𝓞 K) : K) =
    d * ((p.2 i : K) - (a σ).mulVec (fun j => p.1 j) i)
  have act := congrFun (Track.coe_act (hd.2 σ) p.1) i
  rw [Matrix.smul_mulVec] at act
  rw [mul_sub,nsmul_eq_mul]
  exact congrArg (fun t : K => (d:K)*(p.2 i:K) - t) act

variable {s : Stamp} {n : ℕ} {f : α → Rod K L × Rod K L}

lemma twist_tag [PrismAPI] [IsGalois ℚ K]
    (hd : Denomu a d) (x : Desk P α) :
    (dyeMask P n s a).check x f ↔
      ∀ σ i, x.Tagged (entry n s σ) (fun t => twist a d σ (f t) i) := by
  refine forall_congr' fun σ => forall_congr' fun i => ?_
  apply (hue P n s σ).pass_iff (d := (d : 𝓞 K))
  exact ⟨Nat.cast_ne_zero.mpr hd.1.ne', fun _ => twist_K hd _ _ _⟩

def flare (k : Kit K) (a : Fork K L) (d : ℕ) (g u v : ℝ) :=
  max (u + ⨆ σ, rowHt ((d:K) • a σ)) (v + log d) + 2*k.surcharge + g+10

variable {k : Kit K} {g u v : ℝ}

omit [Fintype L] in
lemma flare_v (hd : Denomu a d) :
    v + g + 10 ≤ flare k a d g u v := by
  have h := log_nonneg (show (1 : ℝ) ≤ d by exact_mod_cast hd.1)
  unfold flare
  linarith [k.surcharge_nonneg,
    le_max_right (u + ⨆ σ, rowHt ((d:K) • a σ)) (v + log d)]

omit [Fintype L] in
lemma flare_one :
    flare k a 1 g u v =
      max (u + ⨆ σ, rowHt (a σ)) v + 2*k.surcharge + g+10 := by
  simp [flare]

lemma twist_size (hd : Denomu a d) {p : Rod K L × Rod K L} (hp : Bounds k u v p)
    (σ : ΣK) :
    Fits k (flare k a d g u v - g - 4) (twist a d σ p) := by
  let H (σ : ΣK) := rowHt ((d:K) • a σ)
  have hs : H σ ≤ ⨆ σ, H σ := le_ciSup (Set.finite_range H).bddAbove σ
  intro i
  rw [twist, map_sub, map_nsmul, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul]
  push_cast
  apply (abs_sub ..).trans
  let q := max (u + ⨆ σ, H σ) (v + log d) + 2*k.surcharge
  rw [show flare k a d g u v - g - 4 = q + 6 by unfold flare q H; ring,exp_add]
  refine le_trans (b := exp q + exp q) (add_le_add ?_ ?_) ?_
  · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ ≤ d * exp v := mul_le_mul_of_nonneg_left (hp.2 i) (Nat.cast_nonneg _)
      _ = exp (v + log d) := by rw [exp_add,exp_log (Nat.cast_pos.mpr hd.1), mul_comm]
      _ ≤ exp q := exp_le_exp.mpr
        ((le_max_right _ _).trans (le_add_of_nonneg_right (by linarith [k.surcharge_nonneg])))
  · exact (k.size_act (hd.2 σ) hp.1 i).trans (exp_le_exp.mpr
      (add_le_add ((add_le_add le_rfl hs).trans (le_max_left ..)) le_rfl))
  · nlinarith [add_one_le_exp 6,exp_pos q]

end OAI.NumberTheory.RankCircuits.Frost
