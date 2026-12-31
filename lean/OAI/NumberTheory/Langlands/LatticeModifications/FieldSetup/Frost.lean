module

public import OAI.NumberTheory.Langlands.LatticeModifications.StringStep
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajResidue

/-!
# Through-depth denominators
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Fr Coil

variable {p : Nat.Primes}

local notation "B" => Tag.z (pTag p)

private lemma pow_down {x : FrameC p} {d : ℝ} (hx : x ∈ ideal p d) (n : ℕ) (hn : 0 < n) :
    x ^ n ∈ ideal p (n*d) := by
  induction n,hn using Nat.le_induction with
  | base => simpa
  | succ n _ ih =>
    rw [pow_succ, Nat.cast_succ,add_mul, one_mul,ideal,add_div]
    exact Witt.Frame.mul_mem_ideal ih hx

lemma cool {z : (FrameC p)ˣ} {d t : ℝ} (hz : z.val - p.val ∈ ideal p d)
    (hi : IsInt t z.val)
    {n : ℕ} (hn : 0 < n) (ht : t ≤ n * d) :
    IsInt t (B ^ n / z).val := by
  let x := (p.val : FrameC p) - z.val
  have hxi : IsInt t x := (isInt_natCast _).sub hi
  have hx : x ∈ ideal p d := by rw [show x = -(z.val - p.val) from (neg_sub ..).symm]; exact neg_mem hz
  have h (m : ℕ) :
      IsInt t (((p.val : FrameC p)^m - x^m) * (z⁻¹).val) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ, show (p.val : FrameC p)^m * p.val - x^m * x =
        ((p.val : FrameC p)^m - x^m)*p.val + x^m*z.val from by dsimp [x]; ring,
        add_mul,mul_right_comm _ (p.val : FrameC p),mul_assoc _ z.val, ← Units.val_mul,
        mul_inv_cancel,Units.val_one,mul_one]
      exact (ih.mul (isInt_natCast _)).add (hxi.pow _)
  have hh := h n
  rw [sub_mul] at hh
  rw [div_eq_mul_inv, Units.val_mul,Units.val_pow_eq_pow_val,pTag_val]
  simpa using hh.add (isInt_of_mem ((ideal p t).mul_mem_right (z⁻¹).val (ideal_anti ht (pow_down hx n hn))))

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {n m k : ℕ} {d t : ℝ}

lemma cold_mono {x y : Fr p ι} (h : Duo d (B^n) x y) (hle : n ≤ m) :
    Duo d (B^m) x y := by
  apply h.more
  rw [div_eq_mul_inv,← pow_sub _ hle, Units.val_pow_eq_pow_val,pTag_val]
  exact (isInt_natCast _).pow _

namespace Scope.Plate

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {a : S.QuakeShape} {s : Bool} {X : l.Plate a s}

local notation "N" => Fintype.card S.Leg

lemma clear_iff :
    X.Clear n t ↔ ∀ e, Duo t (B^n) (X.vertex (Fin.last _) e) 1 := by
  rw [Clear]
  apply forall_congr'
  intro e
  rw [Duo, scale_subAt, scale_subAt, Units.val_pow_eq_pow_val,pTag_val,
    ← Nat.cast_pow,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,inv_one,one_mul,mul_one]

lemma Clear.mono (h : X.Clear n t) (hle : n ≤ m) : X.Clear m t :=
  clear_iff.mpr fun e => cold_mono (clear_iff.mp h e) hle

lemma Realized.cold (hx : X.Realized) (hs : X.Shallow d)
    (hm : 0 < m) (ht : t ≤ m*d)
    (i : (a.profile s).Vertex) (e) :
    Duo t (B^(N*m)) (X.vertex 0 e) (X.vertex i e) := by
  have hi : i.val ≤ N := by
    rw [← Fintype.card_congr (a.arr s).legEquiv, Fintype.card_fin]
    exact Nat.le_of_lt_succ i.isLt
  apply cold_mono _ (Nat.mul_le_mul_right m hi)
  clear hi
  induction i using Fin.induction
  · rw [Fin.val_zero, zero_mul, pow_zero,duo_one]
    exact .refl _
  · rename_i i ih
    rw [Fin.val_succ,add_mul,one_mul,pow_add]
    exact ih.trans ((hx.leg_duo i t e).more (cool (hs _) ((hx.shellac _).whole _) hm ht))

lemma Realized.close_out (hx : X.Realized) (hs : X.Shallow d)
    (hm : 0 < m) (ht : t * p.val ≤ m*d) (h : X.Clear n t)
    (i : (a.profile s).Vertex) (e) :
    Duo (t*p.val) (B^(n + N*m)) (X.vertex i e) 1 := by
  have hh := duo_twist (clear_iff.mp h (l.perm.symm e)) 1
  rw [zpow_one,map_pow,ft_pTag,map_one,mul_comm _ t] at hh
  rw [add_comm,pow_add]
  exact (hx.cold hs hm ht i e).symm.trans (hh.both (hx.start _ _).symm (.refl _))

lemma Realized.renew (hx : X.Realized) (hs : X.Shallow d)
    (hm : 0 < m) (ht : 0 < t) (hle : t * (p.val : ℝ)^k ≤ m*d) (h : X.Clear n t) :
    X.Clear (n + k*(N*m)) (t * (p.val : ℝ)^k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    specialize ih (le_trans (by gcongr; exact_mod_cast p.property.one_lt.le;omega) hle)
    rw [pow_succ, ← mul_assoc t] at hle ⊢
    rw [Nat.succ_mul, ← add_assoc]
    exact clear_iff.mpr (hx.close_out hs hm hle ih _)


lemma uniform_cold (p : Nat.Primes) {l : S.Scope p} {d : ℝ} (hd : 0 < d)
    (n : ℕ) (H : ℝ) :
    ∃ r : ℕ, ∀ {a s} {X : l.Plate a s}, X.Realized → X.Shallow d → X.Clear n d →
      ∀ i e, Duo H ((pTag p).z ^ r) (X.vertex i e) 1 := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (H/d)
    (show (1:ℝ)<p.val from by exact_mod_cast p.property.one_lt)
  let m := p.val ^ (k+1)
  have hm : 0 < m := pow_pos p.property.pos _
  have Hle : H ≤ d * (p.val : ℝ)^k := by
    rw [mul_comm]; exact ((div_lt_iff₀ hd).mp hk).le
  have he : d * (p.val:ℝ)^k * p.val = m*d := by simp [m,pow_succ];ring
  have le : d * (p.val:ℝ)^k ≤ _ :=
    le_mul_of_one_le_right (by positivity) (by exact_mod_cast p.property.one_lt.le : (1:ℝ) ≤ p.val)
  exact ⟨_, fun hx hs hc i e =>
    (hx.close_out hs hm he.le (hx.renew hs hm hd (le.trans_eq he) hc) i e).mono
      (Hle.trans le)⟩

end Scope.Plate
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
