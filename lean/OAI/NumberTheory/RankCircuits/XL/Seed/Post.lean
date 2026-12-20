module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Soft
public import OAI.NumberTheory.RankCircuits.XL.North.Neck

import OAI.NumberTheory.RankCircuits.XL.North.Spot

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North Filter
variable {K : Type} [Field K] [NumberField K]

lemma bridge_ok : NFBridge := Neck.bridge

def post (p : Nat.Primes) (a : Emb K) : V K := Neck.label p a

lemma post_spec (p : Nat.Primes) : IsPlaceMap p (post (K := K) p) := Neck.places p

@[simp] lemma post_p (p : Nat.Primes) (a : Emb K) : (post p a).p = p :=
  (post_spec p).prime _

lemma post_loc (p : Nat.Primes) (g : GLoc p) (a : Emb K) :
    post p (loc p g • a) = post p a :=
  (((post_spec p).fiber ..).mpr ⟨g,rfl⟩).symm

variable {p : Nat.Primes} {S : Finset Nat.Primes}

lemma send {v : V K} (h : v.p = p) : ∃ a, post p a = v :=
  Set.nonempty_of_ncard_ne_zero (s := {a | post p a = v})
    (by rw [(post_spec p).count _ h]; exact mul_ne_zero v.e_pos.ne' v.f_pos.ne')

def V.digit (v : V K) : ℝ := (v.p.val : ℝ) ^ (-(v.e:ℝ)⁻¹)

lemma V.digit_pos (v : V K) : 0 < v.digit :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr v.p.prop.pos) _

lemma V.digit_lt (v : V K) : v.digit < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg
    (Nat.one_lt_cast.mpr v.p.prop.one_lt)
    (neg_neg_of_pos (inv_pos_of_pos (Nat.cast_pos.mpr v.e_pos)))

lemma V.digit_e (v : V K) : v.digit ^ v.e = (v.p.val : ℝ)⁻¹ := by
  rw [V.digit, ← Real.rpow_mul_natCast (by positivity), neg_mul,
    inv_mul_cancel₀ (Nat.cast_pos.mpr v.e_pos : (0:ℝ) < _).ne', Real.rpow_neg_one]

lemma V.digit_anti (v : V K) : StrictAnti (fun z : ℤ ↦ v.digit ^ z) :=
  zpow_right_strictAnti₀ v.digit_pos v.digit_lt

lemma post_norm (p : Nat.Primes) (a : Emb K) {x} (hx : x ≠ 0) :
    ‖via p (a x)‖ = (post p a).digit ^ (post p a).ord x := by
  apply (pow_left_inj₀ (norm_nonneg _) (zpow_nonneg (post p a).digit_pos.le _)
    (post p a).e_pos.ne').mp
  rw [(post_spec p).norm_pow _ _ hx, ← zpow_natCast _ (post p a).e,
    ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, V.digit_e, post_p, inv_zpow, zpow_neg]

lemma post_halo (p : Nat.Primes) (a : Emb K) (n) (x) :
    (post p a).Halo n x ↔ ‖via p (a x)‖ ≤ (post p a).digit ^ n := by
  by_cases hx : x = 0
  · simpa [hx] using zpow_nonneg (post p a).digit_pos.le n
  · rw [post_norm _ _ hx]
    simpa [V.Halo,V.ord,hx] using ((post p a).digit_anti.le_iff_ge
      (a := (post p a).ord x) (b := n)).symm

lemma post_unit (p : Nat.Primes) (a : Emb K) {x} (hx : x ≠ 0) :
    divisor x (post p a) = 0 ↔ ‖via p (a x)‖ = 1 := by
  rw [post_norm _ _ hx, ← zpow_zero (post p a).digit]
  exact (post p a).digit_anti.injective.eq_iff.symm

lemma calm_away {x : K} (hx : x ≠ 0) :
    Calm S x ↔ Away (over K S) (divisor x) := by
  constructor
  · intro h v hv
    obtain ⟨a,e⟩ := send (v := v) rfl
    rw [← e]
    exact (post_unit _ _ hx).mpr (h (mem_over.mp hv) a)
  · exact fun h p hp a ↦ (post_unit p a hx).mp (h _ (by simpa))

lemma V.digit_tendsto (v : V K) :
    Tendsto (fun n : ℕ ↦ v.digit ^ ((n : ℤ)+1)) atTop (nhds 0) := by
  simpa [zpow_add₀ v.digit_pos.ne'] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one v.digit_pos.le v.digit_lt).mul_const v.digit

lemma soft_of_near (K : Type) [Field K] [NumberField K] (S : Finset Nat.Primes)
    {r : ℝ} (hr : 0 < r) :
    ∃ n, ∀ x : K, Near (deep (over K S) n) x → Soft S r (x-1) := by
  obtain ⟨n,hn⟩ := (eventually_all_finset (over K S)).mpr (fun v _ ↦
    v.digit_tendsto.eventually (ge_mem_nhds hr)) |>.exists
  refine ⟨n,fun x h p hp a ↦ ?_⟩
  have hv : post p a ∈ over K S := by simpa
  have := h (post p a) (by rwa [deep_bad])
  rw [post_halo,deep_apply,ite_eq_left hv] at this
  exact this.trans (hn _ hv)

lemma near_of_soft {F : D K} (h : F.bad ⊆ over K S) :
    ∃ r > 0, ∀ x : K, Soft S r (x-1) → Near F x := by
  have low : ∀ᶠ r in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ v ∈ F.bad, r ≤ v.digit ^ F v :=
    (eventually_all_finset _).mpr fun v _ ↦ mem_nhdsWithin_of_mem_nhds
      (ge_mem_nhds (zpow_pos v.digit_pos _))
  obtain ⟨r,b,p⟩ := (low.and self_mem_nhdsWithin).exists
  refine ⟨r,p,fun x hx v hv ↦ ?_⟩
  obtain ⟨a,e⟩ := send (v := v) rfl
  rw [← e,post_halo,e]
  exact (hx (mem_over.mp (h hv)) a).trans (b v hv)
