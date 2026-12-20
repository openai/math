module
public import OAI.NumberTheory.RankCircuits.XL.North.Steer
public import OAI.NumberTheory.RankCircuits.XL.North.Eddy

/-! # Distinguished Frobenius and tame lift -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

lemma froben_frob : Froben p (frob p) := (pair_spec p).froben
lemma tau_mem : tau p ∈ inertia p := (pair_spec p).mem
lemma gentle_tau : Gentle (tau p) := (pair_spec p).period
lemma frob_mul_tau : frob p * tau p = tau p ^ (p : ℕ) * frob p := (pair_spec p).comm

lemma tau_root {n : ℕ} (hn : ¬(p : ℕ) ∣ n) {x : QL p} (hx : x^n = (p : ℕ)) :
    tau p x = via p (zeta n) * x := (pair_spec p).root n hn x hx

lemma tame_tau {n : ℕ} (hn : ¬(p : ℕ) ∣ n) : tame p n (tau p) = 1 := by
  obtain ⟨x,hx⟩ := exists_radical p (level_ne_zero hn)
  rw [tame_eq_iff (tau_mem p) hn hx, tau_root p hn hx,
    root_one (via_primitive p (level_ne_zero hn)).pow_eq_one]

lemma inertia_generates (H : Subgroup (GLoc p)) (hc : IsClosed (H : Set (GLoc p)))
    (hw : wild p ≤ H) (ht : tau p ∈ H) : inertia p ≤ H :=
  generates_tide (tau_mem p) (fun _ hn => tame_tau p hn) H hc hw ht

lemma gloc_generates (H : Subgroup (GLoc p)) (hc : IsClosed (H : Set (GLoc p)))
    (hw : wild p ≤ H) (ht : tau p ∈ H) (hf : frob p ∈ H) : H = ⊤ :=
  (froben_frob p).generates H hc (inertia_generates p H hc hw ht) hf

lemma small_frob (x : QL p) : small p (frob p x) = small p x ^ (p : ℕ) :=
  (froben_frob p).small_action x

lemma cycl_frob {p q : Nat.Primes} (hne : p ≠ q) :
    (cycl p (loc q (frob q)) : ℤ_[p]) = (q : ℕ) := (froben_frob q).cycl_action hne

lemma cycl₁_frob {p q : Nat.Primes} (hne : p ≠ q) :
    (cycl₁ p (loc q (frob q)) : ZMod p) = (q : ℕ) := by
  rw [cycl₁_val, cycl_frob hne, map_natCast]

lemma cycl₁_tau :
    algebraMap (ZMod p) (kL p) (cycl₁ p (loc p (tau p)) : ZMod p) =
      small p (via p (zeta ((p : ℕ)-1))) := by
  have hn : ¬(p : ℕ) ∣ (p : ℕ)-1 := by simpa using tame_degree p (d := 1) one_pos
  rw [cycl₁_inertia p (tau_mem p), tame_tau p hn, root_one (primitive_small_zeta hn).pow_eq_one]

lemma primitive_cycl₁_tau :
    IsPrimitiveRoot (cycl₁ p (loc p (tau p)) : ZMod p) ((p : ℕ)-1) := by
  refine IsPrimitiveRoot.of_map_of_injective ?_ (algebraMap (ZMod p) (kL p)).injective
  rw [cycl₁_tau]
  exact primitive_small_zeta (by simpa using tame_degree p (d := 1) one_pos)

lemma cycl₁_tau_level_two :
    algebraMap (ZMod p) (kL p) (cycl₁ p (loc p (tau p)) : ZMod p) =
      small p (via p (zeta ((p : ℕ)^2-1))) ^ ((p : ℕ)+1) := by
  have he := Nat.sq_sub_sq (p : ℕ) 1
  rw [one_pow] at he
  rw [cycl₁_tau, ← small_pow, ← map_pow, he, zeta_pow (Nat.succ_ne_zero _)]

lemma hue_tau {n : ℕ} (hn : ¬(p : ℕ) ∣ n) {m : ℤ} {x : QL p}
    (hx : ‖x‖^n = ‖((p : ℕ) : QL p)‖ ^ m) :
    hue p (tau p) x = small p (via p (zeta n)) ^ m := by
  rw [hue_formula (tau_mem p) hn hx, tame_tau p hn, root_one (primitive_small_zeta hn).pow_eq_one]
