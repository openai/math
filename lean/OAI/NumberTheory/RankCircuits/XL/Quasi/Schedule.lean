module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Slots

/-!
# Asymptotic parameters for capacity

At scale H:

* paid inputs (including anchors) of price ≤ H,
* cube side H^20, coefficient box of H^20 bits,
* monomial price ≤ H^22 (use a sharper expression d of degree 21),
* p-adic precision 1 + H^23 (also dominates bit budget),
* sampling cost ~H^69 coordinates, total ~H^92 bits against H^100,
* q-order H^2400, enough to invoke a multiplicity bound at H^24.

Only eventual, all implicit constants may depend on gauge.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


namespace Gauge

open Filter

private def Deg (f : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ C : ℕ, ∀ᶠ n in atTop, f n ≤ C * n^d

namespace Deg

variable {d e : ℕ} {f g : ℕ → ℕ}

private lemma mono (h : Deg f d) (hle : d ≤ e) : Deg f e := by
  obtain ⟨C,k⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [k,eventually_ge_atTop 1] with n a b using a.trans (by gcongr)

private lemma add (h : Deg f d) (k : Deg g e) : Deg (fun n => f n + g n) (max d e) := by
  obtain ⟨C,s⟩ := h.mono (le_max_left d e)
  obtain ⟨D,t⟩ := k.mono (le_max_right d e)
  exact ⟨C+D, (s.and t).mono fun n hn => (Nat.add_le_add hn.1 hn.2).trans_eq (add_mul ..).symm⟩

private lemma mul (h : Deg f d) (k : Deg g e) : Deg (fun n => f n * g n) (d+e) := by
  obtain ⟨C,s⟩ := h
  obtain ⟨D,t⟩ := k
  exact ⟨C*D, (s.and t).mono fun n hn => (Nat.mul_le_mul hn.1 hn.2).trans_eq
    (by rw [mul_mul_mul_comm, pow_add])⟩

private lemma pow (h : Deg f d) (e : ℕ) : Deg (fun n => f n ^ e) (d*e) := by
  obtain ⟨C,s⟩ := h
  exact ⟨C^e, s.mono fun n hn => (Nat.pow_le_pow_left hn e).trans_eq (by rw [mul_pow,pow_mul])⟩

private lemma c (a : ℕ) : Deg (fun _ => a) 0 := ⟨a, by simp⟩

private lemma x : Deg (fun n => n) 1 := ⟨1, by simp⟩

private lemma lt (h : Deg f d) (r : ℕ) (hr : d < r) : ∀ᶠ n in atTop, f n < n^r := by
  obtain ⟨C,s⟩ := h
  filter_upwards [s,eventually_gt_atTop C] with n hn hn'
  have p : 0 < n := by omega
  refine hn.trans_lt ((Nat.mul_lt_mul_of_pos_right hn' (pow_pos p _)).trans_le ?_)
  rw [← pow_succ']
  exact Nat.pow_le_pow_right p hr

private lemma exp (h : Deg f d) : ∀ᶠ n in atTop, f n ≤ 2^n := by
  filter_upwards [h.lt (d+1) (by omega),
    (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) (d+1) (show (1:ℝ) < 2 by norm_num)).bound
      (show (0:ℝ) < 1 by norm_num)] with n a b
  apply a.le.trans
  rw [Real.norm_of_nonneg (by positivity),one_mul,Real.norm_of_nonneg (by positivity)] at b
  exact_mod_cast b

end Deg

def side (h : ℕ) := h^20

def tab (h : ℕ) := 4 * ((h+1)*side h + 1)

def cutoff (h : ℕ) := h^100

def boost (h : ℕ) := h^24

def testTo (h : ℕ) := cutoff (boost h)

structure Fits (g : Gauge) (h : ℕ) : Prop where
  small : (side h)^4 * (2^(side h) * (testTo h+2)^(tab h) * g.u (tab h) ^ (tab h)) < 2^(h^23)
  many : (h^23+1) * g.seats (tab h) (h^23) < side h * (side h)^4
  bits : (side h)^4 ≤ 2^h
  cost : tab h + side h + h < boost h
  mult : (tab h + 1)^2 < cutoff h
  room : (tab h + 1)^2 + side h * cutoff (h+1) < testTo h

open Deg CongruenceSubgroup

lemma fits (g : Gauge) : ∀ᶠ h in atTop, g.Fits h := by
  have s : Deg side 20 := x.pow 20
  have t : Deg tab 21 := (c 4).mul (((x.add (c 1)).mul s).add (c 1))
  have test : Deg testTo 2400 := (x.pow 24).pow 100
  have seats : Deg (fun h => g.seats (tab h) (h^23)) 69 :=
    (c _).mul ((((c g.C).mul (t.add (x.pow 23))).add (c 1)).pow 3)
  have u : Deg (fun h => g.u (tab h)) 21 := (c 1).add ((c g.D).mul t)
  have m := (t.add (c 1)).pow 2
  filter_upwards [(s.pow 4).exp, (test.add (c 2)).exp, u.exp,
    (x.add ((s.add (x.mul t)).add (x.mul t))).lt 23 (by decide),
    (((x.pow 23).add (c 1)).mul seats).lt 100 (by decide),
    ((t.add s).add x).lt 24 (by decide),
    m.lt 100 (by decide),
    (m.add (s.mul ((x.add (c 1)).pow 100))).lt (24*100) (by decide)]
    with h hb he hu hl hn hc hm hr
  refine ⟨?_, ?_, hb, hc, hm, ?_⟩
  · refine lt_of_le_of_lt ?_ (Nat.pow_lt_pow_right (by decide : 1 < 2) hl)
    rw [pow_add,pow_add,pow_add,pow_mul]
    gcongr
  · rw [side, ← pow_mul, ← pow_add]
    exact hn
  · rw [pow_mul] at hr
    exact hr

end Gauge
end OAI.NumberTheory.RankCircuits.XL.Quasi
