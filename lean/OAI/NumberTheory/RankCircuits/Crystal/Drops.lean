module
public import OAI.NumberTheory.RankCircuits.Crystal.Rain
public import OAI.NumberTheory.RankCircuits.EC.DiskInterpolation

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC

namespace Rain
variable {E : Env} {J : Job E} (r : Rain J)
local notation "ρ" => E.rho r.w
local notation "v" => r.w.v
local notation "ε" => r.w.v r.s


abbrev wet : Set Pt := {P | ρ P < ε ^ 8}

def Deep (P : Pt) : Prop := ρ P ≤ ε ^ 16

lemma deep_zero : r.Deep 0 := by mist only unfold [Deep]
lemma wet_zero : 0 ∈ r.wet := by show (_ : ℝ) < _; mist only [r.small]

variable {P Q : Pt}

lemma in_disk (h : P ∈ r.wet) : ρ P < 1 := by
  change (_ : ℝ) < _ at h
  mist only [r.small,h]

variable {r} in
lemma Deep.wet (h : r.Deep P) : P ∈ r.wet := by
  show (_ : ℝ) < _
  mist only [h,r.small] unfold [Deep]

structure Drop (f : Pt → ℂ) : Prop where
  ell : E.T.Ell r.wet f
  bd : ∀ t ∈ r.wet, v (f t) ≤ 1

structure Tap (L : Pt → ℂ) : Prop where
  ell : E.T.Ell r.wet L
  eq : ∀ t ∈ r.wet, v (L t) = ρ t / ε ^ 8

variable {r} {f L : Pt → ℂ}

lemma Tap.drop (h : r.Tap L) : r.Drop L := by
  refine ⟨h.ell, fun t ht => ?_⟩
  change (_ : ℝ) < _ at ht
  mist only [ht,h.eq t ht]

lemma Tap.small (h : r.Tap L) (k : r.Deep P) : v (L P) ≤ ε ^ 8 := by
  mist only [k,r.small,h.eq P k.wet] unfold [Deep]

lemma Tap.interp (h : r.Tap L) (hf : r.Drop f) (n : ℕ) :
    ∃ c : ℕ → ℂ, (∀ i < n, r.p.B 0 (c i)) ∧
      ∀ P, r.Deep P →
        r.p.Same n (f P) (∑ i ∈ Finset.range n, c i * L P ^ i) := by
  obtain ⟨c,hc,he⟩ := E.ell_interp _ r.slack (r:=ε^8)
    (by mist only [r.small]) (by mist only [r.small])
    ((E.T.ell_const (r.s ^ 8)).mul h.ell)
    (fun P hp => by mist only [h.eq P hp,r.small]) hf.ell hf.bd n
  refine ⟨fun i => c i * (r.s^8)^i, fun i hi => ?_, fun P hp => ?_⟩
  · rw [Fog.ble]
    change v _ ≤ 1
    rw [map_mul,map_pow,map_pow]
    exact (le_div_iff₀ (by have := r.small.1; positivity)).mp (hc i hi)
  · specialize he P hp.wet
    simp_rw [mul_assoc (c _),←mul_pow]
    rw [Fog.Same,Fog.B,Fog.r,zpow_natCast]
    rw [one_mul] at he
    exact he.trans (pow_le_pow_left₀ (by mist only)
      (show ρ P / ε^8 ≤ ε by mist only [hp,r.small] unfold [Deep]) _)

variable {X : Type*} {S : Series r.p X ℕ} {e : X → Pt} {n d : ℕ}

open Series Finset

theorem Tap.at_drop (h : r.Tap L) (hf : r.Drop f)
    (deep : ∀ x, r.Deep (e x))
    (hl : (S.soft n).At d (fun x => L (e x))) :
    (S.soft n).At (n*d) (fun x => f (e x)) := by
  obtain ⟨c,hc,he⟩ := h.interp hf n
  refine (at_sum (s:=range n) (fun i hi =>
    (((hl.pow i).smul (hc i (mem_range.mp hi))).inflate
      (Nat.mul_le_mul_right d (mem_range.mp hi).le)))).near fun x => ?_
  simpa [smul_eq_mul] using he _ (deep x)

theorem Tap.fr_scaled (h : r.Tap L) (hf : r.Drop f)
    (deep : ∀ x, r.Deep (e x)) {k : ℕ}
    (hl : (S.soft (k*n+n)).Fr d (fun x => r.s^k * L (e x))) :
    (S.soft (k*n+n)).Fr (n*d) (fun x => r.s^(k*n) * f (e x)) := by
  obtain ⟨c,hc,he⟩ := h.interp hf n
  obtain ⟨b,hb⟩ := hl
  change Series.Pack _ _ _ _ at hb
  let g (i : ℕ) (x) := r.s^(k*n) * (c i * L (e x) ^ i)
  suffices (S.soft (k*n+n)).Pack (n*d) (b^n) (∑ i ∈ range n, g i) by
    refine this.solo.near fun x => ?_
    rw [Finset.sum_apply]
    unfold g
    rw [←mul_sum,Fog.Same,←mul_sub]
    exact ((r.p.ts.pow (k*n)).down.mul (he _ (deep x))).mono (by simp)
  refine ⟨(hb.pow n).1,(hb.pow n).2.1,?_⟩
  rw [Finset.mul_sum]
  refine at_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi'.le
  rw [show g i = (r.s ^ (k*j)*c i) • ((fun x => r.s^k * L (e x))^i) by
    funext x; unfold g; simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
    rw [hj,mul_add,pow_add,mul_pow,←pow_mul]
    ac_rfl]
  exact ((hb.pow_of_le hi'.le).smul
    (((r.p.ts.down.mono (by decide)).pow₀ _).lmul (hc i hi'))).2.2

theorem Tap.fr (h : r.Tap L) (hf : r.Drop f)
    (deep : ∀ x, r.Deep (e x))
    (hl : (S.soft n).Fr d (fun x => L (e x))) :
    (S.soft n).Fr (n*d) (fun x => f (e x)) := by
  simpa using h.fr_scaled (S:=S) (d:=d) (n:=n) (k:=0) hf deep (by simpa)

end Rain
end OAI.NumberTheory.RankCircuits.Crystal
