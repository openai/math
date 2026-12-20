module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Globe

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto North
open Nat (Primes)

open UpperHalfPlane FieldChart
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open scoped LaurentSeries Manifold

/-- Fixed under q-coefficient Galois action over K. -/
def OverField {p : Primes} (K : Subfield ℂ) (w : V p) : Prop :=
  ∀ σ : Gal(ℂ/ℚ), (∀ c ∈ K, σ c = c) → Duo.diag cyclHat (resC σ) • w = w

/-- Analytic nth root, with its series. -/
structure GlowRoot (N : ℕ) [NeZero N] (n : ℕ) (x : X)
    (s : ℂ⸨X⸩) (F : ℍ → ℂ) : Prop where
  holo : MDiff F
  root : F ^ n = face x
  reads : Reads N x (s ^ n)
  sum (τ : ℍ) : s.HasSumAt (q N τ) (F τ)
  skew (γ : SG) (hγ : γ ∈ CongruenceSubgroup.Gamma N)
      (h : γ 0 1 = 0) (τ : ℍ) : F (γ • τ) = F τ

class Candles : Prop extends Globe, Passive where
  rep {p : Primes} {K : Subfield ℂ} {w : V p} {N k : ℕ}
     (hN : 3 ≤ N)
     (hw : At N w) (hk : (p.val ^ k : ℕ) • w = 0) (h : OverField K w) :
    ∃ x, Rep (p.val ^ k) w x ∧ Horiz (full N) (p.val ^ k) x ∧
      x ∈ based K ∧ Light x ∧ shine x = 1
  root {N} [NeZero N] (hN : 3 ≤ N) {n} (hn : n ≠ 0) {x}
     (hx : Horiz (full N) n x) (hl : Light x) :
    ∃ s F, GlowRoot N n x s F
  wick {K} (hK : HasRoots K 3) :
    ∃ x, Light x ∧ x ∈ fiber 3 K ∧ x ≠ 0 ∧ far x < 1

variable {p : Primes} {w : V p} {K : Subfield ℂ} {N : ℕ} [Candles]

lemma OverField.rep_prime (h : OverField K w)
    (hN : 3 ≤ N) (hw : At N w) (hk : p.val • w = 0) :
    ∃ x, Rep p.val w x ∧ Horiz (full N) p.val x ∧
      x ∈ based K ∧ Light x ∧ shine x = 1 := by
  simpa only [pow_one] using Candles.rep (k := 1) hN hw (by rwa [pow_one]) h

lemma OverField.rep_fiber (h : OverField K w)
    (hN : 3 ≤ N) (hK : HasRoots K N)
    (hw : At N w) {k : ℕ} (hk : (p.val ^ k : ℕ) • w = 0) :
    ∃ x, Rep (p.val ^ k) w x ∧ Horiz (fiber N K) (p.val ^ k) x := by
  obtain ⟨x,hx,hx',hk',-⟩ := Candles.rep hN hw hk h
  exact ⟨x,hx,hx'.to_fiber hN hK hk'⟩

end OAI.NumberTheory.RankCircuits.XL.Analytic
