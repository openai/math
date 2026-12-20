module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Serre
public import OAI.NumberTheory.RankCircuits.XL.Quasi.Jet
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Vertical differentiation on Fourier series

A derivation of the fraction field which kills holomorphic modular forms (any
congruence level) and sends E₂ to 1. Interpolate γ·z along a path of
constant-denominator elements, using matrices with two integer parameters.
-/

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open UpperHalfPlane hiding I
open CongruenceSubgroup Complex ModularForm
open scoped MatrixGroups Real Manifold Topology

open OAI.NumberTheory.Transcendence.Exponential.ME.Modular

def QField := FractionRing (PowerSeries ℂ)
instance : Field QField := inferInstanceAs (Field (FractionRing (PowerSeries ℂ)))
noncomputable def incl : PowerSeries ℂ →+* QField := algebraMap _ (FractionRing (PowerSeries ℂ))
lemma incl_injective : Function.Injective incl :=
  IsFractionRing.injective _ (FractionRing (PowerSeries ℂ))

structure Vertical (δ : Derivation ℤ QField QField) : Prop where
  vanish : ∀ {N w : ℕ} {s}, 0 < N → s ∈ hol N w → δ (incl s) = 0
  rise : δ (incl e2) = 1

namespace Vertical
open Polynomial
open Matrix in
private def route (a b : ℤ) : SL(2,ℤ) :=
  ⟨!![1, b; a, 1 + a*b], by simp [det_fin_two]; ring⟩

private lemma route_mem (N : ℕ) (a b : ℤ) (ha : (N:ℤ) ∣ a) (hb : (N:ℤ) ∣ b) :
    route a b ∈ Γ(N) := by
  rw [Gamma_mem]
  simp [route, (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hb]

private def factor : ℂ := 12 * (2*π*I)⁻¹

private def Interp (f g : ℍ → ℂ) : Prop :=
  ∃ N : ℤ, N ≠ 0 ∧ ∀ z, ∃ P : ℂ[X],
    P.eval 0 = f z ∧ (derivative P).eval 0 = factor * g z ∧
    ∀ a : ℤ, N ∣ a → ∃ Q : ℂ[X], Q.eval (-(z:ℂ)) = P.eval (a:ℂ) ∧
      ∀ b : ℤ, N ∣ b → Q.eval (b:ℂ) = f (route a b • z)

private lemma interp_const (c : ℂ) : Interp (fun _ => c) 0 :=
  ⟨1, one_ne_zero, fun _ => ⟨C c, by simp, by simp,
    fun _ _ => ⟨C c, by simp, fun _ _ => by simp⟩⟩⟩

variable {f g h k : ℍ → ℂ}

private lemma Interp.neg (hf : Interp f g) : Interp (-f) (-g) := by
  obtain ⟨N,n,r⟩ := hf
  refine ⟨N,n,fun z => ?_⟩
  obtain ⟨P,p,d,t⟩ := r z
  refine ⟨-P, by simp [p], by simp [d], fun a ha => ?_⟩
  obtain ⟨Q,q,e⟩ := t a ha
  exact ⟨-Q, by simp [q], fun b hb => by simp [e b hb]⟩

private lemma Interp.add (hf : Interp f g) (hh : Interp h k) :
    Interp (f + h) (g + k) := by
  obtain ⟨N,n,r⟩ := hf
  obtain ⟨M,m,s⟩ := hh
  have l := dvd_mul_right N M
  have u := dvd_mul_left M N
  refine ⟨N*M, mul_ne_zero n m,fun z => ?_⟩
  obtain ⟨P,p,d,t⟩ := r z
  obtain ⟨P',p',d',t'⟩ := s z
  refine ⟨P + P', by simp [p,p'], ?_, fun a ha => ?_⟩
  · simp [d,d',mul_add]
  obtain ⟨Q,q,e⟩ := t a (l.trans ha)
  obtain ⟨Q',q',e'⟩ := t' a (u.trans ha)
  exact ⟨Q + Q', by simp [q,q'], fun b hb => by
    simp [e b (l.trans hb), e' b (u.trans hb)]⟩

private lemma Interp.mul (hf : Interp f g) (hh : Interp h k) :
    Interp (f * h) (f*k + g*h) := by
  obtain ⟨N,n,r⟩ := hf
  obtain ⟨M,m,s⟩ := hh
  have l := dvd_mul_right N M
  have u := dvd_mul_left M N
  refine ⟨N*M, mul_ne_zero n m,fun z => ?_⟩
  obtain ⟨P,p,d,t⟩ := r z
  obtain ⟨P',p',d',t'⟩ := s z
  refine ⟨P * P', by simp [p,p'], ?_, fun a ha => ?_⟩
  · simp [d,d',p,p',derivative_mul]; ring
  obtain ⟨Q,q,e⟩ := t a (l.trans ha)
  obtain ⟨Q',q',e'⟩ := t' a (u.trans ha)
  exact ⟨Q * Q', by simp [q,q'], fun b hb => by
    simp [e b (l.trans hb), e' b (u.trans hb)]⟩

private lemma Interp.of_zero (hg : Interp 0 g) : g = 0 := by
  obtain ⟨N,n,r⟩ := hg
  have zeros (P : ℂ[X]) (h : ∀ a : ℤ, N ∣ a → P.eval (a:ℂ) = 0) : P = 0 := by
    have inj : Function.Injective (fun a : ℤ => (↑(N*a):ℂ)) := fun _ _ e =>
      mul_left_cancel₀ n (Int.cast_injective e)
    refine eq_zero_of_infinite_isRoot P ((Set.infinite_range_of_injective inj).mono ?_)
    rintro _ ⟨a,rfl⟩
    exact h _ (dvd_mul_right ..)
  funext z
  obtain ⟨P,-,d,t⟩ := r z
  have hp : P = 0 := by
    refine zeros P (fun a ha => ?_)
    obtain ⟨Q,q,e⟩ := t a ha
    rw [← q, zeros Q e, eval_zero]
  rw [hp, map_zero, eval_zero] at d
  have hn : factor ≠ 0 := mul_ne_zero (by norm_num) (inv_ne_zero two_pi_I_ne_zero)
  exact (mul_eq_zero.mp d.symm).resolve_left hn

private def dpoly (a : ℤ) (z : ℍ) : ℂ[X] := 1 + C (a:ℂ) * (C (z:ℂ) + X)
private lemma eval_shift (a : ℤ) (z : ℍ) : (dpoly a z).eval (-(z:ℂ)) = 1 := by
  simp [dpoly]
private lemma eval_int (a b : ℤ) (z : ℍ) :
    (dpoly a z).eval (b:ℂ) = denom (route a b) z := by
  rw [denom_SL]
  simp [dpoly, route]
  ring

private lemma interp_hol {N w : ℕ} (hn : 0 < N) (f : ModularForm Γ(N) w) :
    Interp f 0 := by
  refine ⟨N, by omega, fun z => ⟨C (f z), by simp, by simp, fun a ha => ?_⟩⟩
  refine ⟨(dpoly a z)^w * C (f z), by simp [eval_shift], fun b hb => ?_⟩
  rw [eval_mul, eval_pow, eval_int, eval_C]
  have s : (⇑f ∣[(w:ℤ)] route a b) z = f z := congrFun
    (SlashInvariantForm.slash_action_eqn f _ ⟨_,route_mem _ a b ha hb,rfl⟩) z
  rw [SL_slash_apply, zpow_neg, zpow_natCast] at s
  rw [mul_comm, ← s, inv_mul_cancel_right₀ (pow_ne_zero _ (denom_ne_zero _ _))]

open EisensteinSeries

private lemma interp_e2 : Interp E2 1 := by
  refine ⟨1, one_ne_zero, fun z =>
    ⟨C (E2 z) + C factor * X, by simp, by simp, fun a _ => ?_⟩⟩
  refine ⟨(dpoly a z)^2 * C (E2 z) +
    C factor * C (a:ℂ) * dpoly a z, by simp [eval_shift], fun b _ => ?_⟩
  have h := E2_slash (route a b) z
  rw [SL_slash_apply, zpow_neg, zpow_ofNat,
    show route a b 1 0 = a by simp [route]] at h
  rw [eval_add, eval_mul, eval_pow, eval_mul, eval_mul, eval_C, eval_C, eval_C, eval_int]
  have hn := denom_ne_zero (route a b) z
  rw [← inv_mul_cancel_right₀ (pow_ne_zero 2 hn) (E2 (route a b • z)), h]
  unfold factor
  field_simp

lemma qchar : CharZero QField := by
  let c := incl.comp (algebraMap ℂ (PowerSeries ℂ))
  constructor
  intro m n h
  exact Nat.cast_injective (c.injective (by rw [map_natCast, map_natCast]; exact h))

theorem exists_vertical : ∃ δ, Vertical δ := by
  let J (s t : PowerSeries ℂ) := ∃ f g : ℍ → ℂ, Shows 1 s f ∧ Shows 1 t g ∧ Interp f g
  have z := Shows.zero 1
  have := qchar
  obtain ⟨δ,hδ⟩ := extend_jet incl incl_injective J ⟨_,_,z,z,interp_const 0⟩
    ⟨_,_,Shows.one _,z,interp_const 1⟩
    (fun ⟨_,_,s,t,i⟩ ⟨_,_,s',t',i'⟩ => ⟨_,_,s.add s',t.add t',i.add i'⟩)
    (fun ⟨_,_,s,t,i⟩ => ⟨_,_,s.neg,t.neg,i.neg⟩)
    (fun ⟨_,_,s,t,i⟩ ⟨_,_,s',t',i'⟩ => ⟨_,_,s.mul s',(s.mul t').add (t.mul s'),i.mul i'⟩)
    (fun ⟨f,g,s,t,i⟩ => by
      obtain rfl := s.unique z
      obtain rfl := i.of_zero
      exact t.series_unique z one_pos)
  exact ⟨δ,
    (fun hn ⟨f,hf⟩ => (hδ ⟨_,_,hf,z,interp_hol hn f⟩).trans (map_zero incl)),
    (hδ ⟨_,_,shows_e2, Shows.one _, interp_e2⟩).trans (map_one incl)⟩

end Vertical
end OAI.NumberTheory.RankCircuits.XL.Quasi
