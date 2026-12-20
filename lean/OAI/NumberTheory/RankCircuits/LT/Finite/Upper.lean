module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Action
public import OAI.NumberTheory.RankCircuits.LT.Amp.WeakIwa

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

open GL2

lemma same_row_upper {R : Type*} [CommRing R] {x y : GL2 R}
    (ht : det x = det y) (hc : x.c = y.c) (hd : x.d = y.d) :
    ∃ t, x = upper t * y := by
  let z := x / y
  have c : z.c = 0 := by
    simpa [z, div_eq_mul_inv, -mul_inv_cancel, ← hc, ← hd] using (congrArg c (mul_inv_cancel y))
  have d : z.d = 1 := by
    simpa [z, div_eq_mul_inv, -mul_inv_cancel, ← hc, ← hd] using (congrArg d (mul_inv_cancel y))
  have a : z.a = 1 := by
    have e : det z = 1 := by simp [z, ht]
    simpa [val_det, c, d] using congrArg Units.val e
  have e : z = upper z.b := by ext <;> simp [a,c,d]
  exact ⟨z.b, by rw [← e]; exact (div_mul_cancel ..).symm⟩

namespace Spot
open GL2 Amp

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : Spot K (some p))

variable {f : GL2 (Ade K) → ℂ}
    (up : ∀ x g, f (upper x * g) = f g)
include up

private lemma slide (g : GL2 (Ade K)) (x y : GL2 v.F)
    (ht : det x = det y)
    (hc : (v.place.readG g * x).c = (y * v.place.readG g).c)
    (hd : (v.place.readG g * x).d = (y * v.place.readG g).d) :
    f (g * v.place.postG x) = f (v.place.postG y * g) := by
  obtain ⟨t,h⟩ := same_row_upper (by rw [map_mul, map_mul, ht, mul_comm]) hc hd
  have : g * v.place.postG x =
      v.place.postG (upper t) * (v.place.postG y * g) := by
    apply Ade.ext_readG
    intro w
    rw [map_mul, map_mul, map_mul]
    by_cases hw : w = v.place
    · subst w
      rwa [Place.readG_postG, Place.readG_postG, Place.readG_postG]
    · rw [Place.readG_postG_of_ne hw, Place.readG_postG_of_ne hw, Place.readG_postG_of_ne hw,
        mul_one, one_mul, one_mul]
  rw [this, Place.postG_upper, up]

private lemma rising (good : Good K p) (hf : Continuous f)
    (fixed : v.eK.act f = f) (g) (hc : (v.place.readG g).c = 0) :
    v.T.act f g = v.rootQ * f (diagA v.P * g) +
      v.rootQ⁻¹ * f (diagD v.P * g) := by
  rw [v.T_act good hf fixed, P, ← Place.postG_diagA, ← Place.postG_diagD]
  have a (x) :
      f (g * v.place.postG (upper x) * v.place.postG (diagA v.pi)) =
      f (v.place.postG (diagA v.pi) * g) := by
    rw [mul_assoc, ← map_mul]
    exact v.slide up _ _ _ (by simp) (by simp [hc]) (by simp [hc])
  rw [v.slide up _ (diagD v.pi) _ rfl (by simp [hc]) (by simp [mul_comm])]
  simp_rw [a, Finset.sum_const]
  rw [nsmul_eq_mul, v.card_reps good, mul_add, ← mul_assoc,
    ← v.rootQ_sq, sq, inv_mul_cancel_left₀ v.rootQ_ne_zero]

lemma T_act_upper (good : Good K p) (hf : Continuous f)
    (fixed : v.eK.act f = f) (g) :
    v.T.act f g = v.rootQ * f (diagA v.P * g) +
      v.rootQ⁻¹ * f (diagD v.P * g) := by
  obtain ⟨k,hk,h⟩ := v.iwasawa (v.place.readG g)
  have r := v.rising up good hf fixed (g * v.place.postG k)
    (by rwa [map_mul, Place.readG_postG])
  have fr : v.eK.act (v.T.act f) = v.T.act f := by rw [← mul_act _ _ hf, eK_mul_T]
  have i := (v.eK_act_fixed hf).mp fixed
  rwa [(v.eK_act_fixed (v.T.continuous_act hf)).mp fr g k hk,
      ← mul_assoc (diagA _), ← mul_assoc (diagD _), i _ k hk, i _ k hk] at r

omit up in
lemma iw_triangular (g : GL2 v.F) : ∃ k ∈ v.iw, (g*k).c = 0 ∨ (g*k).d = 0 := by
  obtain ⟨k,hk,h⟩ := v.iwasawa g
  obtain ⟨i,e⟩ := v.rail_cover _ (v.ballG.inv_mem hk)
  rw [← mul_inv_rev, Subgroup.inv_mem_iff] at e
  refine ⟨_,e,?_⟩
  rw [← mul_assoc]
  rcases i with _ | i
  · exact Or.inl (by simpa only [rail, mul_one])
  · right
    rw [mul_d, h]
    simp [rail, weft]

lemma iw_upper_diagA
    (fixed : ∀ g, ∀ k ∈ v.iw, f (g * v.place.postG k) = f g)
    (x : v.Fˣ) (hx : ‖(x : v.F)‖ = 1) (g) :
    f (v.place.postG (diagA x) * g) = f g := by
  obtain ⟨k,hk,h⟩ := v.iw_triangular (v.place.readG g)
  rw [← v.place.readG_postG k, ← map_mul] at h
  rw [← fixed _ k hk, mul_assoc]
  rcases h with hc | hd
  · rw [← v.slide up _ _ _ rfl (by rw [mul_c, mul_c, hc]; simp) (by simp),
      fixed _ _ (v.diagA_mem_iw.mpr hx), fixed _ k hk]
  · rw [← v.slide up _ (diagD x) _ (by simp) (by simp) (by rw [mul_d, mul_d, hd]; simp),
      fixed _ _ (v.diagD_mem_iw.mpr hx), fixed _ k hk]

end Spot

end OAI.NumberTheory.RankCircuits.LT
