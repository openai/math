module

public import OAI.NumberTheory.RankCircuits.LT.Outer.Skein

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter

namespace Oct

variable (o : Oct) {g h : GQ}

def spike : GQ := o.quarter_exists.choose
def ax : Cube := o.ρ o.spike
lemma quarter_ax : Quarter o.ax := o.quarter_exists.choose_spec

def spoke := Subgroup.zpowers o.ax
def axle : Subgroup GQ := o.spoke.comap o.ρ

lemma axle_open : IsOpen (o.axle : Set GQ) := o.local_rho o.spoke

lemma spoke_palm : o.spoke ≤ palm :=
  Subgroup.zpowers_le.mpr (Or.inr o.quarter_ax)

lemma axle_quats : o.axle ≤ o.quats := fun _ hg => o.spoke_palm hg

lemma ax_spoke : o.ax ∈ o.spoke := Subgroup.mem_zpowers _
lemma spike_axle : o.spike ∈ o.axle := o.ax_spoke

lemma commute_ax (hg : g ∈ o.axle) : Commute o.ax (o.ρ g) := by
  obtain ⟨n, hn⟩ := hg
  rw [← hn]
  exact (Commute.refl _).zpow_right _

lemma neg_spoke : (-1) ∈ o.spoke := by
  rw [← o.quarter_ax.mul_self]; exact o.spoke.mul_mem o.ax_spoke o.ax_spoke

lemma scalar_axle (hg : Scalar (o.ρ g)) : g ∈ o.axle := by
  change o.ρ g ∈ o.spoke
  rcases hg with e|e
  · rw [e]; exact o.spoke.one_mem
  rw [e]; exact o.neg_spoke

lemma off_quarter (hg : g ∈ o.quats) (ng : g ∉ o.axle) : Quarter (o.ρ g) :=
  (o.quats_cases hg).resolve_left (mt o.scalar_axle ng)

lemma off_square (hg : g ∈ o.quats) (ng : g ∉ o.axle) :
    o.ρ (g^2) = -1 := by rw [map_pow,pow_two,(o.off_quarter hg ng).mul_self]

lemma off_anti (hg : g ∈ o.quats) (ng : g ∉ o.axle) :
    o.ax * o.ρ g = -(o.ρ g * o.ax) := by
  have q := o.off_quarter hg ng
  change o.ρ g ∉ o.spoke at ng
  rcases q.prod o.quarter_ax with e|e|p
  · rw [e] at ng; exact (ng o.ax_spoke).elim
  · rw [e,← o.quarter_ax.inv] at ng; exact (ng (o.spoke.inv_mem o.ax_spoke)).elim
  · exact q.anti o.quarter_ax p

lemma axle_pair (hg : g ∈ o.quats) (ng : g ∉ o.axle)
    (hh : h ∈ o.quats) (nh : h ∉ o.axle) : g*h ∈ o.axle := by
  by_contra n
  have e := o.off_anti (o.quats.mul_mem hg hh) n
  rw [map_mul, ← mul_assoc,o.off_anti hg ng, neg_mul, mul_assoc, o.off_anti hh nh,
    mul_neg, neg_neg, ← mul_assoc] at e
  exact neg_cube_ne _ e.symm

lemma off_exists : ∃ g ∈ o.quats, g ∉ o.axle := by
  obtain ⟨g,q,e⟩ := o.partner o.quarter_ax
  exact ⟨g,o.quarter_mem q,fun hg => neg_cube_ne _ (e.symm.trans (o.commute_ax hg).symm)⟩

lemma off_conj (hg : g ∈ o.quats) (ng : g ∉ o.axle) (hh : h ∈ o.axle) :
    o.ρ (g⁻¹*h*g) = (o.ρ h)⁻¹ := by
  have n := mt (o.axle.mul_mem_cancel_left hh).mp ng
  have e := (o.off_square (o.quats.mul_mem (o.axle_quats hh) hg) n).trans
    (o.off_square hg ng).symm
  rw [map_pow,map_pow,map_mul,pow_two,pow_two,←mul_assoc] at e
  have := mul_right_cancel e
  rw [map_mul,map_mul,map_inv, mul_assoc,inv_mul_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq]
  exact this

end Oct

end OAI.NumberTheory.RankCircuits.LT.Outer
