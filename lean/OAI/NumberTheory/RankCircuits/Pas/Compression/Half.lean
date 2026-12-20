/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Compression.Coin
public import OAI.NumberTheory.RankCircuits.Pas.Compression.Flake

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
set_option synthInstance.maxSize 4096
namespace Assembly.Cab
variable [PlaceAPI]
variable {z : Archive}
open Shore
variable {F : Cab z} {s : Slot} {p : HPrime} {q r : HParam}

variable {e : ℕˢ}

local notation "emb" => z.main.engrave s p e
local notation "Ω" => z.main.G
local notation "Y" => emb (F.lamp s q)

namespace Sonar
open Compression
variable (h : F.Sonar s p e q)
local notation "G" => h.ear.gun F.torch
local notation "span" => shearBase * hsqrt s.a
local notation "R" => h.ear.roll F.torch
local notation "D" => h.ear.fite F.torch


omit [PlaceAPI] in
private lemma mantle_hitch (z : Archive) (p : HPrime) (P) :
    Mantle (z.hitch p P) := by
  standardize
  refine ⟨fun _ => icast _ P, ?_,fun _ _ _ => rfl,fun _ _ => rfl⟩
  intro w i j
  change ‖w (P i j : _)‖ ≤ 1
  rw [map_intCast]
  exact IsUltrametricDist.norm_intCast_le_one _ _



lemma bye_seat (P) : Bye Y (h.ear.helm.seat P) := by
  rw [← h.post.steam F h.ns]
  exact (h.post.boiler F h.ns).mantle (mantle_hitch z p P)

lemma bye_shift {m} {x : HP z.Spect (HFin m)} {t} (ht : hpFree x t) :
    Bye Y (h.ear.helm.shift x t).hom := by
  rw [h.ear.covers.shift trivial trivial ht]
  exact h.bye_seat _

variable {m : ℕˢ} (x : HP z.Spect (HFin (2*m)))

lemma bite_fite (pos : 0 < m) (hv : Vol (2*m)) (thin : p.nat * e ≤ m+1) (t : ℤˢ) :
    bite (D x (iconst _ t) • Y) Y ≤ₐ[2]
      bite (D (smallAxis x) (bitShift x) • Y) Y := by
  obtain ⟨A,B,eq⟩ := h.ear.fite_compress F.torch x t e (h.post.landing.vl_depth e) thin
  exact bite_factor h.skid.toLoft
    (a:=⟨h.ear.helm.seat _, vl_seat_den h.post.landing e
      (by standardize with pos; positivity) hv⟩) (h.bye_seat _) (h.bye_shift (.const x t))
    (h.bye_shift (free_bitShift x)) (h.bye_seat A) (h.bye_seat B) eq

private lemma bit_half (lim : (m:ℝˢ) ≤ volLong) :
    bite (D (smallAxis x) (bitShift x) • Y) Y ≤ₐ[2]
      3/4 * bite (R (smallAxis x) (-(iconst _ (m:ℤˢ))) • Y) Y := by
  have v : Vol m := by trop only [lim]
  have eq := h.bite_flake (bit_ready x v) (k:=0) (by
      intro i; rw [show (0 : Steps z) i = 0 by standardize; rfl]; push_cast; trop only)
    lim (by standardize; simp) (by
      intro i
      rw [show (0 : Steps z) i = 0 by standardize; rfl]
      push_cast
      trop only [lim,h.good,bit_bound x i])
  rw [(h.ear.trio F.torch).gun_zero,one_smul] at eq
  exact eq.symm.le.trans (bit_prize x v h.skid.toLinen h.skid.tuned
    ((h.ear.trio F.torch).move_zero _))


variable {k t : ℤˢ}

lemma half (pos : 0 < m) (lim : ((2*m : ℕˢ):ℝˢ) ≤ volLong)
    (thin : p.nat * e ≤ m+1)
    (ht : (t:ℝˢ) ≼ₐ[pasFuel] pencilWidth)
    (hk : (k:ℝˢ) ≼ₐ[pasFuel] shearBase)
    (div : (p.nat:ℤˢ) ∣ k) (fade : drive * (t:ℝˢ) + k ≺ span) :
    bite (R x (-(iconst _ t)) • Y) (G (iconst _ k) • Y) ≤ₐ[2]
      3/4 * bite (R (smallAxis x) (-(iconst _ (m:ℤˢ))) • Y) Y := by
  have v : Vol (2*m) := by trop only [lim]

  exact (h.bite_flake (.const v x ht) (.const hk) lim
      (by simpa only [iconst_apply] using fun _ => div)
      (by simpa only [iconst_apply] using fun _ => fade)).le.trans <|
    (h.bite_fite x pos v thin t).trans (h.bit_half x (by push_cast at lim; trop only [lim]))
