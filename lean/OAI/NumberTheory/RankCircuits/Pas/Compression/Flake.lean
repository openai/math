/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Remote.Sonar
public import OAI.NumberTheory.RankCircuits.Pas.Compression.Bite
public import OAI.NumberTheory.RankCircuits.Pas.Compression.Shrink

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


lemma blend {u v : Steps z} (hu : LoadsRaw u) (hv : LoadsRaw v) :
    Mist 2 (G u • G v • Y) (G (u+v) • Y) := by
  rw [← mul_smul]
  exact (h.skid.slip hu hv).mono (by trop only)


private lemma flake {u v : Steps z} (n : ∀ i, (u i:ℝˢ) ≺ span)
    (d : ∀ i, (p.nat:ℤˢ) ∣ u i - v i) :
    Mist 2 (G u • Y) (G (fleck p v) • Y) := by
  have f (i) : ((fleck p v) i : ℝˢ) ≺ span := by

    have : 0 ≤ ((fleck p v) i : ℝˢ) ∧ ((fleck p v) i : ℝˢ) < p.num := by
      standardize
      have b : 0 < (p.val:ℤ) := by exact_mod_cast p.prop.pos
      exact_mod_cast And.intro (Int.emod_nonneg (v i) b.ne') (Int.emod_lt_of_pos (v i) b)
    trop only [this,h.good,h.packet]
  have l : LoadsRaw (fleck p v) := by intro i; trop only [f i,h.good]
  have a (i) : ((u - fleck p v) i : ℝˢ) ≺ span := by
    rw [show ((u - fleck p v) i : ℝˢ) = u i - (fleck p v) i by standardize; simp]
    trop only [n i,f i]
  have w := h.blend l (v:=u - fleck p v) (by intro i; trop only [a i,h.good])
  rw [add_sub_cancel] at w
  refine w.symm.trans ((h.quiet_many ?_ a).smul _)
  standardize with d; intro i; specialize d i
  rw [Pi.sub_apply,← sub_add_sub_cancel (u i) (v i)]
  exact dvd_add d (by rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod,Int.emod_emod,sub_self,Int.zero_emod])


private lemma mix {u v : Steps z} (hu : LoadsRaw u) (hv : LoadsRaw v) :
    Mist 2 ((G (-u))⁻¹ • G v • Y) (G (u+v) • Y) := by
  apply Mist.unsmul (G (-u))
  rw [smul_inv_smul]
  simpa only [neg_add_cancel_left] using (h.blend hu.neg (hu.add hv)).symm


variable {m : ℕˢ} {x : HP z.Spect (HFin m)} {k t : Steps z}
local notation "node" => drive • hpNode x

lemma bite_flake (rt : Pas.Ready x t) (hk : LoadsRaw k)
    (hm : (m:ℝˢ) ≤ volLong) (d : ∀ i, (p.nat:ℤˢ) ∣ k i)
    (n : ∀ i, drive * (t i:ℝˢ) + k i ≺ span) :
    bite (R x (-t) • Y) (G k • Y) =ₐ[2] bite (D x t • Y) Y := by
  have u := rt.loads.driven
  have v (i) : ((node) i : ℝˢ) ≺ span := by
    have b : 0 ≤ (hpNode x i:ℝˢ) ∧ (hpNode x i:ℝˢ) < m := by
      standardize; push_cast
      exact ⟨by positivity,by exact_mod_cast (x.get i).isLt⟩
    rw [show ((node) i : ℝˢ) = drive * (hpNode x i:ℝˢ) by standardize; simp]
    trop only [h.good,b,hm]
  have src : Mist 2 (G (node) • Y) (G (fleckStep p (hpNode x)) • Y) :=
    h.flake v (fun i => by rw [sub_self]; exact dvd_zero _)
  have dst : Mist 2
      (G (node) • (G (-(drive • t)))⁻¹ • G k • Y)
      (G (fleckStep p (hpNode x + t)) • Y) := by
    apply ((h.mix u hk).smul _).trans
    apply (h.blend rt.node_raw (u.add hk)).trans
    apply h.flake

    · intro i
      rw [show ((node + (drive • t + k)) i : ℝˢ) =
          (node) i + (drive * (t i:ℝˢ) + k i) by standardize; simp]
      trop only [v i,n i]
    · rw [smul_add, ← add_assoc]
      intro i
      rw [show ∀ w : Steps z, (w+k) i - w i = k i by standardize; simp]
      exact d i
  rw [← bite_smul (G (fleckStep p (hpNode x + t))) (D x t • Y),
    ← bite_smul (G (-(drive • t)))⁻¹, ← bite_smul (G (node))]
  rw [show R x (-t) = G (drive • -t) * ((G (node))⁻¹ *
    h.ear.helm.shift x (- -t) * G (node)) from rfl,Deck.fite]
  simp only [smul_neg,neg_neg,mul_smul,inv_smul_smul,smul_inv_smul]
  exact mist_bite (src.smul _) dst
