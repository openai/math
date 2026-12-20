/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Pack.Ramp
public import OAI.NumberTheory.RankCircuits.Pas.Compression.Shrink
public import OAI.NumberTheory.RankCircuits.Pas.Compression.Bite

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Pas.Compression
open NSA Growth ScaleSeq HX HX.Obj Arena
set_option synthInstance.maxSize 4096

variable {G : Scale}

local notation "Bit" => fixed Bool
local notation "U" => HDist.unif (fixed Bool)

lemma mean {f : Bit → G.R} (h : Legal f) :
    rexpect U f = (f (std false) + f (std true)) / 2 := by
  obtain ⟨a,ha⟩ := h.approxRes
  have t := reval_approx (HDist.measure U) (by legal) ha
  have e : hexpect U (fun i => a i) = (a (std false) + a (std true)) / 2 := by
    standardize; rw [FProb.eval_uniform]
    trans ((∑ i, a i) / ↑(Fintype.card Bool))
    · unfold Fintype.card; congr!
    · simp [add_comm]
  unfold hexpect at e
  rw [e] at t
  unfold rexpect
  rtrop only [t,ha (std false), ha (std true)]


variable {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
variable {S : NSA.Obj.{0}} {m : ℕˢ} {Y : V.Flag}
variable {b : Board S V} {d : Dial S V}

lemma bit_bound (x : HP S (HFin (2*m))) (i) :
    0 ≤ (bitShift x i:ℝˢ) ∧ (bitShift x i:ℝˢ) ≤ m := by
  standardize
  unfold Port.coinCut Port.coinShift; split <;> simp

lemma bit_ready (x : HP S (HFin (2*m))) (hm : Vol m) :
    Ready (smallAxis x) (bitShift x) :=
  ⟨hm,fun i => by trop only [bit_bound x i,hm], free_bitShift x⟩

lemma bit0 (x : HP S (HFin (2*m))) :
    atPort (bit x) (-(bitShift x)) (std true) = 0 := by
  standardize
  unfold Port.coinCut

  funext; simp [Port.coinShift]

lemma bitM (x : HP S (HFin (2*m))) :
    atPort (bit x) (-(bitShift x)) (std false) = -(iconst S (m:ℤˢ)) := by
  standardize
  unfold Port.coinCut
  funext; simp [Port.coinShift]

variable [HIdx S] [Nonempty S]

local notation "R" => b.move d

lemma bit_prize (x : HP S (HFin (2*m))) (hm : Vol m)
    (hy : Linen b Y) (hd : b.Tuned d) (zero : R (smallAxis x) 0 = 1) :
    bite (R (smallAxis x) (-(bitShift x)) • Y) Y ≤ₐ[2]
      3/4 * bite (R (smallAxis x) (-(iconst S (m:ℤˢ))) • Y) Y := by
  have r := hy.ramp_port (bit x)
  have s := r.smul (hd.route_move ((bit_ready x hm).neg) (bit_orth_small x).symm)
  have e := s.parcel.tail_sq r.parcel (a:=0) (by trop)
  rw [mean (by legal),bit0,bitM,zero,one_smul] at e
  apply of_square (by trop only)
  rw [mul_pow]
  have w := bite_self Y; unfold bite HX.Obj.Flag.ntail at w
  rw [w, zero_pow (by decide : 2 ≠ (0:ℕ)),add_zero] at e
  apply AlmostLE.trans (y:=bite (R (smallAxis x) (-(iconst S (m:ℤˢ))) • Y) Y ^ 2 / 2)
  · trop only [e]
  · exact AlmostLE.of_le (by cash)
