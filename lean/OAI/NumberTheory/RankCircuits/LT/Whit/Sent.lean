module
public import OAI.NumberTheory.RankCircuits.LT.Whit.Bloom
public import OAI.NumberTheory.RankCircuits.LT.Whit.Turn
public import OAI.NumberTheory.RankCircuits.LT.Whit.Twist

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

variable {S : Set Primes} {ω : (Ade K)ˣ →* ℂ} {t : Tones K}
variable {f g : GL2 (Ade K) → ℂ}

private lemma uniq {W : Amp (GL2 (Ade K))} (good : ∀ p ∈ S, Good K p) (ac : AllComplex K)
    (pad : Pad S W) (hf : Singer S 1 t f) (wf : W.act f = f)
    (hg : Singer S 1 t g) (wg : W.act g = g) (eq : voice f 1 = voice g 1) :
    f = g := by
  refine sub_eq_zero.mp ((hf.sub hg).taut good ac pad
    (by rw [Amp.act_sub _ hf.continuous hg.continuous, wf, wg]) ?_)
  rw [voice_sub hf.continuous hg.continuous, Pi.sub_apply, eq, sub_self]

theorem lyric : Lyric where
  attune good occ pads := by
    obtain ⟨_, hf, nf⟩ := occ
    exact hf.tune_up good nf pads
  thin := by
    intro K _ _ S t W f g good ac pad hf wf hg wg ng
    have ne : voice g 1 ≠ 0 := fun e => ng (hg.taut good ac pad wg e)
    refine ⟨voice f 1 / voice g 1, uniq good ac pad hf wf (hg.smul _)
      (by rw [Amp.act_smul _ _ hg.continuous, wg]) ?_⟩
    rw [voice_smul _ hg.continuous, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ ne]
  fixed := by
    intro K _ _ S t W f good ac pad hf wf σ stable push
    change W.push (Ade.mapG σ) = W at push
    have H := uniq good ac pad (hf.turn σ t (fun p hp v => (stable p hp v).symm))
      (by rw [Singer.turn_act hf.continuous, push, wf]) hf wf (hf.turn_voice σ)
    exact congrFun H
  conjugate := Singer.conjugate
  twist occ χ := bend_occurs χ occ
