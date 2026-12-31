module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pledge
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
Full projection to a rank-one head
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {X E F G H I J K : N}

open Wings

/-- A payout identifying R with full lid over a. -/
structure Head (a : Sb X) (R : Sb (X ⊗ₒ I)) (f : Mor I J) : Prop where
  le : R ≤ lid a I
  rank : rk R = rk a
  len : len N J = 1
  mono : (X ◁ₐ f).MonicOn R

omit [Tensor N] [TensorMeasured N] in
lemma push_rk (f : Mor E F) (U : Sb E) : rk (f.push U) ≤ rk U := by
  have h := rk_mono (bot_le (a := U ⊓ f.pull ⊥))
  rw [Sb.rk_bot] at h
  linarith [rk_drop f U]

namespace Head
variable {a : Sb X} {R : Sb (X ⊗ₒ I)} {f : Mor I J} (h : Head a R f)
include h

lemma full : (X ◁ₐ f).push R = lid a _ := by
  apply eq_of_le_of_rk_ge (lid_push h.le f)
  rw [h.mono.rk_push,h.rank,lid_rank,h.len,mul_one]

lemma sail_le (E) : sail R E ≤ lid a _ :=
  (sail_mono h.le E).trans (lid_sail ..).le

lemma sail_full (E) : (X ◁ₐ (E ◁ₐ f)).push (sail R E) = lid a _ := by
  rw [sail_pushR,h.full,lid_sail]

lemma sail_mono (E) : (X ◁ₐ (E ◁ₐ f)).MonicOn (sail R E) := by
  rw [Mor.monicOn_iff_rk,sail_pushR,sail_rank,sail_rank,h.mono.rk_push]

lemma wing_mono (E) :
    (X ◁ₐ (f ▷ₐ E)).MonicOn (wing R ⊤) := by
  rw [Mor.monicOn_iff_rk,wing_pushL,wing_rank,wing_rank,h.mono.rk_push]

lemma image {p : Mor I K} {q : Mor K J} (e : p ≫ₐ q = f) :
    Head a ((X ◁ₐ p).push R) q := by
  have ee : (X ◁ₐ p) ≫ₐ (X ◁ₐ q) = X ◁ₐ f := by rw [← e]; strings
  have er : rk ((X ◁ₐ p).push R) = rk R := by
    apply le_antisymm (push_rk ..)
    calc
      _ = rk ((X ◁ₐ f).push R) := h.mono.rk_push.symm
      _ ≤ rk ((X ◁ₐ p).push R) := by rw [← ee, Mor.seq_push]; exact push_rk ..
  refine ⟨lid_push h.le p, er.trans h.rank, h.len, ?_⟩
  rw [Mor.monicOn_iff_rk, er, ← Mor.seq_push, ee, h.mono.rk_push]

lemma pledge_rk {p : Mor I K} {q : Mor K J} (e : p ≫ₐ q = f) (U : Sb (X ⊗ₒ E)) :
    rk (pledge R p U) = rk (matchin ((X ◁ₐ p).push R) U) := by
  have z := rk_drop (X ◁ₐ p) R
  rw [(h.image e).rank,h.rank] at z
  rw [pledge.rank,(show rk (R ⊓ (X ◁ₐ p).pull ⊥) = 0 by linarith), zero_mul,add_zero]

lemma push_match (U : Sb (X ⊗ₒ E)) :
    (X ◁ₐ (E ◁ₐ f)).push (matchin R U) ≤ wing U ⊤ ∧
    rk ((X ◁ₐ (E ◁ₐ f)).push (matchin R U)) = rk (matchin R U) := by
  refine ⟨(Mor.push_mono _ inf_le_right).trans ?_, ((h.sail_mono _).mono inf_le_left).rk_push⟩
  rw [wing_pushR]; exact Wings.wing_mono le_rfl le_top

lemma match_rk (U : Sb (X ⊗ₒ E)) : rk (matchin R U) ≤ rk U := by
  rw [← (h.push_match U).2]
  exact (rk_mono (h.push_match U).1).trans (by rw [wing_top_rank,h.len,mul_one])

end Head

/-- Meet of two cylinders from the same base. -/
def both (R : Sb (X ⊗ₒ I)) (S : Sb (X ⊗ₒ E)) := matchin S R

namespace both
variable {R : Sb (X ⊗ₒ I)} {S : Sb (X ⊗ₒ E)}
variable {Z : Sb (X ⊗ₒ I ⊗ₒ E)}

lemma push (hz : Z ≤ both R S) (p : Mor I J) (q : Mor E F) :
    (X ◁ₐ (p ⊗ₐ q)).push Z ≤ both ((X ◁ₐ p).push R) ((X ◁ₐ q).push S) := by
  refine le_inf ((Mor.push_mono _ (hz.trans inf_le_left)).trans ?_)
    ((Mor.push_mono _ (hz.trans inf_le_right)).trans ?_)
  · rw [sail_push]
    exact Mor.push_mono _ (wing_mono le_rfl le_top)
  · rw [wing_push]; exact wing_mono le_rfl le_top

variable {a : Sb X} {f : Mor I J} {g : Mor E F}
variable (h : Head a R f) (k : Head a S g)
include h k

lemma head (hz : Z ≤ both R S) (rz : rk Z = rk a) :
    Head a Z (f ⊗ₐ g) := by
  refine ⟨(hz.trans inf_le_left).trans (k.sail_le I), rz, ?_, ?_⟩
  · rw [len_tObj,h.len,k.len,mul_one]
  · rw [show X ◁ₐ (f ⊗ₐ g) = (X ◁ₐ (f ▷ₐ E)) ≫ₐ (X ◁ₐ (J ◁ₐ g)) by strings]
    apply ((h.wing_mono E).mono (hz.trans inf_le_right)).seq
    exact (k.sail_mono _).mono
      ((Mor.push_mono _ (hz.trans inf_le_left)).trans (sail_pushL S f))

lemma push_eq (hz : Z ≤ both R S) (rz : rk Z = rk a)
    {p : Mor I G} {q : Mor E H} {p' : Mor G J} {q' : Mor H F}
    (hp : p ≫ₐ p' = f) (hq : q ≫ₐ q' = g) :
    (X ◁ₐ (p ⊗ₐ q)).push Z = both ((X ◁ₐ p).push R) ((X ◁ₐ q).push S) := by
  have hd := (head h k hz rz).image
    (show (p ⊗ₐ q) ≫ₐ (p' ⊗ₐ q') = f ⊗ₐ g by rw [← hp, ← hq]; strings)
  exact eq_of_le_of_rk_ge (push hz p q) <|
    ((k.image hq).match_rk _).trans (by rw [(h.image hp).rank, hd.rank])

end both

lemma match_assoc (U : Sb (X ⊗ₒ E)) (R : Sb (X ⊗ₒ I)) (S : Sb (X ⊗ₒ J)) :
    rk (matchin (both R S) U) = rk (matchin S (matchin R U)) := by
  let e := (IsoA.refl X).tensor (tAssoc E I J)
  rw [← rk_iso e]
  unfold both matchin
  rw [sail_inf,wing_inf, e.hom_monic.push_inf, e.hom_monic.push_inf]
  rw [show e.hom = X ◁ₐ (tAssoc ..).hom from rfl]
  rw [sail_wing,wing_chain,Sb.top_tensor_top,sail_sail,inf_assoc]

end OAI.NumberTheory.Langlands.FundamentalCurve.Var
