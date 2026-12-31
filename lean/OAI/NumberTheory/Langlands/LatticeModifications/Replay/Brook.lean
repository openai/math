module

public import OAI.NumberTheory.Langlands.PairHeart
public import OAI.NumberTheory.Langlands.Cuts.Coh
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Liquid
import OAI.NumberTheory.Langlands.BeltHeart
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.SbFactor

/-! # Reed of the heart -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open _root_.CategoryTheory
open scoped Ac

variable {C : TriCat.{0}} (P : Price C) (p : ℝ)

open Price

lemma brook_ok : (P.belt p).Valid (P.sine p) := P.belt_valid p

def brook : Reed (P.heart p) where
  toBelt := P.belt p
  r := P.sine p
  ok := brook_ok _ _

lemma angle : beltAngle p (-16) ≤ p + 1/6 ∧ p + 1 - 1/6 ≤ beltAngle p 16 := by
  unfold beltAngle
  rw [Real.arctan_neg, neg_div]
  have d : (1:ℝ)/3 ≤ Real.arctan 16 / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos, one_div, inv_mul_eq_div, ←Real.arctan_sqrt_three,
      Real.arctan_le_arctan_iff]
    rw [Real.sqrt_le_iff]; norm_num
  constructor <;> linarith

lemma h_lo {X} (l : P.Low (p+1-1/6) X) : (brook P p).lo 16 (P.H p X) :=
  P.piece_low _ _ (P.low_mono l (angle p).2)

lemma h_hi {X} (h : P.High (p+1/6) X) : (brook P p).hi (-16) (P.H p X) :=
  P.high_ge (P.piece_high _ _ (P.high_mono h (angle p).1))


lemma h_liquid {X} (h : P.High (p+1/6) X) (N : ℝ) (n : 128 ≤ N) :
    Nonempty (Liquid (brook P p) (P.H p X) N) :=
  ⟨ {
    high := fun Y => P.High (beltAngle p (-N)) Y.1
    hi := fun v => P.high_ge v
    whole := P.piece_high _ _ (P.high_mono h
      ((beltAngle_mono p (show -N ≤ -16 by linarith)).trans (angle p).1))
    orth := fun u v f => P.orth u v f.unheart
    cut := fun Y => by
      have c := P.cut (beltAngle p (-N)) Y.1
      obtain ⟨f,g,h⟩ := c.ext
      exact ⟨⟨_, Y.2.upper _⟩, ⟨_, Y.2.lower _⟩, .heart f, .heart g,
        Cuts.shortExact_iff.mpr h, c.high, c.low⟩
  }⟩

lemma brook_lo {X Y} (f : Mor X Y) (l : (brook P p).lo 16 f.ker.obj)
    (v : (brook P p).lo 16 Y) : (brook P p).lo 16 X :=
  P.low_ext (Cuts.shortExact_iff.mp f.short_factor).ext l
    ((brook P p).ok.lo_monoMap f.range.incl_monic v)

lemma h_soft_aux (X : P.heart p) :
    (brook P p).Soft X (P.mass (P.lower (p+1/6) X.1)) := by
  let b := brook P p
  let L : P.heart p := ⟨_,X.2.lower (p+1/6)⟩
  let H : P.heart p := ⟨_,X.2.upper (p+1/6)⟩
  have c := P.cut (p+1/6) X.1
  obtain ⟨i,j,s⟩ := c.ext
  have ses : ShortExactA (Mor.heart i : Mor H X) (Mor.heart j : Mor X L) :=
    Cuts.shortExact_iff.mpr s
  have d : b.hi (-16) H := P.high_ge (P.high_mono c.high (angle p).1)
  exact (Reed.Soft.extension ses (b.hi_soft d) (b.paid L)).relax (zero_add _).le

lemma h_soft (X : C) :
    (brook P p).Soft (P.H p X) (P.mass (P.lower (p+1/6) X)) := by
  refine (h_soft_aux P p _).relax ?_
  rw [P.mass_split ((P.cut p X).map_lower (p+1/6)),
      P.mass_split ((P.cut (p+1) (P.upper p X)).map_lower (p+1/6))]
  exact (le_add_of_nonneg_left (P.mass_nonneg _)).trans (le_add_of_nonneg_right (P.mass_nonneg _))

lemma h_susp_mass {X Y : C} (s : C.susp X Y) :
    (brook P p).mass (P.H p Y) ≤ P.mass (P.lower p X) := by
  change P.mass (P.piece _ _ Y) ≤ _
  rw [P.mass_piece (show p ≤ p+1 by linarith),P.mass_susp (P.lower_susp s p)]
  exact sub_le_self _ (P.mass_nonneg _)

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
