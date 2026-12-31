module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Issue
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Schedule
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.March

/-!
# Winning the short-range contests
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
open scoped _root_.OAI.Analysis.Langlands
open Logic.Langlands.Pulse Real

variable [Scope] {M : Mission} {d : ℕ} {t : ∀ [Tick], Ticket}

namespace Issuer

open Analysis.Langlands ArithmeticGeometry.Langlands

variable [Clock] {κ : HR} (i : Issuer M)
  (r : Round M d t True κ)
  (short : Often (∀ p ∈ Pack.band 0 (Pack.cutoff t.T),
    Pack.Near t.W t.cost (M.value d p 1)))

include i r short

private lemma march {L : ∀ [Tick], Mill} (c : Clear (t.arena M d) L t.Δ) :
    March (t.arena M d) L t.Δ := by
  have h : Huge (glim t.Δ) := stride_huge r.time
  refine ⟨c,?_,?_⟩
  · unfold Short
    pulse [short,wide_good i.good h,(limited_std 2).lt h] with s w l
    intro g hg g' p hp
    have := abs_le.mp hp
    refine ⟨w _ (by linarith),s p (Pack.mem_band.mpr ?_)⟩
    change log p.val ∈ Set.Icc _ _
    have : t.Δ = Pack.cutoff t.T / 8 := rfl
    constructor <;> linarith
  · pulse [r.valid,limited_one.lt h] with v l
    exact ⟨l.le,v.span⟩

variable [CornerAPI]

/-- Asymmetric long edge, everything else short. -/
lemma one
    (long : Often (t.Δ ≤ t.z)) (E : ∀ [Tick], Finset Nat.Primes)
    (small : Negligible base (glim (Pack.mass E)))
    (goods : Often (∀ p, zone t.z p → p ∉ E →
      t.W.Small t.prec t.cost (M.value d p 1) t.D)) :
    Landed M d t κ := by
  apply i.redeem r
  intro L c a C A D J _ _ Q ε _ h f _
  apply corner (march i r short c) a h f
  simp only [zero_sub,neg_neg]
  apply c.use long E
  · convert small.mul_moderate (limited_std ((1/10:ℝ)⁻¹)).moderate using 1
    pulse; rw [div_eq_mul_inv]; rfl
  · pulse [goods,long,wide_good i.good (stride_huge r.time)] with g l w
    intro p hp ne
    change zone t.z p at hp
    exact ⟨w p (by linarith [(abs_le.mp hp).1]), g p hp ne⟩

/-- Chain of short comparisons from small tests. -/
lemma chain [FrameAPI]
    (sym : Often (t.D = t.W.carrier))
    (room : Often (t.z + t.Δ ≤ t.span))
    (size : Moderate base (glim t.T))
    (fee : Negligible κ (glim ((t.T/t.Δ) * t.bill d))) :
    Landed M d t κ := by
  let n : ∀ [Tick], ℕ := ⌈t.T/t.Δ⌉₊
  have high : Huge (glim t.Δ) := stride_huge r.time
  have count : glim ((n:ℝ)+1) ≼ₙ glim (t.T/t.Δ) := by
    refine leO_iff.mpr ⟨3, ?_⟩
    pulse [r.valid,high.pos] with v p
    have q := (one_le_div p).mpr (v.span.trans v.range)
    rw [abs_of_nonneg (by positivity),abs_of_pos (zero_lt_one.trans_le q)]
    dsimp only [n]
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans q)]
  have few : Moderate base (glim ((n:ℝ)+1)) := by
    refine (size.mono (show glim (t.T/t.Δ) ≼ₙ _ from ?_)).mono count
    apply leO_of_abs_le
    pulse [limited_one.lt high] with g
    rw [abs_div]
    exact div_le_self (abs_nonneg _) (g.le.trans (le_abs_self _))
  apply i.redeem r
  intro L c a C A D J _ _ Q ε e h f tilt
  obtain ⟨grp,u⟩ := tilt trivial
  refine many (march i r short c) a h f u ?_ room n ?_ few ?_
  · have b := (march i r short c).short
    unfold Short at *
    pulse [b,sym] with b sym
    intro g lo hi p hp
    obtain ⟨gp,v⟩ := b g lo hi p hp
    exact ⟨gp, show t.W.Small _ _ _ t.D from sym.symm ▸ v⟩
  · pulse [r.valid,high.pos] with v p
    exact v.shot.2.trans ((div_le_iff₀ p).mp (Nat.le_ceil _))
  · suffices h : Negligible κ (ink ((n:ℝ)+1) * ink (t.bill d)) from
      h.mono ((leO_of_abs_le le_rfl).mul e)
    rw [← ink_mul few r.fee.limited.moderate,tiny_ink r.term]
    simp only [glim_mul] at fee ⊢
    exact fee.mono (count.mul (leO_of_abs_le le_rfl))

end Issuer
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
