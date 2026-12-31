module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.ShelfAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.CostTransfer
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Bridge
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Phi
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Margin

/-!
# Winding cost via narrow payments

Narrow width means at most twice the mass of the band with all
labels, even when the coset has fewer labels. The angular payment
estimate will then not need a corner variant of the doubling trick.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Mixed Arith Lab EN
open _root_.MeasureTheory ProbabilityTheory

variable {B : Base}

/-- Spindle supplies good wires. -/
def Spun (B : Base) (s : Spindle B.R) : Prop :=
  ∀ {w}, 0 < w → ∀ K, GoodWire B K ⟨s.X w,s.slot w K⟩ w

/-- Narrowing property of a spindle: a slot transfer from a larger
width loses nothing at the prime on this ordinary box. -/
def BoxHop (B : Base) (s : Spindle B.R) (p : Nat.Primes) : Prop :=
  ∀ {b} (I : FBand b), I.len ≤ 0.54 →
    ∀ {a w w' : ℝ}, 0 < a → I.len * a < w → w < w' →
    ∃ f : Mor (s.X w').obj (s.X w).obj,
      (∀ K z, ((s.X w').map (s.X w) f).push (s.slot w' K z) = s.slot w K z) ∧
      (B.prime p).canSpec.FreeOn (s.X w') (s.X w) f (s.slot w' ⊥ (stamp I 1 a))

/-- Unit rank, clear standard-Gaussian markers for nontrivial target,
and compatibility with relabeling outputs. -/
structure Markers.OK {R : Arith} [R.Coherent] (N : Markers R) : Prop where
  neutral (D) : (N.bundle D).Neutral
  rank (D) : (N.bundle D).rank = 1
  clear {D E} (r : Piece D E) : (N.bundle D).ClearRay (N.mark r).toScore
  law {D E} (r : Piece D E) : 1 < Nat.card E → (N.mark r).toScore.law = gaussianReal 0 1

  same {D E} (r s : Piece D E) :
    (∀ x y, r x = r y ↔ s x = s y) → N.mark r = N.mark s

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Sufficient local payment estimate for global winding cost.
Any set C, not necessarily a fiber. -/
def NarrowPay (B : Base) [B.R.Coherent] (s : Spindle B.R) (N : Markers B.R)
    (M : ZpMatRep p (AbsGal ℚ) ι) (e : ℝ) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (K : GField), K.Carries (M.red m) →
    ∀ (C : Set K.G) (D E : ALab finiteKit) (r : K.G → Piece D.lab E.lab),
    (∀ x : D, p^m • x = 0) →
    (∀ x : E, p^m • x = 0) → 1 < Nat.card E →
    IsReading M m K C D E r →
    ∀ {b} (I : FBand b), I.len ≤ 0.54 →
    ∀ {a κ w}, 0 < a → 0 < κ → (coat I (cap C a)).mass < w → w ≤ 2 * (I.len * a) →
    Payment (B.prime ⟨p,Fact.out⟩).canSpec (s.X w) (N.bundle D.lab) (s.slot w K)
      I (fun g => N.mark (r g)) (cap C a) κ
      (fare e I a κ (Real.log (Nat.card D) / Real.log (Nat.card E)))

private lemma box_rule {R : Arith} {X : R.Bundle} {w : ℝ}
    {P : (K : GField) → Profile K.G → X.Cut} (hs : Colors X 1 w P)
    (K : GField) {b} (I : FBand b) (a : ℝ) :
    P K (coat I (fun _ => a)) = P ⊥ (stamp I 1 a) := by
  have : Subsingleton (⊥ : GField).G := Fintype.card_le_one_iff_subsingleton.mp
    (by simpa only [← Nat.card_eq_fintype_card] using bot_card.le)
  have : fiber (bot_le (a := K)) 1 = Set.univ :=
    Set.eq_univ_of_forall fun _ => Subsingleton.elim ..
  rw [← hs.refine (bot_le (a := K)), this, ← coat_cap, cap, Set.indicator_univ]

lemma BoxHop.payment [B.R.Coherent] {s : Spindle B.R} {p : Nat.Primes}
    [(B.prime p).canSpec.Good]
    (h : BoxHop B s p) {K : GField} {b} {I : FBand b} (hI : I.len ≤ 0.54)
    {a w : ℝ} (ha : 0 < a) {C : Set K.G} (hw : (coat I (cap C a)).mass < w)
    (hs : Colors (s.X w) 1 w (s.slot w))
    {Y : B.R.Bundle} {m : K.G → Score2 Y.Cut} {κ D : ℝ}
    (hp : ∀ w, (coat I (cap C a)).mass < w → w ≤ 2 * (I.len * a) →
      Payment (B.prime p).canSpec (s.X w) Y (s.slot w K) I m (cap C a) κ D) :
    Payment (B.prime p).canSpec (s.X w) Y (s.slot w K) I m (cap C a) κ D := by

  let w₀ := 2 * (I.len * a)
  obtain he | he := le_or_gt w w₀
  · exact hp w hw he
  have ht : I.len * a < w₀ := lt_two_mul_self (mul_pos I.len_pos ha)
  have hle : coat I (cap C a) ≤ coat I (fun _ => a) := by
    refine coat_le_coat le_rfl fun g => ?_
    by_cases hg : g ∈ C <;> simp [cap,hg,ha.le]
  have h₀ := (Profile.mass_le_mass hle).trans_eq (coat_const_mass K I ha.le)
  obtain ⟨f,hf,hfree⟩ := h I hI ha ht he
  rw [← box_rule hs K I a] at hfree
  have hm := (hs.slots K).mono
  have hb : Bridge (B.prime p).canSpec (s.X w) (s.X w₀) (s.slot w K) (s.slot w₀ K)
      I (cap C a) f := ⟨hf K,hfree.mono (hm hle)⟩
  exact (hb.payment hm (cap_nonneg C ha.le) ..).mpr (hp _ (h₀.trans_lt ht) le_rfl)

variable [RedBounds] [PNT.PDiffLaws] [KernelDiffAPI] [ShelfAPI]

theorem exists_cost_of_narrow
    (M : ZpMatRep p (AbsGal ℚ) ι)
    (hc : M.barRep.IsContinuous) (hr : M.barRep.FinitelyRamified)
    (F : GField) (e : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (B : Base) [B.Regular] [B.R.Full] [B.R.Ambient] [B.R.Excess]
      [(B.prime ⟨p,Fact.out⟩).canSpec.Good], WireMatch B →
      ∀ (s : Spindle B.R), s.Valid B.pal Set.univ 1 →
      Spun B s → BoxHop B s ⟨p,Fact.out⟩ →
      ∀ (N : Markers B.R), N.OK → NarrowPay B s N M e →
      WindCost B N M F c := by
  obtain ⟨d,hd⟩ := margin_levels M hc hr F
  have hd₀ := (hd 1 one_pos).nonneg
  refine ⟨max (4 * (300 + 3*d)) e, by positivity, ?_⟩
  intro B _ _ _ _ _ hw s hs hs' hb N hn hp
  refine windCost_of_reduced hw hn.neutral (@hn.same) (by positivity) ?_
  intro w hw m hm
  let K : GField := F ⊔ M.level m
  have hK : K.Carries (M.red m) := (M.level_le_iff hc ..).mp le_sup_right
  have h := spindle_shelf hs ⟨p,Fact.out⟩ hw
  refine ⟨s.X w,s.slot w,h.toColors,hs' hw,K,le_sup_left,hK,?_⟩
  intro C hC D E r hD hE hE' hr b I hI a κ ha hw hκ
  have hmk : Standard (N.bundle D.lab) (fun i => N.mark (r i)) :=
    ⟨hn.neutral _,hn.rank _,fun _ => hn.clear _,fun _ => hn.law _ hE'⟩

  have log_nn (A : ALab finiteKit) : 0 ≤ Real.log (Nat.card A) := by
    exact Real.log_nonneg (by exact_mod_cast Nat.card_pos (α := A))
  refine h.paid hmk (hI.trans (by linarith [Real.log_two_gt_d9])) hC ha.le hw hκ
    (div_nonneg (log_nn D) (log_nn E)) (hd m hm) ?_ (le_max_left ..) (le_max_right ..)
  exact hb.payment hI ha hw h.toColors fun _ =>
    hp m hm K hK C D E r hD hE hE' hr I hI ha hκ

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
