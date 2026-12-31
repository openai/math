module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.CostFrame
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.KernelDiff
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Refine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# A shelf of active slots

Bundles the ingredients from Paper 1 used at a single width and
a single prime. Consequences: loss and cost frames, and budgets on
short bands at label fields with controlled relative different.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open _root_.MeasureTheory Real _root_.NumberField ArithmeticIntersections Price

variable {K : GField} {p : Nat.Primes}
    {R : Arith} [R.Coherent] {v : R.Place} {s : Arith.Specialization v}
    {X Y : R.Bundle} {r w b : ℝ}
    {I : FBand b} {c : K.G → ℝ}

structure Shelf (p : Nat.Primes) (s : Arith.Specialization v) (X : R.Bundle)
    (w : ℝ) (P : (K : GField) → Profile K.G → X.Cut) : Prop extends Colors X 1 w P where
  width : 0 < w
  tariff (K : GField) : Tariff X 1 w (P K)
  weight : v.weight = 1
  loss (K : GField) : ∃ σ, LossSlots s X 1 w (P K) σ ∧ Sectors σ p
  reads {len} : v.Focus len → s.CanRead len

section

variable {P : Profile K.G → X.Cut}

omit [R.Coherent] in
lemma Tariff.box (h : Tariff X r w P) (hs : IsSlots X r w P)
    (hc : 0 ≤ c) (hw : (coat I c).mass < w) :
    DebitBox X r w P I c where
  toIsSlots := hs
  nonneg := hc
  fits := hw.le
  rational _ ha := Arith.Bundle.d_ne_bot.mp ((X.height_ne_top_iff _).mp
    (h.finite _ _ ((Profile.mass_le_mass (coat_le_coat le_rfl ha.2)).trans_lt hw)))
  continuous := (h.matrix I c hw).continuousOn.congr (fun _ _ => hs.neutral.debit_eq _)

lemma exists_lossFrame {σ}
    (h : LossSlots s X r w P σ) (hw : (coat I c).mass ≤ w) :
    ∃ d, ∀ {len} {Y : R.Bundle}, v.Focus len → s.ReadPair len X Y →
      LossFrame s len X Y r w P I c d := by
  obtain ⟨d,hd⟩ := h.exists_capture (stamps_fits hw)
  exact ⟨d, fun hl hr => ⟨h.toIsSlots,h.prism hl,hr,hw,hd hl⟩⟩

end

def scalarLoss (s : Arith.Specialization v) (X : R.Bundle)
    (P : Profile K.G → X.Cut) (I : FBand b) (a : K.G → ℝ) : ℝ :=
  s.loss X (fun i => P (stamps I a i))

structure Margin (F K : GField) (p : Nat.Primes) (d : ℝ) : Prop where
  base : |log (rootDiscr F)| ≤ d
  diff : |log (rootDiscr K) - relDiff F K p| ≤ d

namespace Shelf

variable {P : (K : GField) → Profile K.G → X.Cut}
    (h : Shelf p s X w P)
include h

lemma rank : X.rank = w :=
  (h.slots ⊥).rank.trans (one_mul _)

lemma neutral : X.Neutral := (h.slots ⊥).neutral

lemma readPair {len} (hl : v.Focus len) (hy : Y.Neutral) (hp : 0 < Y.rank) : s.ReadPair len X Y :=
  Arith.Specialization.CanRead.pair (h.reads hl) h.neutral hy (h.rank.symm ▸ h.width) hp

lemma lossFrame (hy : Y.Neutral) (hp : 0 < Y.rank) (hw : (coat I c).mass ≤ w) :
    ∃ d, ∀ {len}, v.Focus len → LossFrame s len X Y 1 w (P K) I c d := by
  obtain ⟨_,hl,_⟩ := h.loss K
  obtain ⟨d,hd⟩ := exists_lossFrame hl hw
  exact ⟨d,fun hlen => hd hlen (h.readPair hlen hy hp)⟩

lemma costFrame (hy : Y.Neutral) (hp : 0 < Y.rank)
    (hc : 0 ≤ c) (hw : (coat I c).mass < w) :
    ∃ d, CostFrame s X Y 1 w (P K) I c d := by
  obtain ⟨d,hd⟩ := h.lossFrame hy hp hw.le
  exact ⟨d, {
    (h.tariff K).box (h.slots K) hc hw, hd .total with
  }⟩

variable {F : GField} {C : Set K.G}

lemma baseline (hI : I.len ≤ Real.log 2) (hC : Coset F K C)
    {a : ℝ} (ha : 0 ≤ a) (hw : (coat I (cap C a)).mass < w) :
    bill X (P K) I (cap C a) = w * (coat I (cap C a)).moment +
      I.moment / Nat.card F.G * a^2 * bandRate F I.len := by
  obtain ⟨hK,β,rfl⟩ := hC
  refine bill_baseline _ (h.tariff F) I hI (coset_fiber hK β) β ha hw ?_
  rw [coat_cap]
  exact h.refine hK I β a

variable [KernelDiffAPI]

lemma lossTariff (hI : I.len ≤ log 2) (hC : Coset F K C)
    {a : ℝ} (ha : 0 ≤ a) (hw : (coat I (cap C a)).mass ≤ w) :
    LossTariff F I C a (relDiff F K p) (scalarLoss s X (P K) I) := by
  obtain ⟨σ,hl,hs⟩ := h.loss K
  exact (StampLoss.total hl hs (hI.trans (log_two_le_logPrime _))).tariff hC hs.kerSum ha hw

lemma budget (hI : I.len ≤ log 2) (hC : Coset F K C)
    {a : ℝ} (ha : 0 ≤ a) (hw : (coat I (cap C a)).mass < w)
    {d : ℝ} (hm : Margin F K p d) :
    Budget (scalarRotor s X (P K) I) (cap C a)
      (w * (coat I (cap C a)).moment) (bill X (P K) I (cap C a))
      (scalarLoss s X (P K) I (cap C a))
      ((300 + 3*d) * I.lower * a^2 * I.len * log (2/I.len)) := by
  have he : scalarRotor s X (P K) I = fun a => bill X (P K) I a + scalarLoss s X (P K) I a := by
    funext
    rw [scalarRotor,h.weight,one_mul,h.neutral.debit_eq]
    rfl
  rw [he]
  exact coset_budget (h.tariff K) I hI hC ha hw hm.base hm.diff
    (h.baseline hI hC ha hw) (h.lossTariff hI hC ha hw.le)

lemma scalar_loss (hI : I.len ≤ log 2) (hC : Coset F K C)
    {a : ℝ} (ha : 0 ≤ a) (hw : (coat I (cap C a)).mass ≤ w) :
    scalarLoss s X (P K) I (cap C a) =
      I.moment / Nat.card F.G * a^2 * (relDiff F K p / 2) := by
  obtain ⟨σ,hl,hs⟩ := h.loss K
  have hs' := StampLoss.total hl hs (hI.trans (log_two_le_logPrime _))
  rw [scalarLoss, ← s.lossAt_len, hs'.formula (cap_nonneg C ha) hw, one_mul,
    div_mul_eq_mul_div I.moment (Nat.card K.G : ℝ), mul_div_assoc, KerSum.quad_cap hs.kerSum hC]
  ring

end Shelf

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
