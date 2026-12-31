module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.WindCost.Cost
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Refine

/-!
# Reduction of WindCost

Reduce to a chosen slot family on one label field per precision.
This reduction does not move local measurements between wires:
it suffices to compare global heights across wires of a given width.
In particular the rank multipliers need not be the same.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticGeometry.Langlands

open _root_.MeasureTheory Lab EN ArithmeticIntersections
open scoped ENNReal

variable {K : GField} {b : ℝ}

lemma IntegralBound.scale {D : ℝ} {H : ℝ≥0∞} {f : ℝ → ℝ≥0∞}
    (h : IntegralBound D H f) {r : ℝ} (hr : 0 ≤ r) :
    IntegralBound (r * D) (ENNReal.ofReal r * H) (fun z => ENNReal.ofReal r * f z) where
  full_fin := ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.full_fin
  fin z := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h.fin z)
  integrable s t := by
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr]
    exact (h.integrable s t).const_mul r
  bound T hT := by
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr]
    rw [intervalIntegral.integral_const_mul]
    exact le_trans (mul_le_mul_of_nonneg_left (h.bound T hT) hr) (by ring_nf; exact le_rfl)

/-- Height matching from first wire to second, multiplier `r`. -/
structure MatchCosts {R : Arith} [R.Coherent] (Q Q' : EpochWire R K.G) (r : ℝ) : Prop where
  scalar (f : Profile K.G) :
    Q'.bundle.height (Q'.slot f) = ENNReal.ofReal r * Q.bundle.height (Q.slot f)
  weighted {Y : R.Bundle} (hY : Y.Neutral) {ι : Type} (f : ι → Profile K.G) (m : ι → Y.Cut) :
    (Q'.bundle.tensor Y).height
        (⨆ i, (Sb.pair Q'.bundle.gen Y.gen).rect (Q'.slot (f i)) (m i)) =
      ENNReal.ofReal r * (Q.bundle.tensor Y).height
        (⨆ i, (Sb.pair Q.bundle.gen Y.gen).rect (Q.slot (f i)) (m i))

section

variable {R : Arith} [R.Coherent] {Q Q' : EpochWire R K.G} {Y : R.Bundle}
    {r : ℝ} (hm : MatchCosts Q Q' r) (hY : Y.Neutral)

include hm hY

lemma MatchCosts.wind_height (I : FBand b) (C : Set K.G) (M : K.G → Score2 Y.Cut) (a κ z : ℝ) :
    (Q'.bundle.tensor Y).height (wind Q'.bundle Y Q'.slot I C M a κ z) =
      ENNReal.ofReal r * (Q.bundle.tensor Y).height (wind Q.bundle Y Q.slot I C M a κ z) := by
  simpa only [wind, piece, IndepPair.wound, iSup_prod, iSup_subtype] using hm.weighted hY
    (fun i : C × ℝ => stamp I i.1.val (a * sel κ z i.2))
    (fun i => (M i.1.val).ge i.2)

lemma MatchCosts.transfer (hr : 0 ≤ r)
    {I : FBand b} {C : Set K.G} {M : K.G → Score2 Y.Cut} {a κ w q c : ℝ}
    (h : CostBound Q.bundle Y Q.slot I C M a κ w 1 q c) :
    CostBound Q'.bundle Y Q'.slot I C M a κ w r q c where
  scalar := by
    have hs := h.scalar
    simp only [one_mul, mul_one] at hs
    dsimp only
    rw [hm.scalar, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr, mul_assoc r w, ← mul_sub,
      abs_mul, abs_of_nonneg hr]
    refine (mul_le_mul_of_nonneg_left hs hr).trans ?_
    rw [mul_comm c r]
    simp only [mul_assoc, le_refl]
  winding := by
    have hw := h.winding.scale hr
    rw [hm.scalar, mul_comm c r]
    simp only [hm.wind_height hY, mul_one, mul_assoc] at hw ⊢
    exact hw

end

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Reduced bound on one width, precision and label field. -/
def FieldBound {R : Arith} [R.Coherent] (N : Markers R)
    (M : ZpMatRep p (AbsGal ℚ) ι) (F : GField) (c w : ℝ) (m : ℕ)
    (L : GField) (X : R.Bundle) (P : Profile L.G → X.Cut) : Prop :=
  ∀ {C : Set L.G}, Coset F L C →
    ∀ (D E : ALab finiteKit) (r : L.G → Piece D.lab E.lab),
    (∀ x : D, p^m • x = 0) →
    (∀ x : E, p^m • x = 0) → 1 < Nat.card E →
    IsReading M m L C D E r →
    ∀ {b : ℝ} (I : FBand b), I.len ≤ 0.54 →
    ∀ {a κ : ℝ}, 0 < a → (coat I (cap C a)).mass < w → 0 < κ →
    CostBound X (N.bundle D.lab) P I C (fun β => N.mark (r β))
      a κ w 1 (Real.log (Nat.card D) / Real.log (Nat.card E)) c

/-- Good wires have matched costs (an absolute hypothesis here;
to be derived from amplification). -/
def WireMatch (B : Base) [B.R.Coherent] : Prop :=
  ∀ {K : GField} {Q Q' : EpochWire B.R K.G} {w : ℝ},
    GoodWire B K Q w → GoodWire B K Q' w →
    MatchCosts Q Q' (Q'.bundle.rank / Q.bundle.rank)

variable {B : Base} [B.R.Coherent] {N : Markers B.R}
    {M : ZpMatRep p (AbsGal ℚ) ι} {F : GField} {c : ℝ}

lemma windCost_of_reduced
    (match_costs : WireMatch B)
    (hneut : ∀ A, (N.bundle A).Neutral)
    (hpart : ∀ {A E : Lab finiteKit} (r s : Piece A E),
      (∀ x y, r x = r y ↔ s x = s y) → N.mark r = N.mark s)
    (hc : 0 < c)
    (reduced : ∀ (w : ℝ), 0 < w → ∀ (m : ℕ), 0 < m →
      ∃ X : B.R.Bundle, ∃ P : (K : GField) → Profile K.G → X.Cut,
      Colors X 1 w P ∧
      (∀ K, GoodWire B K ⟨X,P K⟩ w) ∧
      ∃ L : GField, F ≤ L ∧
        (∀ σ τ, L.proj σ = L.proj τ → M.red m σ = M.red m τ) ∧
        FieldBound N M F c w m L X (P L)) :
    WindCost B N M F c where
  pos := hc
  bound m hm K Q w hQ C hC D E r hD hE he hr _ I hI a κ ha hw hκ := by
    have hQ' := hQ
    obtain ⟨_,hq,_⟩ := hQ'
    obtain ⟨X,P,hs,hP,L,hL,carry,h⟩ := reduced w hq.width_pos m hm
    have hm := match_costs (hP K) hQ
    change MatchCosts _ Q (Q.bundle.rank / X.rank) at hm
    rw [(hs.slots K).rank, one_mul] at hm
    apply hm.transfer (hneut _) (div_nonneg hq.rank_pos.le hq.width_pos.le)
    obtain ⟨hK,β,rfl⟩ := hC
    obtain ⟨s,hs',e⟩ := IsReading.transfer hK hL β hr carry
    have hw' : (coat I (cap (fiber hL β) a)).mass < w := by
      rw [(coset_fiber _ _).mass I ha.le, ← (coset_fiber hK β).mass I ha.le, coat_cap]
      exact hw
    exact hs.cost_transfer hK hL β (fun σ hσ => hpart _ _ (e σ hσ)) ha.le
      (h (coset_fiber hL β) D E s hD hE he hs' I hI ha hw' hκ)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
