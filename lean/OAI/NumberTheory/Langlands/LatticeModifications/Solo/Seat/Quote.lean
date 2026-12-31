module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Seat.Sponsor
public import OAI.NumberTheory.Langlands.LatticeModifications.VendorCurrency
import OAI.NumberTheory.Langlands.LatticeModifications.Armor.ArmorLamp

/-!
# Cost after and before the quotient
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Seat

open ArithmeticIntersections Arith Supply PIT
open scoped Ac

set_option autoImplicit false

private lemma gap_rule {α : Type} [Lattice α] [OrderTop α] [Ranked α] (p q : α) :
    gap ⊤ (p ⊔ q) + gap ⊤ (p ⊓ q) = gap ⊤ p + gap ⊤ q := by
  simp only [gap, top_inf_eq]
  rw [sub_add_sub_comm, Ranked.rk_sup_add_rk_inf, sub_add_sub_comm]

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Reamp.{0}]
  {W : Palace S}

variable (x : Seat W)
  {I : Type} (m : (x.script.theme I).Records)

lemma quote_eq (s : PIT.Station I) (P Q : x.Palette m) (A n i) :
    plateQuote s P Q A n i = gap (P.cut i (A i)) (Q.cut i (A i)) / s.unit n i := by
  unfold plateQuote
  congr 1
  refine (x.actor.a.lamp_ν () _).trans ?_
  rw [Sb.gap_eq_rk, Length.rk_incl_seq]
  rfl

lemma quote_top (s : PIT.Station I) (A n i) :
    plateQuote s ⊤ (⊤ : x.Palette m) A n i = 0 := by
  rw [quote_eq]
  change gap ⊤ ⊤ / _ = 0
  rw [gap, top_inf_eq, sub_self, zero_div]

lemma plate_le (s : PIT.Station I) {w} {P Q : x.Palette m}
    (h : ∀ i A, P.cut i A ≤ Q.cut i A) : OrdLE s w P Q := by
  intro A n _
  change Filter.Tendsto (plateQuote s P Q A n) _ _
  apply tendsto_const_nhds.congr
  intro i
  rw [quote_eq, gap, inf_eq_left.mpr (h _ _), sub_self, zero_div]

lemma quote_rule (s : PIT.Station I) (P Q : x.Palette m) (A n i) :
    plateQuote s ⊤ (P ⊔ Q) A n i + plateQuote s ⊤ (P ⊓ Q) A n i =
      plateQuote s ⊤ P A n i + plateQuote s ⊤ Q A n i := by
  simp only [quote_eq, ← add_div]
  exact congrArg (· / _) (gap_rule (P.cut i (A i)) (Q.cut i (A i)))

variable [Dust.ChartKit]

lemma barrel_through {a : x.script.Record} {A} (h : x.actor.Ready) (ha : a.Sound)
    (hs : A ⊆ a.tray.kit.tokens) (hp : A.Plain) :
    (x.barrel a A).push ⊤ = ⊤ := by
  obtain ⟨f, hf⟩ := h.bill_split ha hs hp
  have e : ((x.actor.eye ()).eval.map f ≫ₐ x.barrel a A).range = ⊤ := by
    rw [barrel, ← AF.map_seq, hf, AF.map_aid, Mor.range_aid]
  rw [Mor.range_seq] at e
  exact top_unique (le_trans e.ge (Mor.push_mono _ le_top))

lemma Sponsors.quote_le {x : Seat W} {m : (x.script.theme I).Records}
    {p : x.Strand} {Q : x.Palette m} (sp : x.Sponsors m p Q)
    (r : W.foundry.Ready) (h : x.actor.Ready)
    (s : PIT.Station I) (A : I → Tokens) (n : I → Marker) (i : I)
    (ha : (m i).Sound) (hs : A i ⊆ (m i).tray.kit.tokens) (hp : (A i).Plain) :
    let w := (m i).tray.currencyWord (A i)
    plateQuote s ⊤ Q A n i ≤ rk (p w) / (s.unit n i / (W.bg.fuel S).ribbon w) := by
  intro w
  rw [quote_eq, div_div_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Scale.unit_pos _ _).le
  have g := (x.barrel _ _).gap_push ⊤ (x.stain ((m i).tray.currencyWord (A i)) (p w))
  rw [x.barrel_through h ha hs hp] at g
  exact (gap_anti_right (sp i (A i)) ⊤).trans (g.trans_eq (x.gap_stain r h.toStaffed w _))

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Seat
