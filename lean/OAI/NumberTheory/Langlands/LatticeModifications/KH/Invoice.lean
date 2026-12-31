module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.IssuerMesh
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Dues

/-!
# Settling mixed invoices

Yaw fusion and currency peg give the promised mixed target.
Assumes the year bill-square (slip for the shop).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH
open Supply PIT Emission Filter Lander _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}

/-- Billing agrees with multiplication, at all plain words. -/
def Slip (h : m.Warranty s l H) :=
  ∀ (r : (B.script S m.outpost.sys).Record),
    r.Sound → ∀ {A C W : Tokens}, CatWords A C W →
      W ⊆ r.tray.kit.tokens → W.Plain →
      (let x := h.plate.actor
       let j := x.wire
       let k := b.lib.mul (word r A) (word r C) (word r W)
       ((j.mul _ _).hom ≫ₐ j.map k) ≫ₐ x.bill r W =
       (x.bill r A ⊗ₐ x.bill r C) ≫ₐ (x.gear r).book.mul A C W)

namespace Stay

variable {v : Stay h.plate U y} {i : I} {A C W : I → Tokens} {t : I → Marker}

structure Desk (v : Stay h.plate U y)
    (A C W : I → Tokens) (t : I → Marker) (i : I) : Prop extends v.Charges W t i where
  left : v.Charges A t i
  cat : CatWords (A i) (C i) (W i)
  right : v.actualWord C i = v.letters C i
  inhabited_right : (v.actualWord C i).Nonempty

namespace Desk

variable (g : v.Desk A C W t i)
include g

lemma words : CatWords (v.actualWord A i) (v.actualWord C i) (v.actualWord W i) := by
  unfold actualWord word Tray.currencyWord
  rw [g.left.plain.base, (g.plain.mono g.cat.right).base,g.plain.base]
  have c := g.cat.pay
  constructor
  · rw [Finset.disjoint_left]
    exact fun _ a b => Finset.disjoint_left.mp c.disj
      (Badges.mem_withZoom.mp a).1 (Badges.mem_withZoom.mp b).1
  · rw [← Badges.union_withZoom, c.eq]


variable (slip : Slip h) (r : I → Ribbon m.outpost S) (z z' : ℚ)
include slip

lemma joint :
    (v.award r).pair i z z' (A i) (C i) (W i) =
      tapPair (o := m.outpost) h.tailor (r i) z z' b (v.actualWord A i) (v.actualWord C i) (v.actualWord W i) ≫ₐ
        h.plate.actor.bill (v.r i) (W i) := by
  unfold tapPair
  erw [Mor.seq_assoc, slip _ g.sound g.cat g.valid g.plain,
    ← Mor.seq_assoc, tMap_seq_tMap]
  rfl

variable [PrintedKit] (e : I → ℝ)

private lemma cost :
    let x := v.actualWord A i
    let y := v.actualWord C i
    let w := v.actualWord W i
    let p : B.Opals S m.outpost.sys := r i
    gap (((v.lamps e i).eval.map ((v.award r).pair i z z' (A i) (C i) (W i))).range)
        (v.coupon e r (z+z') i (W i)) ≤
      gap (p.gem (z+z') w)
          (knit m.outpost (S := S) x y w (p.gem z x) (p.gem z' y)) *
        (B.fuel S).ribbon w := by
  dsimp only
  rw [g.joint slip]
  erw [AF.map_seq,Mor.range_seq]

  have award : v.coupon e r (z+z') i (W i) =
      ((v.lamps e i).eval.map (h.plate.actor.bill (v.r i) (W i))).push _ :=
    h.capital.award (h.plate.views e i) (r := v.r i) (A := W i) (r i) (z+z')
  rw [award]
  apply (Mor.gap_push ..).trans
  have paid := tapPair_le (o := m.outpost) h.tailor (h.plate.views e i) (r i) z z' h.capital
    (issuer_rect (m.issuer h.polished) _) g.words
  exact (gap_mono_left paid _).trans
    (h.capital.voucher_gap_le (h.plate.views e i) _ _ _)


lemma charge (zero : ∀ w, r i 0 w = ⊥) :
    gap (((v.lamps e i).eval.map ((v.award r).pair i z z' (A i) (C i) (W i))).range)
        (v.coupon e r (z+z') i (W i)) / v.sta.unit t i ≤
      gap (v.gem r (z+z') W i)
          (v.blend (v.gem r z A) (v.gem r z' C) W i) / v.scale W i := by
  have b := g.cost slip r z z' e
  dsimp only at b
  let p : B.Opals S m.outpost.sys := r i
  have eq : p.gem z' (v.actualWord C i) = r i z' (v.actualWord C i) := by
    by_cases d : z' = 0
    · subst z'
      rw [zero,Backdrop.Opals.gem_zero]
    · exact ite_eq_right (not_or.mpr ⟨d,g.inhabited_right.ne_empty⟩)
  erw [g.toCharges.gem (fun _ => zero), g.left.gem (fun _ => zero), eq] at b
  dsimp only [gem,blend,scale]
  rw [← g.agree, ← g.right, ← g.left.agree, ← g.normalize]
  exact div_le_div_of_nonneg_right b g.fare_pos.le

end Desk
end Stay


namespace Canton
variable {standard : Bool}
open Stay

variable [Serre.Available.{0}] {D : Daylight S}
    {v : Stay h.plate U y}
    {H' : Legend.Patch l} {j : ℕ}
    {R : Province l} {site : Site R} {r : I → Ribbon m.outpost S} {n : ℕ} {a : ℚ}

variable [SprintKit] [PrintedKit]

lemma invoice {c : Census} {k : ℕ} (g : Canton D H' v j site r n a standard) (e : Permit D c h)
    (slip : Slip h) (le : n ≤ k) (W : I → ℝ) :
    v.Invoice r n k a W := by
  intro x z A t u z' C l q l' p f
  have d := pay_claim le l' p
  have ae : ∀ᶠ i in U.f, v.Desk A C (adjoin A C) t i := by
    filter_upwards [e.charges (v.test_tier q),e.charges (v.test_tier (more q l' p f)),
      v.word_marker (A := C),v.valid_letters d.load l'.white,f.disj] with i a c eq vld disj
    change v.actualWord C i = v.letters C i at eq
    exact ⟨c,a,⟨disj,rfl⟩,eq,eq.symm ▸ vld⟩
  apply squeeze_zero' _ _ (g.fusion e le l q l' p f)
  · filter_upwards [ae] with i d
    erw [h.plate.actor.gap_cost (h.plate.views W i)]
    exact div_nonneg (gap_nonneg ..) d.fare_pos.le
  · filter_upwards [ae] with i d
    erw [h.plate.actor.gap_cost (h.plate.views W i)]
    exact d.charge slip _ _ _ W (g.zero i)

end Canton
end OAI.NumberTheory.Langlands.LatticeModifications.KH
