module

public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Pantry.Bud
public import OAI.NumberTheory.Langlands.LatticeModifications.Calla.Nest
import OAI.NumberTheory.Langlands.LatticeModifications.Calla.Ticket
import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.ClinicPlus

/-!
# A year-free sufficient criterion for the horizontal point input

Only tests on **ordinary badge words** at this face; one precision demand
(finite block) at a time; no inter-word or inter-year coherence required.
Extraction via year receipts and `Query.pick`. This is for a single row's
point draw, not joint comparison tests.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Moray.Pantry

open Filigree Wall Supply KH Filter PIT Calla
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {g : Rise l Unit} {y : ℕ → S.QuakeShape}
  {K : Set S.clock.Color} {t : Terrain l y} {f : Face} {j : ℕ}
  {A : WireSys B.N} {e : A.Emb o.sys}
  {P : Pantry g} {D : Daylight S}

def impression (t : Terrain l y) (j : ℕ) (e : A.Emb o.sys)
    (m : Sprig g) (b : ℚ) (w : Sigils) : Query (B.Cuts S A w) :=
  fun n k => Terrain.wax o t m.blot (m.onYear t j) b w n (e.app k)

def Floret (P : Pantry g) (D : Daylight S) (K : Set S.clock.Color)
    (t : Terrain l y) (f : Face) (j : ℕ) (e : A.Emb o.sys) (m : Sprig g) : Prop :=
  ∀ {I : Type} (U : UFrame I) (w : Badges) (z : I → Badge → ℕ),
    Terrain.On U f w z → Nest U w z → Core w → ∀ b : ℚ,
    XP.Live f (P.rate D K) w.width b → 0 < b →
      Query.Possible U.f (fun i => impression t j e m b (w.withZoom (z i)))

def prize (t : Terrain l y) (j : ℕ) (e : A.Emb o.sys) (m : Sprig g) : B.Opals S A :=
  fun b w => Query.pick (impression t j e m b w) w.serial

lemma Floret.wins {m : Sprig g} (h : P.Floret D K t f j e m)
    {I : Type} {U : UFrame I} {d : Deck U} {u : Face} (berth : Berth t f u d)
    {x b A n t₀} (tier : Tier d f t₀ x A n) (live : XP.Live f (P.rate D K) x b) (pos : 0 < b) :
    WaxYears d (fun _ => t) (m.fleck (fun _ => t) j) b
      (fun i => (get e (prize t j e m)) b (glyph d A i)) := by
  let q := impression t j e m
  have v := berth.under.valid
  have load := tier.load
  filter_upwards [load.receipts v, load.plain, load.allowed.valid, disclosed v]
    with i receipt pl a nst
  have edge := receipt.live (P.rate_pos D K).le live
  have ok : Query.Possible (d.epoch.inn i).f (fun i => q b (glyph d A i)) := by
    intro r
    have nests := nst _ (pl.badges (v.tray_names i) a)
    filter_upwards [h _ _ _ receipt.on nests (core_pay _) b edge pos r, receipt.paid] with i hi eq
    rw [eq]
    exact hi
  exact ok.pass (Ticket.serial ⟨receipt.paid,receipt.on,receipt.mild,edge⟩ pos)

lemma Floret.bud {m : Sprig g} (h : P.Floret D K t f j e m) :
    P.Bud D K t f j e m :=
  ⟨prize t j e m, fun berth _ _ _ _ => h.wins berth⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Moray.Pantry
