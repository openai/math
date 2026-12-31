module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anther.LimitSum.LeftSum
public import OAI.NumberTheory.Langlands.LatticeModifications.Anther.Wind
import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Manna

/-!
# Remembering only the limit sum
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Anther

open Filigree Wall Supply KH Filter PIT Moray
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {g : Rise l Unit} {y : ℕ → S.QuakeShape}
  {K : Set S.clock.Color} {t : Terrain l y} {f : Face} {j : ℕ}
  {I : Type} {U : UFrame I} {d : Deck U} {u : Face}
  {D : Daylight S} {r : Reservoir} {P : Pantry g}
  {W : WireSys B.N} {turn : W.Emb o.sys}
  {M : Type} {a b : ℚ} {x : Qty} {A : I → Tokens} {m : I → Marker}
  {φ : M → Fleck (fun _ : I => t.venue) j}
  {v : I → Ribbon o S} {k : M → I → Ribbon o S}

abbrev price (o : Outpost B) {l : S.Scope o.p} (t : Terrain l y) (d : Deck U)
    (A : I → Tokens) (i : I) : ℝ := t.unit B.gears (glyph d A i)

abbrev pick (v : I → Ribbon o S) (d : Deck U) (A : I → Tokens) (b : ℚ) :=
  fun i => v i b (glyph d A i)

structure Bouquet (D : Daylight S) (d : Deck U) (t : Terrain l y)
    (f : Face) (a : ℚ) (φ : M → Fleck (fun _ : I => t.venue) j)
    (v : I → Ribbon o S) (k : M → I → Ribbon o S) : Prop where
  berth : ∃ u, Berth t f u d
  fits : Terrain.Fits f t
  slots : f.slots = {j}
  early z : Morning D U (fun _ => t) f (φ z) a
  pays : ∀ {A m x b}, Tier d f 3 x A m → XP.Live f a x b → 0 < b →
    LimitSum U.f (price o t d A)
      (fun z => pick (k z) d A b) (pick v d A b) ∧
    ∀ z, WaxYears d (fun _ => t) (φ z) b (pick (k z) d A b)

lemma bouquet [Serre.Available.{0}] {c : Census}
    (fuel : Moray.Fuel D r c o l) (gas : Digest o l D r)
    {p} (gate : P.Gate r K t f j) (be : Berth t f u d)
    (pay : (P.district D p).Paid d (fun _ => t) f j K v) :
    ∃ (M : Type) (φ : M → Fleck (fun _ : I => t.venue) j), ∃ k,
      Bouquet D d t f (P.rate D K) φ v k := by
  obtain ⟨M,s,k,cut,pass⟩ := pay.2
  have cam := gate.campaign fuel be p
  have earn := cam.sound.pos K
  refine ⟨_,_,k,⟨_,be⟩,gate.fits,gate.slots,
    cam.morning cut earn (by change (P.district D p).rate K ≤ _; linarith), ?_⟩
  intro A m x b tier live pos
  have runs := (pass tier live pos).2
  have wax := fun z => (runs z).2
  refine ⟨⟨fun z => (runs z).1, ?_⟩, wax⟩
  intro ε pe
  obtain ⟨R,h⟩ := gas gate be pay cut tier live pos _ wax ε pe
  refine ⟨R, ?_⟩
  filter_upwards [h R le_rfl] with i c
  rw [rdist_comm] at c
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (gap_le_rdist ..) (t.unit_pos ..).le) c

open scoped _root_.Topology

def WaxLeft (o : Outpost B) (l : S.Scope o.p) (D : Daylight S) : Prop :=
  ∀ {I : Type} {U : UFrame I} {d : Deck U} {y} {t : Terrain l y} {f u j}
    {φ : Fleck (fun _ : I => t.venue) j} {a A m x b},
    Berth t f u d → Terrain.Fits f t → Morning D U (fun _ => t) f φ a →
    Tier d f 3 x A m → XP.Live f a x b → 0 < b →
    ∀ k : ℚ → ∀ i, o.Cuts S (glyph d A i),
    (∀ c : ℚ, 0 < c → c ≤ b → WaxYears d (fun _ => t) φ (c : ℝ) (k c)) →
      (∀ c, 0 < c → c < b → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ i in U.f, gap (k c i) (k b i) / price o t d A i < ε) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ c in 𝓝[<] b,
        ∀ᶠ i in U.f, gap (k b i) (k c i) / price o t d A i < ε

omit [GenericKit] [VelocityKit] in
lemma live_left (h : XP.Live f a x b) {c} (pos : 0 < c) (le : c ≤ b) :
    XP.Live f a x c := ⟨h.white, pos.le, le.trans h.le⟩

lemma Bouquet.left (wax : WaxLeft o l D) (h : Bouquet D d t f a φ v k)
    (tier : Tier d f 3 x A m) (live : XP.Live f a x b) (pos : 0 < b)
    (ε : ℝ) (pe : 0 < ε) :
    ∀ᶠ c in 𝓝[<] b, ∀ᶠ i in U.f,
      rdist (pick v d A b i) (pick v d A c i) / price o t d A i < ε := by
  obtain ⟨u, be⟩ := h.berth
  have w := fun z => wax be h.fits (h.early z) tier live pos (pick (k z) d A)
    (fun _ p le => (h.pays tier (live_left live p le) p).2 z)
  refine (h.pays tier live pos).1.left (fun i => t.unit_pos ..)
    (x' := fun c z => pick (k z) d A c) ?_ ?_ (fun z => (w z).2) ε pe
  · filter_upwards [Ioo_mem_nhdsLT pos] with c hc
    exact (h.pays tier (live_left live hc.1 hc.2.le) hc.1).1
  · filter_upwards [Ioo_mem_nhdsLT pos] with c hc
    exact fun z => (w z).1 c hc.1 hc.2

end OAI.NumberTheory.Langlands.LatticeModifications.Anther
