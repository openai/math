module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Richer
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Auction
public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainSignet

/-!
Actual KH activation: optimizing the finite mint span.
For each mint candidate we take the standard Point choice via signet,
using just Sigil word data.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Filter Supply PIT KH
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}

variable {g : Rise l Unit} {a : District g} {D : Daylight S} {H : Legend.Patch l}
  {I : Type} {U : UFrame I} {y : ℕ → S.QuakeShape} {T : I → Terrain l y}
  {d : Deck U} {j : ℕ} {F' f : Face} {K : Set S.clock.Color}
  {x : Qty} {b : ℚ} {A : I → Tokens} {n : I → Marker}

def home (w : Sigils) := w.forget.face.slots.sup id

/-- Actual yearly receipt on one mint. -/
def Sprig.slip (o : Outpost B) {l : S.Scope o.p} {g : Rise l Unit}
    (s : Sprig g) (t : Terrain l y) : Ribbon o S :=
  fun b w => Terrain.signet o t s.blot (s.onYear t (home w)) b w

def Moving (o : Outpost B) {l : S.Scope o.p} (D : Daylight S)
    (H : Legend.Patch l) : Prop :=
  ∀ {g : Rise l Unit} {a : District g}
    {I : Type} {U : UFrame I} {y} {d : Deck U} {T : I → Terrain l y} {F' f j K},
    Campaign a D H d T F' f j K →
    ∀ {x b A n}, Tier d f 3 x A n → XP.Live f (a.rate K) x b → 0 < b →
      Tendsto (fun i => (glyph d A i).serial) U.f atTop ∧
      ∀ s : Sprig g, Candle a.Y s →
        WaxYears d T (s.fleck T j) b (fun i => s.slip o (T i) b (glyph d A i))

namespace Clerk
open Auction

variable (o : Outpost B) {l : S.Scope o.p} {g : Rise l Unit}
  {M : Type} (a : District g) (s : Coffer g M) (r : Roll (M × Lift))

def office (t : Terrain l y) : Ribbon o S :=
  fun b w =>
    let k := fun m => (s.mint m).slip o t b w
    if b = 0 then ⊥ else (r.result w.serial (a.bid t b k)).sup k

lemma office_zero (t : Terrain l y) (w) : office o a s r t 0 w = ⊥ :=
  by simp [office]

end Clerk

open Auction Clerk

theorem sells (up : FinUp D o l) (tp : Temperate o D H)
    (mv : Moving o D H) : Sells o D H := by
  intro g a sound
  obtain ⟨M,_,s,cut⟩ := sound.hasMint
  obtain ⟨r⟩ := avail (M × Lift)
  refine ⟨fun t => office o a s r t, fun t => office_zero o a s r t, ?_⟩
  intro I U y d T F' f j K hc
  refine ⟨fun _ _ => office_zero .., M, s, (fun m i => (s.mint m).slip o (T i)),
    cut, ?_⟩
  intro x b A n tier live pos
  let w := glyph d A
  let k i m := (s.mint m).slip o (T i) b (w i)
  let v i := office o a s r (T i) b (w i)
  let bid i := a.bid (T i) b (k i)
  obtain ⟨ser,move⟩ := mv hc tier live pos
  have wax m := move _ (s.candle cut m)

  have p := sound.pos K
  have sale := r.sold (b := bid) ser
    (hc.upper up tp p (by linarith) tier live pos s.mint (s.earns cut)
      (hc.morning cut p (by linarith)) (fun m i => k i m) wax)
  obtain ⟨bal,inc⟩ := District.from_sale (T := T) (b := b) (a := a) (k := k) (v := v)
    sale (Eventually.of_forall fun _ => le_rfl)
    (Eventually.of_forall fun _ => ite_eq_right pos.ne')
  exact ⟨bal,fun m => ⟨inc m,wax m⟩⟩

theorem oriel [Serre.Available.{0}] (up : FinUp D o l)
    (tp : Temperate o D H) (ab : Abundant o D H) (mv : Moving o D H) :
    Oriel o D H :=
  ⟨shrine up tp ab, sells up tp mv⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
