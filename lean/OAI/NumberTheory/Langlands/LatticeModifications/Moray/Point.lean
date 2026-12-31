module

public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Clear
public import OAI.NumberTheory.Langlands.LatticeModifications.Backdrop.Opals.Opal
public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainSignet
import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Auction

/-!
# Drawing a statutory receipt from raw point tests

This shows the Era hypothesis need not assume successful merger of
the points into a horizontal center, just suitable individual mints.
The point inputs are independent over a countable menu. We use the
finite-roster optimizer of Filigree.Auction at the fixed palette.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Moray

open Filigree Wall Supply KH Filter PIT
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {g : Rise l Unit} {y : ℕ → S.QuakeShape}
  {K : Set S.clock.Color} {t : Terrain l y} {f : Face} {j : ℕ}
  {A : WireSys B.N}

abbrev get (e : A.Emb o.sys) (R : B.Opals S A) : Ribbon o S := R.visit e

namespace Pantry

/-- Point receipts in the horizontal layer, along Tier 3. -/
def PointDraw (P : Pantry g) (D : Daylight S)
    (K : Set S.clock.Color) (t : Terrain l y) (f : Face) (j : ℕ) (v : S.FanMap)
    (e : A.Emb o.sys) : Prop :=
  ∃ (M : Type) (_ : Countable M) (s : Coffer g M)
      (ρ : M × Lift → B.Opals S A),
    (P.district D v).Cut s ∧
    ∀ {I : Type} {U : UFrame I} {d : Deck U} {u : Face}, Berth t f u d →
      ∀ {x b A n}, Tier d f 3 x A n → XP.Live f (P.rate D K) x b → 0 < b →
        ∀ m, WaxYears d (fun _ => t)
          ((s.mint m).fleck (fun _ => t) j) b
          (fun i => (get e (ρ m)) b (glyph d A i))

end Pantry

/-- Auxiliary facts needed to exercise PointDraw. -/
structure Lens (D : Daylight S) (r : Reservoir) (c : Census)
    (o : Outpost B) (l : S.Scope o.p) : Prop where
  bond : Bonded o D (c.emblem l)
  point {g : Rise l Unit} {P : Pantry g} {K y}
    {t : Terrain l y} {f j} :
    P.Gate r K t f j → ∀ v, P.PointDraw D K t f j v (.id _)
  diverges {g : Rise l Unit} {P : Pantry g} {K y} {t : Terrain l y} {f j} :
    P.Gate r K t f j → ∀ (_v : S.FanMap)
      {I : Type} {U : UFrame I} {d : Deck U} {u}, Berth t f u d →
      ∀ {x b A n}, Tier d f 3 x A n → XP.Live f (P.rate D K) x b → 0 < b →
        Tendsto (fun i => (glyph d A i).serial) U.f atTop

open Auction

omit [VelocityKit] in
private lemma fold (e : A.Emb o.sys) {w} {M : Type} (k : M → B.Cuts S A w)
    (p : Finset M) : e.app (p.sup k) = p.sup (fun m => e.app (k m)) := by
  classical
  induction p using Finset.induction_on with
  | empty => simp only [Finset.sup_empty]; exact e.app_bot
  | insert i p _ ih => rw [Finset.sup_insert, Finset.sup_insert,e.app_sup,ih]

lemma Pantry.PointDraw.serve [Serre.Available.{0}] {e : A.Emb o.sys}
    {D r c} {P : Pantry g} {v} (draw : P.PointDraw D K t f j v e)
    (gate : P.Gate r K t f j)
    (fuel : Fuel D r c o l) (kit : Lens D r c o l) :
    ∃ R : B.Opals S A, P.Clear D r K t f j v (get e R) := by
  obtain ⟨M,_,s,ρ,cut,point⟩ := draw
  obtain ⟨roll⟩ := avail (M × Lift)
  let a := P.district D v
  let k m := get e (ρ m)
  let bid b w := a.bid t b (fun m => k m b w)
  let R : B.Opals S A := fun b w =>
    if b = 0 then ⊥ else (roll.result w.serial (bid b w)).sup (fun m => ρ m b w)
  refine ⟨R, gate, ?_⟩
  intro I U d u age
  refine ⟨?_, M, s, fun m _ => k m, cut, ?_⟩
  · intro _ w
    change e.app (R 0 w) = ⊥
    simpa only [R, ite_eq_left rfl] using (e.app_bot (X := _))
  intro x b T n tier live pos
  have serial := kit.diverges gate v age tier live pos
  let w := glyph d T
  let keys (i : I) m := k m b (w i)
  have wax := point age tier live pos
  have live4 : XP.Live f (4*a.rate K) x b := by
    have p : 0 < a.rate K := P.rate_pos ..
    exact ⟨live.white,live.nonneg,live.le.trans (mul_le_mul_of_nonneg_right
      (show a.rate K ≤ _ by linarith) (Finset.sum_nonneg fun i _ => live.white.nonneg i))⟩
  have sale := roll.sold (b := fun i => bid b (w i)) serial
    (fun p _ ε => kit.bond (gate.campaign fuel age v) s cut tier live4 pos
      (fun m i => keys i m) wax p _ ε)
  obtain ⟨bal,inc⟩ :=
    District.from_sale (a := a) (w := w) (T := fun _ => t) (b := b) (k := keys)
      (v := fun i => get e R b (w i))
      sale (Eventually.of_forall fun _ => le_rfl)
      (Eventually.of_forall fun i => by
        change e.app (R b (w i)) = _
        dsimp only [R]
        rw [ite_eq_right pos.ne']
        exact fold e _ _)
  exact ⟨bal,fun m => ⟨inc m,wax m⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Moray

