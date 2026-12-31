module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Icicle
public import OAI.NumberTheory.Langlands.LatticeModifications.Radiant
public import OAI.NumberTheory.Langlands.LatticeModifications.WageShelfLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Glaze
import OAI.NumberTheory.Langlands.LatticeModifications.CrownVault

/-!
Freeze after preparing -- combine the upper and lower bounds.
Readout comparisons of actual slate are in Glaze.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Kettle
open AG Space Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}

open Link Campaign
attribute [local instance_reducible] Roster.duo Spark.diadem

variable {L : Patch l} {h : L.Fit} {s : Spark l} {m : ℕ}
variable [GenericKit.{0}] {N : LabelKit} {R : RateAtlas N} [Serre.Available.{0}]
/-- Radiant provides first conjunct, shelf law second. -/
def Permit (f : Fleet R p) (k : Crown (s.diadem h m)) : Prop :=
  ∀ {I : Type} {y} {U : UFrame I} [U.CI] {r : Station I l y} {a : Badges} {d δ}
    (g : L.Around d δ r a) (T : f.Round I) {P},
    r.Valid U a → s.v ≤ d → r.Live U P a →
    ∀ (v : Viewport U), (∀ i, v.width i = 1) →
    ∀ valid, let Q := (r.capsule T.D (f.gears S.chassis) P a).dialTone valid v
    let G := g.guard h
    (∀ X hx, (k.lamp X (G.tags r.v0)).Warrant r a v Q (G.watcher r.v) (G.watcher_views _)
      (k.price X hx (h.rise.twin.split (G.fresco r.s0 r.x P a)))) ∧
    Q.Shelf (r.Home U a) (r.s0.wage r.x P a)

open Filter

theorem freeze [WarrantLaw.{0,0}] {f : Fleet R p} {k : Crown (s.diadem h m)}
    (permit : Permit f k) : Icicle f k := by
  intro fan w O hh J b K _ _ M dial a depth D fee _ ha hs hd hd' bo coffee
  have policy := k.epoch.armed.policy
  have : Nonempty (s.diadem h m).A.Rig := policy.inhabited
  have : IsDirectedOrder (s.diadem h m).A.Rig := by
    constructor
    intro X Y
    obtain ⟨Z,u,v⟩ := policy.upper X Y
    exact ⟨Z, Ordnance.bunker_below.mp u, Ordnance.bunker_below.mp v⟩
  obtain ⟨X,hX⟩ := coffee.exists
  have hx := k.ordinary (fun _ => h.ordinary) X
  intro e nn nn' z δ hδ I y U _ r A T hr g _ v vw del c valid
  let G := g.guard h
  let P := del.keep
  have live : r.Live U P A := fun _ _ b _ =>
    del.endless b (del.warm (sub_nonneg.mpr ha.2.le) (hδ.trans_lt hd') b)
  obtain ⟨war,shelf⟩ := permit g T hr hs live v vw valid
  have feeEq : k.price X hx (h.rise.twin.split (G.fresco r.s0 r.x P A)) =
      X.farm.hrz (g.heat h P) := by
    rw [Rise.Dye.price_def, (k.valid X hx).quiet, map_zero, add_zero]
    · rfl
    · exact fun _ hn => (hn h.ordinary).elim
  have warrant := war X hx
  erw [feeEq] at warrant
  have warm := bo hr hδ g del
  apply glaze g hs hr warm _ hX z nn nn'
  refine ⟨warrant.proper, warrant.upper (Watcher.home ..), ?_, ?_⟩
  · have cost : r.s0.sigma A * (k.crop X).gross (X.farm.hrz (g.heat h P)) = r.s0.wage r.x P A := by
      rw [← feeEq, k.gross_split, Schedule.wage, ← Finset.prod_attach A.slots, Finset.attach_eq_univ]
      congr 1
      exact Fintype.prod_equiv G.index _ _ (fun _ => rfl)
    rw [← cost] at shelf
    exact shelf
  · apply k.epoch.armed.width
    have hw := warm.partialWidth.add_full (h.duo.valid_principal.smul hd)
    rwa [sub_add_cancel] at hw

end OAI.NumberTheory.Langlands.LatticeModifications.Kettle
