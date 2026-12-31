module

public import OAI.NumberTheory.Langlands.LatticeModifications.Poster
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Dresser
public import OAI.NumberTheory.Langlands.LatticeModifications.Warehouse.Equip
public import OAI.NumberTheory.Langlands.LatticeModifications.Install
public import OAI.NumberTheory.Langlands.LatticeModifications.Tailor.Conductive
import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress.Sew
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Podium.Charter
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Conductive

/-!
# Credentialing looks

Criteria for the two horizontal cases.

* Rank look on an independent foreground with the specified rank.
  Any choice of rank dress.
* Width look at any actual venue with Palace kit.

The rank-look hypotheses themselves follow already from existence of
an embedding into any actual venue, by a rank identity for tailors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticIntersections Arith WireSys Couture

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

lemma Tailor.rank_of_staffed
    {B : Backdrop} {Y : WireSys B.N} {z : Tailor Y} {g : Foundry B S}
    {s : g.Shop} (h : (z.actor s).Staffed) :
    Y.op.mass = g.rank := by
  funext A
  obtain ⟨v⟩ := z.a.nonempty
  calc
    _ = (z.port v).sys.mass A := by
      have r := ((z.special v).rk_sp (⊤ : Y.op.pred A)).symm
      rw [SpMap.sp_top] at r
      exact r
    _ = z.a.B.rank (z.wire A) := ((z.port v).mass_eq A).trans (z.a.rank v _)
    _ = _ := h.rank _

variable [HaveSun]

namespace Warehouse

/-- The category-system credentials at the warehouse. -/
structure Silk (W : Warehouse S) (X : WireSys W.bg.N) : Prop where
  independent : X.Independent
  mass : X.op.mass = W.foundry.rank

variable {W : Warehouse S} {X Y : WireSys W.bg.N}

lemma Silk.of_emb (y : W.Silk Y) (e : X.Emb Y) : W.Silk X := by
  let := y.independent
  exact ⟨e.independent, (funext (e.op.mass_eq ·)).trans y.mass⟩

lemma Silk.hasDress [Dresser] [W.Equipped] (s : W.Silk X) :
    Nonempty (RankDress X.op W.M) := by
  let := s.independent
  exact RankDress.produce s.mass W.official.transverse W.small (PackOn.cofinal _ W.rich)

variable [Reamp.{0}]

lemma Silk.conductive (s : W.Silk X) (d : RankDress X.op W.M) :
    (W.hall.look d).y.Conductive := by
  let := s.independent
  exact d.conductive ..

lemma Silk.keyed [W.Equipped] (s : W.Silk X) (d : RankDress X.op W.M) :
    W.hall.Keyed (W.hall.look d) where
  key := W.official.key (s.conductive d)
    (d.staffed _ _ _ W.foundryReady.on s.mass W.routes.seedBank W.routes.testBank
      W.routes.seed_test W.routes.spareBank)
  seed := le_rfl

end Warehouse

namespace Palace

variable [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable (W : Palace S) (p : Nat.Primes) (e : (W.B.prime p).Eval)

lemma poster_conductive (w : ℝ) : (W.poster p e w).y.Conductive :=
  (W.windowIssuer p e).conductive

lemma poster_keyed [W.Equipped] [W.Installed] (w : ℝ) :
    W.hall.Keyed (W.poster p e w) where
  key := by
    have h : (W.venue p e).Charter W.shop :=
      ⟨W.foundryReady, W.official, (W.fit p e).rent, (W.fit p e).aligned⟩
    exact h.key (W.windowIssuer p e)
  seed := by
    change (W.knobAll p e).ρ.region (W.routes.place seedLane) ≤ (W.venue p e).seed
    rw [(W.fit p e).serves.region, (W.fit p e).seed]
    exact inf_le_right

lemma silk_actual [W.Equipped] [W.Installed] :
    W.Silk (W.act p e).outpost.sys :=
  ⟨(W.poster_conductive p e 1).independent,
    Tailor.rank_of_staffed (W.poster_keyed p e 1).key.shiny.toStaffed⟩

end Palace

end OAI.NumberTheory.Langlands.LatticeModifications
