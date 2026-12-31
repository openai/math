module

public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway.Nexus
public import OAI.NumberTheory.Langlands.LatticeModifications.Poster
public import OAI.NumberTheory.Langlands.LatticeModifications.Install
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ResizeCore

/-!
# Resizing in the horizontal era

Day tickets issue not just on the seed lane. License of the
rank-horizontal-source angle supplies support for resizing at any
infinite lane; simultaneous for the era.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway

open WireSys Emission Filter

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op} {g : Foundry B S}
  {X Y : WireSys B.N}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable [Reamp.{0}] [Serre.Available.{0}]


section
variable {h : Hallway M g} {d : RankDress X.op M} {w : J → Look M Y}
  {b : U.Branch V} {p : Route I J X Y}

theorem Done.adjusts_of (e : h.Done d b w p)
    (s : Ω.Routes) (t : (h.years w).Streets)
    (le : ∀ j l, (w j).shine.ρ.region (s.place l) ≤ (t j).place l) :
    (h.shift d b w p).Adjusts (fun _ => s) t :=
  e.mono fun _ bake l ne _ _ ok =>
    (bake.printed.ticket _ _ ok).issues₂
      (d.course_guards _ _ _ _ _ _ _ _ (Eventually.of_forall fun j => le j l))
      (Eventually.of_forall fun j => (t j).bank ne.nonempty)

theorem Done.adjusts {r : RankDress Y.op M}
    (e : h.Done d b (fun _ => h.look r) p) (s : Ω.Routes) :
    (h.shift d b (fun _ => h.look r) p).Adjusts (fun _ => s) (fun _ => s) :=
  e.adjusts_of _ _ fun _ _ => le_rfl

end

open ArithmeticIntersections Arith

theorem Done.adjusts_poster
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    {W : Palace S} [W.Installed]
    {X : WireSys W.bg.N} {d : RankDress X.op W.M}
    {q : Nat.Primes} {a : (W.B.prime q).Eval}
    {b : U.Branch V} {w : J → ℝ} {p : Route I J X (W.act q a).outpost.sys}
    (e : W.hall.Done d b (W.poster q a ∘ w) p) :
    (W.hall.shift d b (W.poster q a ∘ w) p).Adjusts
      (fun _ => W.routes) (fun _ => W.highway q a) :=
  e.adjusts_of _ _ fun _ l => ((W.fit q a).serves.region l).le.trans inf_le_right

end OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway
