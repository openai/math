module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.FiniteMaps

/-!
# The finite level sheaf maps

Uses/adapts this project throughout. See especially `IteratedPeriods.Etale.FiberGerms`.
For pullback, that already essentially gives sheaf maps (over
the corresponding base map; take vertical map).
Here we check both pullback and connecting via squares.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Harmony
open Cell OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

variable {S T : Scheme.{0}} {u : T ⟶ S}
  {X Y : Cell (SFT S)} {A B : Cell (SFT T)}
  {f : X ⟶ Y} {g : A ⟶ B}
  {l : Along A X u} {r : Along B Y u}
  (hl : l.IsCart) (hr : r.IsCart)
  (sq : l.Comm r g f)
  {x : S.GeomPt} (t : x.Lift u)

include sq in
/-- The square for specialization to the stalk. -/
private lemma lift_sq :
    (hl.lift (X.bc _) t.hom t.fac).Comm (hr.lift (Y.bc _) t.hom t.fac) (bchMap x.hom f) g := by
  have h := (hr.isCart_lift (Y.isCart_bc _) t.hom t.fac).comm_vertLift_rcomp
    (hl.lift (X.bc _) t.hom t.fac) g
  have e := h.trans' sq _ t.fac
  rw [hl.lift_comp', hr.lift_comp'] at e
  rwa [← e.unique (Along.comm_bc ..) (Y.isCart_bc _)]

variable (R : Type) [Ring R] (i : ℤ)

private abbrev readPull (f : X ⟶ Y) (x : S.GeomPt) :
    Y.relHet R i x →ₗ[R] X.relHet R i x :=
  pullEX (SFT.forget _) R i (bchMap _ f)

include sq in
private lemma readPull_germ (a) :
    readPull R i f x (hr.germHet _ _ t a) =
      hl.germHet _ _ t (pullEX (SFT.forget _) _ _ g a) :=
  (lift_sq hl hr sq t).pullHet R i a

variable {i} {j : ℤ} (e : i+1=j)

private lemma cone_cart (f : X ⟶ Y) (u : T ⟶ S) :
    (Along.cone _ _ _ _ (Along.comm_bc u f)).IsCart :=
  (X.isCart_bc _).cone (Y.isCart_bc _) _

private abbrev readDelta (f : X ⟶ Y) (x : S.GeomPt) :
    X.relHet R i x →ₗ[R] (cone f).relHet R j x :=
  ((cone_cart f x.hom).stalkHet _ _).toLinearMap ∘ₗ
    δEX (SFT.forget _) R (bchMap _ f) e

private lemma readDelta_germ (a) :
    readDelta R e f x (hl.germHet _ _ t a) =
      (hl.cone hr sq).germHet _ _ t (δEX (SFT.forget _) _ g e a) := by
  refine (congrArg ((cone_cart f x.hom).stalkHet R _)
    (Along.δEX_pullHet R (lift_sq hl hr sq t) e a)).trans ?_
  refine (cone_cart f x.hom).stalkHet_pull R _ (hl.cone hr sq) t _ ?_ _
  rw [← Along.comp'_base _ _ _ t.fac, Along.cone_comp']
  simp

private lemma good_germ (hX : FiberGerms X) (m : ℕ) [NeZero m] (i : ℤ)
    (U : S.EtChart) {A : Cell (SFT U.left)} {l : Along A X U.hom}
    (hl : l.IsCart) (a : A.Het (ZMod m) i) :
    (hX.sheets m i).Good (U := U) (fun _ t => hl.germHet _ _ t a) :=
  (hX.chart_good m i U ((hl.lift (X.bc _) _ (Category.id_comp _)).pullHet _ _ a)).congr
    (fun _ t => hl.germHet_step _ _ (X.isCart_bc _) _ (hl.lift_base ..) t t (Category.comp_id _) _)

public theorem of_prerequisites : Harmony where
  pull {S X Y} f m _ i hX hY := by
    refine ⟨readPull _ i f, ?_, fun hl hr sq _ t => readPull_germ hl hr sq t _ i⟩
    apply (hY.basis m i).map
    rintro U _ ⟨a,rfl⟩
    exact (hX.chart_good m i U _).congr fun _ t =>
      (readPull_germ (X.isCart_bc _) (Y.isCart_bc _) (Along.comm_bc _ f) t _ i a).symm
  connecting {S X Y} f m _ _ _ e hX hc := by
    refine ⟨readDelta _ e f, ?_, fun hl hr sq _ t => readDelta_germ hl hr sq t _ e⟩
    apply (hX.basis m _).map
    rintro U _ ⟨a,rfl⟩
    exact (good_germ hc m _ U (cone_cart f _) _).congr fun _ t =>
      (readDelta_germ (X.isCart_bc _) (Y.isCart_bc _) (Along.comm_bc _ f) t _ e a).symm

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Harmony
