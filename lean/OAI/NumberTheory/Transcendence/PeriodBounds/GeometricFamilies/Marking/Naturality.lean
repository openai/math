module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.ConnectingMaps
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.FiniteMaps
import OAI.NumberTheory.Transcendence.Deep.Artin.BETOps

/-!
# Map compatibilities

Applies the finite level sheaf maps of Harmony.
Uses/adapts this project throughout: cf.
`IteratedPeriods.Etale.LisseCohomology` and `IteratedPeriods.Etale.AdicTransport`, the earlier étale transport argument,
`Deep.Artin.BETOps`, `Lefschetz.Stiff`;
also related `PeriodRelations.Tame.TablesGeometry`.
-/

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.ConnectingMapLaws
open Cell OAI.NumberTheory.Transcendence.IteratedPeriods.Etale Arch Deep

variable {S : Scheme.{0}} {X Y : Cell (SFT S)} {i j : ℤ} {p : ℕ} [Fact p.Prime]

local notation "idC" => Sp.pt (RingHom.id ℂ)

private lemma accord [ArtinKit]
    {x : S.pt ℂ} {l : X.Leg (toGeomPt x)} {r : Y.Leg (toGeomPt x)}
    {b : (R : Type) → [Ring R] → X.HB x R i →ₗ[R] Y.HB x R j}
    {t : (l.cell.etTower p i).Hom (r.cell.etTower p j)}
    {op : (R : Type) → [CommRing R] → l.cell.HB idC R i →ₗ[R] r.cell.HB idC R j}
    (h : BETOp op t)
    (sq : ∀ (R : Type) [CommRing R] (v),
      op R (l.arrow.pullB R i (pt_idC x) v) = r.arrow.pullB R j (pt_idC x) (b R v)) :
    Accord l r b t where
  finite n v := (r.cart.bijective_pullB _ _ (pt_idC x)).injective <| by
    rw [← sq]
    exact (r.cart.relEB_stalk _).trans
      ((h.square n v).trans (congrArg (op _) (l.cart.relEB_stalk _).symm))
  integral v := (h.lim _).symm.trans (congrArg (r.cell.BETZ idC p j) (sq ℤ v))
  rational v := (h.rat _).symm.trans (congrArg (r.cell.BET idC p j) (sq ℚ v))

private lemma natural {hX : LisseCohomology X} {hY : LisseCohomology Y}
    {x y : S.GeomPt} {l : X.Leg x} {r : Y.Leg x} {l' : X.Leg y} {r' : Y.Leg y}
    {a : (l.cell.etTower p i).Hom (r.cell.etTower p j)}
    {b : (l'.cell.etTower p i).Hom (r'.cell.etTower p j)}
    {q : EtPath x y}
    (h : ∀ n : ℕ, ∃ F, (hX.sheets (p^n) i).Map (hY.sheets (p^n) j) F ∧
      (∀ v, F x (l.stalk _ _ v) = r.stalk _ _ (a.f n v)) ∧
      ∀ v, F y (l'.stalk _ _ v) = r'.stalk _ _ (b.f n v)) :
    (hY.transportTower p j r r' q).comp a = b.comp (hX.transportTower p i l l' q) := by
  refine ATower.Hom.ext fun n v => (r'.stalk (ZMod (p^n)) j).injective ?_
  obtain ⟨F,hF,hx,hy⟩ := h n
  change r'.stalk _ _ (hY.transportHet _ _ _ _ q (a.f n v)) =
    r'.stalk _ _ (b.f n (hX.transportHet _ _ _ _ q v))
  rw [← hY.transport_stalk, ← hx, ← hy, ← hX.transport_stalk]
  exact q.tr_map (hX.lisse _ _) (hY.lisse _ _) hF _

private lemma δ_tr {C : Type*} [Category* C] {X Y : Cell C} {B U : Type}
    [TopologicalSpace B] [TopologicalSpace U] {D : C ⥤ Betti.SpaceOver B} {s : C(U,B)}
    (f : X ⟶ Y) (R : Type) [Ring R] (e : i+1=j) (hX : X.Stiff D s)
    (hc : (cone f).Stiff D s) {u v : U} (q : Path.Homotopic.Quotient u v) (w) :
    hc.tr R j q (δS _ R f e w) = δS _ R f e (hX.tr R i q w) := by
  induction q with | mk q =>
    obtain ⟨a,rfl,-⟩ := hX.trPath_exists R i q w
    rw [Stiff.tr_path, evS_def, evS_def, δS_natS, δS_natS]
    exact hc.tr_path ..

private noncomputable abbrev eid (x : S.GeomPt) : x.Lift x.hom := ⟨𝟙 _, Category.id_comp _⟩

public theorem of_prerequisites [ArtinKit] [Harmony] : ConnectingMapLaws where
  pull_top f R _ i hX hY _ _ q v := (hX.pullS_tr R i hY q f v).symm
  connecting_top f R _ _ _ e hX hc _ _ q v := δ_tr f R e hX hc q v
  pull_ar {_ _ _ f} p _ i hX hY x y _ a b := natural fun n => by
    obtain ⟨_,hF,h⟩ := Harmony.pull f (p^n) i hX.toFiberGerms hY.toFiberGerms
    exact ⟨_,hF,h a.l.cart a.r.cart a.comm (eid x),h b.l.cart b.r.cart b.comm (eid y)⟩
  connecting_ar {_ _ _ f} p _ _ _ e hX hc x y _ a b := natural fun n => by
    obtain ⟨_,hF,h⟩ := Harmony.connecting f (p^n) e hX.toFiberGerms hc.toFiberGerms
    exact ⟨_,hF,h a.l.cart a.r.cart a.comm (eid x),h b.l.cart b.r.cart b.comm (eid y)⟩
  pull_cmp p _ i x a :=
    accord (BETOp_pullB idC p i a.g) fun R _ => a.comm.pullB R i (pt_idC x)
  connecting_cmp p _ _ _ e x a :=
    accord (BETOp_delta idC p a.g e) fun R _ => Along.δB_pullB R (pt_idC x) _ _ _ _ a.comm e

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.ConnectingMapLaws
