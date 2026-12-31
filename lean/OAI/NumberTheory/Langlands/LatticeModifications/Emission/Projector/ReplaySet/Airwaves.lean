module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.ReplaySet.OnAir
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Crop
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Window
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.Broadcast
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Headwind
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.BookUtil

/-!
# Sampling a specialization
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

open Lab Topology

variable {K : Ac.{0}} [Tensor K] {I J : Type}
variable {D : Type} [AddCommGroup D] {e : D → Prop}
variable {x : Lot K I} {y : Lot K J}
variable {L : Type} {W : UFrame L} {A B : L → Type} {π : ∀ i, A i → I} {ρ : ∀ i, B i → J}
variable {u : Lot.Footage x W π} {v : Lot.Footage y W ρ}
variable [Serre.Available.{0}] {b : x.U.Branch y.U} {P : Projector x y b}

variable {c : ∀ i, (u.row i).U.Branch (v.row i).U}
variable {Q : ∀ i, Projector (u.row i) (v.row i) (c i)} {o : L → Prop}

variable {ι : Type} {M : Lab ι} {m : Seal.Mode}
variable {X : Screen x e M} {Y : Screen y e M}
variable {R : ∀ i, Screen (u.row i) e M} {S : ∀ i, Screen (v.row i) e M}

variable [SealLaw] [BookLaw] [Price.InitialAPI]

theorem ReplaySet.comm (h : ReplaySet P Q o)
    {f a b₀ r} {s : L → ℝ} {t : ∀ i, ((R i).sec m).C ⟶ ((S i).sec m).C}
    {d d' n n' w}
    (sale : P.Emits m X Y r f)
    (row : ∀ i, o i → (Q i).Emits m (R i) (S i) (s i) (t i))
    (left : u.Shows m X R a)
    (right : v.Shows m Y S b₀)
    (lim : Tendsto s W.f (𝓝 w)) (pos : 0 < w)
    (bx : (X.sec m).P.Bench d) (by' : (Y.sec m).P.Bench d')
    (sx : (u.listing m R).Stock n) (sy : (v.listing m S).Stock n')
    (ready : X.scene.Ready)
    (dense : X.scene.Dense m (u.toSeed e)) :
    CommSq f a b₀ ((u.listing m R).bup.send (v.listing m S).bup id t) := by
  have := sx.finite
  have pf : ∀ᶠ i in W.f, ((R i).sec m).Passport ((S i).sec m) (.id _) (s i) (t i) := by
    filter_upwards [h.good,sx.lot,sy.lot] with i hi bi ci
    exact (row i hi).passport bi.bench ci.bench
  have cheap := (Window.id ..).cheap sx sy lim pf
  obtain ⟨p⟩ := h.balance sale row left right cheap.via sy.inPrint.valid sy.inPrint.thin
  have l := (sale.passport bx by').comp right.toPassport
  have r := left.toPassport.comp (cheap.manifest lim pos pf)
  have adm : (v.listing m S).book.P.Admits M (.id _) := Chart.admits _ (Route.enters_id _)
  exact ⟨dense.unique ready
    (p := (v.listing m S).book.newPrice (.id _))
    (fun _ hz => m.complete (sy.inPrint.complete (adm.spec hz).mem))
    ⟨fun _ => l.shows_new bx sy.inPrint.bench adm,⟨p⟩⟩
    ⟨fun _ => r.shows_new bx sy.inPrint.bench adm,⟨Iso.refl _⟩⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector
