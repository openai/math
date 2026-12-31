module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Also

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance.Dessert

open _root_.CategoryTheory AG Space Mint

variable {R : Roster} {S T : Shape R}

open Lamp Canal
variable {A : Ordnance S} {B : Ordnance T}
  {σ τ : Type} [Finite σ] [Finite τ] {F : A.Edition τ}

/-- Computing a loaded term on a chamber rig, at specified scan. -/
def Loads {r : Reed S} (p : Scan A.D r) {E : A.Edition σ} {X : A.Cell r.layer}
    (x : (E.q X).desk.Script) {Z : A.Rig} (y : (E.q Z.cell).desk.Script) :=
  ∃ a, Turns p a ∧ Pushes ⟨.id, (a : X.Arrow Z.cell).transplant.fee⟩ x y

lemma pushes_leg {x : B.Quote σ} {y : A.Quote τ} {r f} (k : x.Leg y r f)
    (s : x.q.desk.Script) :
    Pushes (⟨f,k.map.fee⟩ : x.q.Map y.q) s (k.hom.script s) := by
  have e : (⟨f,k.map.fee⟩ : x.q.Map y.q) = k.map := Counter.Map.ext k.base.symm rfl
  rw [e]
  exact ⟨k.good,y.healthy,rfl⟩

variable {Y : A.Rig} {y : F.chart.shelf.Active Y}

lemma Straight.loaded [ScanAPI R] (body : A.Body)
    {r : Reed S} (v : r.Valid) {E : A.Edition σ} {X : A.Cell r.layer} {p : Scan A.D r}
    {s : Tray E X} {t : Tray F Y.cell} {g}
    (h : Straight (dew p) Y.r.scan g s t)
    {Z : A.Rig} {z : E.chart.shelf.Active Z}
    {w : (E.q Z.cell).desk.Script} (hw : Loads p s.script w)
    {rel} (k : (E.chart.quote Z z).Leg (F.chart.quote Y y) rel g)
    (b : Z.Arrow Y) (e : k.map.fee = b.transplant.fee) :
    k.hom.script w = t.script := by
  obtain ⟨a,u,p⟩ := hw
  have r := (h.also body v (u.next b)).price
  rw [Cell.Arrow.transplant_trans] at r
  have pk := pushes_leg k w
  rw [e] at pk
  exact (p.trans pk).uniq r

lemma Across.loaded [ChartedAPI R.k]
    {r : Reed T} {E : (mate A B).Edition σ} {X : (mate A B).Cell r.layer}
    {p : Scan A.D r} {s : Tray E X} {t : Tray F Y.cell}
    {L : Layer S} {M : Model L A.T} {U : Space R.k} {src : U ⟶ M.space} {n : ℕ}
    {P : Arch M (.plain T n) B.T src} {dot c} {g : Chord (mate A B) σ A τ}
    (pass : Passage E.chart F.chart g c)
    (h : Across P dot c (dew p) Y.r.scan g.width s t)
    {Z : (mate A B).Rig} {z : E.chart.shelf.Active Z}
    {w : (E.q Z.cell).desk.Script} (hw : Loads p s.script w)
    {k : Sail g z y} (m : Meridian c k) :
    k.hom.script w = t.script := by
  obtain ⟨a,u,p⟩ := hw
  have := pass.probed
  exact (p.trans (pushes_leg k w)).uniq
    (h.also pass.flows (Traces.low m Z.nice.toValid (turns u)))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert
