module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Matte
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Speaker

/-!
# Transferring painted etches

A painted surface records primitive loom prices on the valuation
set together with guard liabilities. They survive transfers carrying
fee realizations even without total equivariance (e.g., retagging).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory Ordnance

variable {R : Roster} {S : Shape R} {O P : Layer S}
variable {X : Farm O} {Y : Farm P}
variable {Z B I : Type*}

namespace Farm
variable (X)

abbrev Surface := EPicR X.special.gd
abbrev Skin := X.param.Touch

def Dye (px : X.Skin → ℝ) (zone : Set X.Skin) (L : X.Surface) : Prop :=
  ∃ d : VDivR X.param, RealCoeff.Rational d ∧
    (∀ x : X.Skin, x.eval d = px x) ∧
    (∀ x ∈ zone, Mild x (L - X.cl d) ∧ Mild x (-(L - X.cl d)))

variable {X}
def Paint (w : Bean Z B I) (π : X.Skin → Z) (L : B → X.Surface) : Prop :=
  ∀ b i, X.Dye (fun x => w.x (π x) b i) {x | w.Guard (π x) b i} (L b)

end Farm

lemma Loom.Works.paint [LinearOrder I] {w : Loom X B I} {l r a} (h : w.Works l r a)
    (clear : Y.Clear) (f : Y.Map X) (u : f.Level) (sh : w.Shines f.map) :
    Farm.Paint w.toBean (f.drop u)
      (fun b => EPicR.pull f.special.gdMap (l.horiz b)) := by
  intro b i
  simp only [h.eval]
  exact (h.etched b i).polish clear f u (sh b i)

variable {T U : Trait S} {M : Model O T} {N : Model P U}

namespace Model.Map
variable (f : N.Map M) (u : f.layer.e = 1)

def coat : M.farm.Surface →ₗ[ℝ] N.farm.Surface := EPicR.pull f.special.gdMap

lemma sense (y) :
    (f.probe u y).center = ptMap f.map y.center := by
  unfold Parameter.Touch.center ValEnv.center
  erw [ptMap_point]; rfl

lemma mild {y} {L}
    (h : Farm.Mild (f.probe u y) L) : Farm.Mild y (f.coat L) := by
  intro x hx
  apply GD.weakAt_pull f.special.gdMap x
  apply h
  rw [sense]
  have eq : f.special.map ≫ M.farm.spIncl = N.farm.spIncl ≫ f.map := f.comm
  erw [← ptMap_comp,eq,ptMap_comp]
  exact hx.map (continuous_ptMap f.map)

def Porous : Prop :=
  ∀ {d}, RealCoeff.Rational d →
    ∃ e, RealCoeff.Rational e ∧ N.farm.cl e = f.coat (M.farm.cl d) ∧
      ∀ y, y.eval e = (f.probe u y).eval d
end Model.Map

variable {w : Bean Z B I}
lemma Farm.Paint.transfer {π : M.farm.Skin → Z} {L} (p : Paint w π L)
    {f : N.Map M} {u} (pay : f.Porous u) :
    Paint w (fun y => π (f.probe u y)) (fun b => f.coat (L b)) := by
  intro b i
  obtain ⟨d,rat,e,h⟩ := p b i
  obtain ⟨c,r,eq,ec⟩ := pay rat
  refine ⟨c,r,fun y => (ec y).trans (e _),?_⟩
  rw [eq,← map_sub, ← map_neg]
  intro y hy
  exact (h _ hy).imp (f.mild u) (f.mild u)

section
variable {A : Ordnance S} {X Y : A.Rig}

lemma Ordnance.Rig.Arrow.porous (a : X.Arrow Y) (k : A.Klavier) :
    a.map.Porous a.unit :=
  fun {_} rd => ⟨_,(k.ok a).rational rd,(k.ok a).cl _, fun _ => a.eval_drop ..⟩

lemma Farm.Paint.on {π : X.Fingers → Z} {L} (p : Paint w π L)
    (k : A.Klavier) (a : X.Arrow Y) :
    Paint w (fun y => π (a.drop y)) (fun b => a.chime (L b)) :=
  p.transfer (a.porous k)
lemma Farm.Dye.etch {px : X.Fingers → ℝ} {zone L} (h : X.farm.Dye px zone L)
    (k : A.Klavier) {u} (pos : 0 < u) :
    (X.till u).Etch (X.hangs L) (fun x => px x / u) zone := by
  obtain ⟨d,rd,e,h⟩ := h
  have p : (fun x => px x / u) = X.note u d := by
    ext x; rw [Rig.note_apply,e]
  rw [p]
  refine ⟨k.paid pos rd,.of_forall fun i y hz => ?_⟩
  rw [k.fc_note pos,Rig.hangs_apply,Rig.hangs_apply,← map_sub,← map_neg]
  let a := i.val.prompt i.property
  exact (h _ hz).imp (a.map.mild a.unit) (a.map.mild a.unit)

lemma Farm.Paint.etch {π : X.Fingers → Z} {L} (p : Paint w π L)
    (k : A.Klavier) {u} (pos : 0 < u) :
    w.Etched (X.till u) π u (fun b => X.hangs (L b)) :=
  fun b i => (p b i).etch k pos

end
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
