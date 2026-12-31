module

public import OAI.NumberTheory.Langlands.Low.Gear
public import OAI.NumberTheory.Langlands.Cloud.ThroughCloud
public import OAI.NumberTheory.Langlands.Wires.Running.RunPP

/-!
# A door between through and passive windows

Even when lifts of arbitrary passive cuts aren't available, we can have
a dictionary between active empty-support cuts and *some* passive cuts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

open scoped Ac

variable [Wires.ExtensionKit.{0,0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]

/-- Data of this dictionary, with PP operations, cylinders,
change-of-width operations, scalar and rectangle compatibility. -/
structure Door (D : Cloud) [D.Central] (F : TFun D.N (FB C)) where
  Pair {d} (hd : 0 < d) {X} : Sb (win d (F X)) → Sb (D.W.eval d X) → Prop
  free_iff {d} (hd : 0 < d) {X} (a : Sb (D.W.eval d X)) :
    D.R.SupportsSb ⊥ a ↔ ∃ u, Pair hd u a
  size {d hd X u} {a : Sb (D.W.eval d X)} : Pair hd u a → (len D.C).sb a = (len C).sb u
  top {d} (hd : 0 < d) (X) : Pair hd ⊤ (⊤ : Sb (D.W.eval d X))
  bot {d} (hd : 0 < d) (X) : Pair hd ⊥ (⊥ : Sb (D.W.eval d X))
  sup {d hd X u v} {a b : Sb (D.W.eval d X)} :
    Pair hd u a → Pair hd v b → Pair hd (u ⊔ v) (a ⊔ b)
  inf {d hd X u v} {a b : Sb (D.W.eval d X)} :
    Pair hd u a → Pair hd v b → Pair hd (u ⊓ v) (a ⊓ b)
  push {d hd X Y u} {a : Sb (D.W.eval d X)} (f : Mor X Y) :
    Pair hd u a → Pair hd (((eval F d).map f).push u) (((D.W.eval d).map f).push a)
  pull {d hd X Y u} {a : Sb (D.W.eval d Y)} (f : Mor X Y) :
    Pair hd u a → Pair hd (((eval F d).map f).pull u) (((D.W.eval d).map f).pull a)
  cyl {d hd X u} {a : Sb (D.W.eval d X)} (Y) :
    Pair hd u a → Pair hd ((port F hd).cyl Y u) (D.R.cyl Y a)
  down_push {c d X u} {a : Sb (D.W.eval d X)} (hc : 0 < c) (le : c ≤ d) :
    Pair (hc.trans_le le) u a → Pair hc ((down _ le).push u) ((D.W.down le X).push a)
  down_pull {c d hc X u} {a : Sb (D.W.eval c X)} (le : c ≤ d) :
    Pair hc u a → Pair (hc.trans_le le) ((down _ le).pull u) ((D.W.down le X).pull a)
  tau_graph {d} (hd : 0 < d) (s) (X) :
    Pair hd ((eval F d).graphSb (tau s _))
      ((D.W.eval d).graphSb (tau s (D.W.eval d X)))
  product {d hd T X Y} (f : Mor (D.W.eval d T) (D.W.eval d X))
      {u} {v : Sb (win d (F Y))} {b z} :
    Pair hd u f.range → Pair hd v b →
    Pair hd ((gadget F hd).rectangle (⊤ : Sb (win d (F T))) v) z →
    Pair hd ((gadget F hd).rectangle u v) (((D.R.activeAt d).wr f Y).push z)

namespace Door

open LatticeModifications

variable {D : Cloud} [D.Central] {F : TFun D.N (FB C)}
  (L : Door D F) {d : ℝ} {X Y : D.N}

/-- Recognized passive cut. -/
def On (hd : 0 < d) (u : Sb (win d (F X))) : Prop := ∃ a, L.Pair hd u a

/-- Translate a recognized passive cut to active. -/
def cut (hd : 0 < d) (u : Sb (win d (F X))) : Sb (D.W.eval d X) :=
  Classical.epsilon (L.Pair hd u)

/-- Translate an empty-support active cut to passive. -/
def back (hd : 0 < d) (a : Sb (D.W.eval d X)) : Sb (win d (F X)) :=
  Classical.epsilon (fun u => L.Pair hd u a)

lemma on_top (hd : 0 < d) (X) : L.On hd (⊤ : Sb (win d (F X))) := ⟨_,L.top hd X⟩

lemma on_bot (hd : 0 < d) (X) : L.On hd (⊥ : Sb (win d (F X))) := ⟨_,L.bot hd X⟩

variable {L} {hd : 0 < d} {u v : Sb (win d (F X))} {a : Sb (D.W.eval d X)}

lemma Pair.on (h : L.Pair hd u a) : L.On hd u := ⟨_,h⟩

lemma Pair.free (h : L.Pair hd u a) : D.R.SupportsSb ⊥ a := (L.free_iff hd a).mpr ⟨_,h⟩

lemma On.pair (h : L.On hd u) : L.Pair hd u (L.cut hd u) := Classical.epsilon_spec h

lemma On.sup (hu : L.On hd u) (hv : L.On hd v) : L.On hd (u ⊔ v) :=
  (L.sup hu.pair hv.pair).on

lemma On.inf (hu : L.On hd u) (hv : L.On hd v) : L.On hd (u ⊓ v) :=
  (L.inf hu.pair hv.pair).on

lemma On.push (hu : L.On hd u) (f : Mor X Y) :
    L.On hd (((eval F d).map f).push u) :=
  (L.push f hu.pair).on

lemma On.pull (hu : L.On hd u) (f : Mor Y X) :
    L.On hd (((eval F d).map f).pull u) :=
  (L.pull f hu.pair).on

lemma On.cyl (hu : L.On hd u) (Y : D.N) :
    L.On hd ((port F hd).cyl Y u) :=
  (L.cyl Y hu.pair).on

variable (L)

lemma pair_back (hd : 0 < d) (h : D.R.SupportsSb ⊥ a) : L.Pair hd (L.back hd a) a :=
  Classical.epsilon_spec ((L.free_iff hd a).mp h)

/-- The recognized passive cuts are a shelf. -/
@[instance_reducible] def shelf (hd : 0 < d) : Mirror.Shelf (gear F hd).c where
  sal := L.On hd
  top := L.on_top hd
  bot := L.on_bot hd
  sup := On.sup
  inf := On.inf
  map f _ h := h.push f
  comap f _ h := h.pull f
  wr h := h.cyl

end Door
end OAI.NumberTheory.Langlands.Low
