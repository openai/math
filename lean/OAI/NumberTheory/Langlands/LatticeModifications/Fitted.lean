module

public import OAI.NumberTheory.Langlands.BenchLiberate
public import OAI.NumberTheory.Langlands.Porthole.Core
public import OAI.NumberTheory.Langlands.TensorPP.Controller
public import OAI.NumberTheory.Langlands.Sq.Sq
import OAI.NumberTheory.Langlands.Sq.SqBasic

/-!
# Portholes at observations

The raw ingredients for transferring arithmetic coefficients: an eye
(an observation of a bench) equipped with the predicate-level structure
(cylinders and supports for all subobjects).

* `Eye.Fitted` is the extra structure;
* `Socket` bundles it with the observation.
* `Armor`: a bench with a jointly faithful family of observations.
* `Eye.Backlit`: richness and wiring span.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {B : Bench} {H : Heart}

namespace Bench.Eye

variable (e : B.Eye H)

/-- Cylinders and supports. -/
structure Fitted where
  port : Porthole e.eval
  ctrl : port.ten.Controller B.S
  wr {X Y} (f : Mor (e.eval X) (e.eval Y)) (Z : B.N) :
    port.active.wr f Z = e.active.wr f Z
  move (m : B.S.Move) {X Y} (f : Mor (e.eval X) (e.eval Y)) :
    ctrl.stored.move m f = e.store.move m f

/-- At the width of observation, wires are rich and span. -/
structure Backlit : Prop where
  rich : e.Rich
  spans (Y : H.C) : ∃ X, Nonempty (Sq (e.eval X) Y)

theorem Backlit.cover {e : B.Eye H} (h : e.Backlit) (Y : H.C) :
    ∃ X, ∃ f : Mor (e.eval X) Y, f.Epic := by
  obtain ⟨X,⟨q⟩⟩ := h.spans Y
  obtain ⟨g,hg⟩ := h.rich.columns q.hi q.hi.incl
  have he : g.Epic := by
    rw [Mor.epic_iff_range]
    apply q.hi.incl_monic.push_injective
    rw [← Mor.range_seq, hg, Mor.push_top]
  exact ⟨_,_,he.seq q.proj_epic⟩

theorem Backlit.enclose {e : B.Eye H} (h : e.Backlit) (Y : H.C) :
    ∃ X, ∃ f : Mor Y (e.eval X), f.Monic := by
  obtain ⟨X,f,hf⟩ := h.cover Y
  obtain ⟨g,hg⟩ := h.rich.rows f.ker f.ker.proj
  rw [Sb.ker_proj] at hg
  obtain ⟨a,ha⟩ := hf.exists_desc _ hg.ge
  refine ⟨_,a, Mor.monic_iff_ker.mpr (hf.pull_injective ?_)⟩
  rw [← Mor.ker_seq, ha, hg, Mor.pull_bot]

namespace Fitted

variable {e} (p : Fitted e)

@[simp] theorem w : p.port.W = e.scale := by
  rw [← p.port.unit, len_eval, Bench.rank_unit, mul_one]

@[simp] theorem rank (X : B.N) : p.port.rank X = B.rank X := by
  rw [Porthole.rank, w, len_eval, mul_div_cancel_left₀ _ e.scale_pos.ne']


variable {X Y : B.N}

theorem supports_graph_iff (r : B.S.Region) (f : Mor (e.eval X) (e.eval Y)) :
    p.ctrl.Supports r (e.eval.graphSb f) ↔ e.store.Supports r f := by
  rw [p.ctrl.supports_graph_iff]
  constructor
  · intro h m n hmn
    rw [← p.move, ← p.move]
    exact h hmn
  · intro h m n hmn
    rw [p.move, p.move]
    exact h hmn

theorem map_wr (f : B.Arr X Y) (Z : B.N) :
    e.map (B.A.wr f Z) = p.port.active.wr (e.map f) Z := by
  rw [e.map_wr, p.wr]

theorem map_move (m) (f : B.Arr X Y) :
    e.map (B.s.move m f) = p.ctrl.stored.move m (e.map f) := by
  rw [e.map_move, p.move]

end Fitted

end Bench.Eye

/-- An observation with predicate-level structure. -/
structure Socket (B : Bench) where
  H : Heart
  eye : B.Eye H
  fit : eye.Fitted

namespace Socket

variable (s : Socket B)

abbrev port : Porthole s.eye.eval := s.fit.port

abbrev ctrl : s.port.ten.Controller B.S := s.fit.ctrl

abbrev Backlit : Prop := s.eye.Backlit

/-- Constructor from an evaluation with cylinders and supports. -/
def make (v : AF B.J H.C)
    (p : Porthole (B.F.seq v))
    (c : p.ten.Controller B.S)
    (hr : ∀ X, p.rank X = B.rank X)
    (hw : ∀ {X Y} (f : B.Arr X Y) (Z), v.map (B.A.wr f Z) =
      p.active.wr (v.map f) Z)
    (hm : ∀ m {X Y} (f : B.Arr X Y), v.map (B.s.move m f) =
      c.stored.move m (v.map f)) : Socket B where
  H := H
  eye := {
    view := v
    active := p.active
    store := c.stored
    scale := p.W
    scale_pos := p.pos
    view_wr := hw
    view_move := hm
    len_view X := (p.len_val X).trans (congrArg _ (hr X))
    rk_wr f Z := (p.rk_wr f Z).trans (congrArg _ (hr Z))
  }
  fit := {
    port := p
    ctrl := c
    wr := by intros; rfl
    move := by intros; rfl
  }

end Socket

/-- The observation environment at a station-year. -/
structure Armor where
  B : Bench
  View : Type
  socket : View → Socket B
  nonempty : Nonempty View
  backlit (v) : (socket v).Backlit
  scale (v) : (socket v).eye.scale = 1
  spread : B.HasSpread
  joint {X Y : B.N} {f g : Mor X Y} :
    (∀ v, (socket v).eye.eval.map f = (socket v).eye.eval.map g) → f = g

attribute [instance] Armor.nonempty

namespace Armor

variable (A : Armor)

abbrev eye (v : A.View) := (A.socket v).eye
abbrev port (v : A.View) := (A.socket v).port
abbrev ctrl (v : A.View) := (A.socket v).ctrl

theorem rich (v : A.View) : (A.eye v).Rich := (A.backlit v).rich

@[simp] theorem w (v : A.View) : (A.port v).W = 1 :=
  (A.socket v).fit.w.trans (A.scale v)

@[simp] theorem rank (v : A.View) (X : A.B.N) : (A.port v).rank X = A.B.rank X :=
  (A.socket v).fit.rank _

theorem faithful : A.B.F.Faithful := fun _ _ _ _ h =>
  A.joint fun v => congrArg (A.eye v).map h

/-- Indexing all passive wires by the objects of `L`. -/
structure Inner (L : Ac.{0}) [Tensor L] where
  incl : TFun L A.B.N
  bij : Function.Bijective incl.toAF.obj

end Armor

end OAI.NumberTheory.Langlands.LatticeModifications
