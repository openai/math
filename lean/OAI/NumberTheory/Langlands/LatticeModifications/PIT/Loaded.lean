module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RevWire
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling

/-! # Marking and footprints along an abacus -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open _root_.CategoryTheory DG Filter Supply

variable {I D ι T : Type} {M : Machine I}

theorem Clear.holds {N : I → Ac.{0}} {s : Station I} {p : Sheet N D}
    (h : Clear s p) : s.Holds p.box := by
  filter_upwards [h.term,h.allowed.valid] with i t v
  intro j
  rw [← (t j).1]
  exact Housed.deg (fun _ u => v (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,u⟩))

variable [AddCommGroup D] [SmallCategory T]

namespace Abacus

variable (a : Abacus M D T) (B : Playbill M D ι) {G : Graph}

/-- Data needed to read marks along an abacus. -/
structure Loaded (g : G.Map B.seeds) : Prop where
  setup : B.Setup
  runs : a.ruler.Runs B.edict
  placed : ∃ r, a.Placed B r g

theorem plate_tag (x t) :
    (a.plate B x t).tag = (B.grove.sheet x * a.ruler.sheet t).tag :=
  tagLoad ..

variable {a B}

namespace Loaded

variable {g : G.Map B.seeds} (h : a.Loaded B g)
include h

theorem ok (t) : B.edict.loom.OK (a.ruler.sheet t) := h.runs.accepts t

theorem loadPair (x : B.seeds.Obj) (t) :
    LoadPair M B.edict.st (B.grove.sheet x) (a.ruler.sheet t) :=
  ⟨(h.setup.parcel x).free, (h.ok t).toParcel.free,
    (h.setup.use x ⟨_,h.runs.accepts t⟩).1⟩

theorem marked (x t) : Marked B.edict.st a.stamp.mark (a.plate B (g.obj x) t) :=
  let ⟨_,p⟩ := h.placed
  (h.loadPair ..).marked p.scaled (p.seed x) (p.packet t)

theorem lit {x t} (u : (a.roll B).live (g.obj x) t) :
    Lit B.edict.st B.edict.head (a.plate B (g.obj x) t) :=
  ⟨⟨_,h.marked x t⟩,u⟩

theorem pre {H : Graph} (f : H.Map G) :
    a.Loaded B (f.comp g) :=
  let ⟨_,p⟩ := h.placed; ⟨h.setup,h.runs,_,p.pre f⟩

theorem holds_stamp : B.edict.st.Holds a.stamp.batch :=
  let ⟨_,p⟩ := h.placed
  (p.scaled.marked (D := D)).toClear.holds

theorem holds_seed (x : B.seeds.Obj) : B.edict.st.Holds (B.grove.sheet x).box :=
  (h.setup.parcel x).toClear.holds

theorem holds_packet (t) : B.edict.st.Holds (a.ruler.reel.packet t) :=
  (h.ok t).toClear.holds

end Loaded


variable {g : G.Map B.seeds}

theorem permanent_placed (s : B.Setup) {t : Ruler M D T} (r : t.Runs B.edict) :
    (Abacus.mk B.stamp t).Placed B 1 g where
  pos := one_pos
  scaled := s.stamp.1.scaled
  seed x :=
    let h := s.parcel (g.obj x)
    s.stamp.2 _ h.allowed h.usage.spare
  packet x :=
    let h : B.edict.loom.OK _ := r.accepts x
    s.stamp.2 _ h.allowed h.usage.spare

theorem Loaded.reset (h : a.Loaded B g) :
    (a.reset B).Loaded B g :=
  ⟨h.setup,h.runs,_,permanent_placed h.setup h.runs⟩

variable {σ : Type} [Finite σ] {d : σ → ℕ} {u : Lab.Stencil σ ι}

theorem permanent_valid (s : B.Setup) {t : Ruler M D (Probe.Line ℚ d)}
    (k : t.Calibrated B.edict u) :
    (Abacus.mk B.stamp t).Valid B u 1 g :=
  ⟨permanent_placed s k.toRuns,k⟩

theorem Valid.loaded {a : Abacus M D (Probe.Line ℚ d)}
    {r} (k : a.Valid B u r g) (s : B.Setup) :
    a.Loaded B g :=
  ⟨s,k.calibrated.toRuns,_,k.toPlaced⟩

end Abacus

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
