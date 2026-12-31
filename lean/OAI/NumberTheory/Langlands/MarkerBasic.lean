module

public import OAI.NumberTheory.Langlands.BlochKato.Actuator.Gated
public import OAI.NumberTheory.Langlands.Mooring
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Quality
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Placement
public import OAI.NumberTheory.Langlands.Mark.Place
public import OAI.NumberTheory.Langlands.Port.Tensor
public import OAI.NumberTheory.Langlands.Port.TensorEnd

/-!
# Marker bridge

`MarkerBridge r M` realizes registers at all configurations of marker
wires in the `Mega` space and hub, implementing circuits throughout
by a gate action, internally via graph predicates (`Actuator`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Mark ArithmeticIntersections Packet
open scoped Ac Pointwise

variable {R : Arith} {W : Wires R} {M : Mega W}
  {r : Regs finiteKit.groupoid R}
  {A B : Lab finiteKit} {X Y : Word}

namespace Mark.Place

/-! Help inference of the label. -/

abbrev relabel (p : Place A) (f : A.Gate B) : Place B :=
  p.trans f.toEquiv

abbrev times (p : Place A) (q : Place B) (d : Disjoint p.wires q.wires) :
    Place (A.prod B) :=
  p.prod q d

@[simp] theorem wires_relabel (p : Place A) (f : A.Gate B) :
    (p.relabel f).wires = p.wires := rfl

@[simp] theorem relabel_apply (p : Place A) (f : A.Gate B) (x) :
    p.relabel f x = f (p x) := rfl

@[simp] theorem wires_times (p : Place A) (q : Place B) (d) :
    (p.times q d).wires = p.wires ∪ q.wires := rfl

@[simp] theorem times_apply (p : Place A) (q : Place B) (d x) :
    p.times q d x = (p x, q x) := rfl

end Mark.Place

namespace ArithmeticIntersections.Regs

/-! Bundle notation for register gates. -/

variable (r)

def bGate (f : A.Gate B) : IsoA (r.bundle A).inB (r.bundle B).inB :=
  (r.iso f).toIsoA

def bMul (A B : Lab finiteKit) :
    IsoA ((r.bundle A).inB ⊗ₒ (r.bundle B).inB) (r.bundle (A.prod B)).inB :=
  (r.mulIso A B).toIsoA

def bLeft (A B : Lab finiteKit) : BPort (r.bundle A) (r.bundle (A.prod B)) :=
  (Port.inl ..).trans (.ofIso (r.bMul A B))

def bRight (A B : Lab finiteKit) : BPort (r.bundle B) (r.bundle (A.prod B)) :=
  (Port.inr ..).trans (.ofIso (r.bMul A B))

end ArithmeticIntersections.Regs

namespace BlochKato

/-- Registers at configurations in raw word bundles, as ports. -/
structure RawMarker (r : Regs finiteKit.groupoid R) (W : Wires R) where
  raw {A : Lab finiteKit} (p : Place A) {X : Word} (e : X.Placement)
    (h : p.wires ⊆ e.range) : BPort (r.bundle A) (W.obj X)
  raw_pull {A : Lab finiteKit} (p : Place A) {X Y : Word} (f : X.Ar Y)
    (e : Y.Placement) (h) :
    (raw p (e.pull f) h).trans (W.port f) = raw p e (h.trans (e.pull_subset f))
  raw_relabel {A B : Lab finiteKit} (p : Place A) (f : A.Gate B)
    {X : Word} (e : X.Placement) (h) :
    (Port.ofIso (r.bGate f)).trans (raw (p.relabel f) e h) = raw p e h
  raw_times {A B : Lab finiteKit} (p : Place A) (q : Place B) (d)
    {X Y : Word} (e : X.Placement) (f : Y.Placement)
    (de : Disjoint e.range f.range) (he : p.wires ⊆ e.range) (hf : q.wires ⊆ f.range) :
    (Port.ofIso (r.bMul A B)).trans (raw (p.times q d) (e.pair f de)
        (by rw [Place.wires_times, e.range_pair]; exact Set.union_subset_union he hf)) =
      (raw p e he).tensor (raw q f hf)
  raw_sym {A : Lab finiteKit} (g : Sym) (p q : Place A)
    (hw : q.wires = g • p.wires) (hr : ∀ x, q (g • x) = p x)
    {X : Word} (e : X.Placement) (hp hq) :
    raw q (g • e) hq = raw p e hp

/-- In a mega-bundle, we can land all placed registers. -/
structure MarkerLanding (r : Regs finiteKit.groupoid R) (M : Mega W)
    extends RawMarker r W where
  valid : M.Valid
  land {A : Lab finiteKit} (p : Place A) : BPort (M.m.bundle (r.bundle A)) M.hub
  land_raw {A : Lab finiteKit} (p : Place A) {X : Word} (e : X.Placement) (h) :
    ((raw p e h).map M.m.bundleT).trans (M.land e) = land p
  put {A : Lab finiteKit} (p : Place A) : (r.bundle A).arrayPP.Hom M.space
  put_raw {A : Lab finiteKit} (p : Place A) {X : Word} (e : X.Placement) (h)
    {a} (x : (r.bundle A).arrayPP.pred a) :
    M.put e ((raw p e h).arrayPP x) = put p x

def MarkerLanding.putCut (m : MarkerLanding r M) (p : Place A) :
    (r.bundle A).Cut → M.space.pred Mat.one :=
  (m.put p).app (X := Mat.one)

/-- External implementation of circuits in the hub. -/
structure MarkerGate (r : Regs finiteKit.groupoid R) (M : Mega W)
    extends MarkerLanding r M where
  gate (c : Circuit) : IsoA M.hub.inB M.hub.inB
  gate_place {A : Lab finiteKit} (p : Place A) (f : A.Gate A) :
    gate (p.gate f.toEquiv) = (land p).insertIso (M.m.bundleT.iso (r.bGate f))
  gate_one : gate 1 = .refl _
  gate_mul (c d) : gate (c*d) = (gate d).trans (gate c)
  gate_conj {g u} (h : M.Lifts g u) (c d : Circuit)
    (e : ∀ x : Config, g • c x = d (g • x)) :
    (gate c).trans u = u.trans (gate d)
  gate_sends {A : Lab finiteKit} {p q : Place A} {c} (h : p.Sends q c) :
    (land p).trans (.ofIso (gate c)) = land q

/-- Internal and external implementations. -/
structure MarkerBridge (r : Regs finiteKit.groupoid R) (M : Mega W)
    extends MarkerGate r M where
  actuator : Actuator M.space
  rep_act (c) {a} (x : M.space.pred a) :
    M.rep (actuator.act c x) = (Port.ofIso (gate c)).arrayPP (M.rep x)
  gate_rename (s : Set Wire) (hs : s.Finite) (hm : ∀ w ∈ s, IsMarker w.tag)
    (g : Sym) (hg : ∀ w, w ∉ s → g • w = w)
    (c : Circuit) (h : ∀ x : Config, g • x = c x) :
    M.Lifts g (gate c)
  flat {g} (h : M.Realizes g) : actuator.Flat g
  gauge_putCut [R.Ambient] {g} (h : M.Realizes g)
    {A : Lab finiteKit} (p : Place A) (x : (r.bundle A).Cut) :
    g (toMarkerGate.putCut p x) = (r.bundle A).height x

class HaveMarker : Prop where
  exists_bridge {R : Arith} {W : Wires R} {r : Regs finiteKit.groupoid R}
    (m : Mooring r W) (M : Mega W) [M.Quality] :
    Nonempty (MarkerBridge r M)

/-- Choose a bridge. No specific compatibility with the particular
mooring is required: the latter provides the hypothesis that every
marker wire holds its register (up to bundle isomorphism). -/
def Mooring.bridge [HaveMarker] (m : Mooring r W) (M : Mega W) [M.Quality] :
    MarkerBridge r M :=
  Classical.choice (HaveMarker.exists_bridge m M)


namespace MarkerBridge

variable (m : MarkerBridge r M)

theorem exactAct : m.actuator.Exact := by
  intro s hs hm g hg c h a x
  apply m.valid.rep_injective
  rw [m.rep_act, (m.gate_rename s hs hm g hg c h).app]

abbrev gated : Square.Gated M.space :=
  m.actuator.gated m.exactAct

def constActuator (g) (h : M.Realizes g) : Actuator (M.space.const {g}).space :=
  m.actuator.const g (m.flat h)

theorem exactConst (g) (h : M.Realizes g) : (m.constActuator g h).Exact :=
  m.actuator.exact_const _ m.exactAct

abbrev constGated (g) (h : M.Realizes g) : Square.Gated (M.space.const {g}).space :=
  (m.constActuator g h).gated (m.exactConst g h)

@[simp] theorem emb_act_constActuator (g) (h : M.Realizes g) (c)
    {a} (x : (M.space.const {g}).space.pred a) :
    (M.space.const {g}).emb ((m.constActuator g h).act c x) =
      m.actuator.act c ((M.space.const {g}).emb x) :=
  m.actuator.emb_act_const (m.flat h) c x

theorem clear [R.Ambient] {g} (h : M.Realizes g) (p : Place A) {x}
    (hx : (r.bundle A).Clear x) : g (m.putCut p x) = 0 := by
  rw [m.gauge_putCut h]; exact (r.neutral_bundle A).height_eq_zero_iff.mpr hx

end MarkerBridge
end BlochKato
end OAI.NumberTheory.Langlands
