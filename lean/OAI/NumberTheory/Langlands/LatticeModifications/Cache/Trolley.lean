module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Perch
public import OAI.NumberTheory.Langlands.LatticeModifications.TicketLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Rack
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Stove
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core

/-! # A trolley

Data indexing the cache. Domains are unary, on total widths of the
respective slots. No twin required for syntax (`F G` supplied), no fees,
thresholds nor moves.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

open Supply PIT Emission Cuisine DG _root_.CategoryTheory

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}

namespace Perch

variable (h : Perch x U F G m)

abbrev seed := h.ex.raw U F m

abbrev R := cpx h.seed

abbrev j : Enh h.R h.X := h.ex.matrix U F m

/-- Raw rack; pre-safety data. -/
structure Hull (M : Type) where
  S : Nick M h.R (h.tX.Rep h.Y)
  T : h.tY.Packet → Nick M h.R h.X

variable {h} {M : Type}

/-- S on X-packets. -/
@[instance_reducible]
def Hull.SAt (a : h.Hull M) (p : h.tX.Packet) : Nick M h.R h.Y :=
  a.S.post (h.tX.atPacket _ p).enh

/-- Not presuming safety of the hull or any source. -/
def Hull.Safe (a : h.Hull M) : Prop :=
  ∃ z ∈ F.cone.tube, ∃ w ∈ G.cone.tube,
    Smokes (h.vX.P.price z) h.j h.tX (h.vY.P.price w) a.S.tgt

end Perch


/-- Domain and recipe, aperture and satellite at the indicated perch. -/
structure Trolley (h : Perch x U F G m) (M : Type) where
  lx : Qty → Prop
  ly : Qty → Prop
  recipe : Recipe U (x.lamp m) M
  Ω : M
  moon : Aglet I

namespace Trolley

variable {h : Perch x U F G m} {M : Type} (t : Trolley h M)

abbrev HotX (v : h.seed) (p : h.tX.Packet) : Prop :=
  t.lx (v.grain.width + p.val.tag.width)

abbrev HotY (q : h.tY.Packet) : Prop :=
  t.ly (t.moon.width + q.val.tag.width)

abbrev Eligible : Prop := h.Moon t.moon

abbrev sat : Grain (x.machine m).N := t.moon.root _

end Trolley

namespace Perch

/-- Raw indexed pullbacks (no choice of a safety proof for the syntax). -/
structure Fit (h : Perch x U F G m) {M : Type} (t : Trolley h M)
    (a : h.Hull M) (b : Rack M h.X h.Y h.tX h.tY) : Prop where
  S : Nonempty (b.S.pre h.j ≅ a.S)
  T (q) : t.HotY q → Nonempty ((b.T q).pre h.j ≅ a.T q)

end Perch

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
