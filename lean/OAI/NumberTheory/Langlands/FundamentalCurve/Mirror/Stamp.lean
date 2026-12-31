module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Coil
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sample

/-! Marker interface through grading. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion Spindle
open scoped Ac Space

set_option autoImplicit false

variable {C D : Ac.{0}} (N : Ac.{0}) [Tensor C] [Abel C] [Tensor D] [Abel D] [Abel N]
variable {I Λ : Type} {X : I → C} {z : D}

/-- Passive marker collection on one object X. -/
structure Folio (d : Type) (X : C) where
  ι : Type
  obj : ι → N
  put : Hull.Assembly obj X
  frame (j : ι) : Marker.Frames d (obj j)

/-- Marker collections on both sides of an exhibition. -/
structure Stamp (e : Exhibition Λ X z) where
  pre (w : Tree) (i : I) : Folio N (Lane w) (w.eval (X i))
  post (w : Tree) (l : w.pos → Λ) : Bundle (Lane w) (e.cell w l).obj
  F : Coil z


variable {N} [Division] [TorsionData] [Space N]

namespace Folio
variable {d : Type} [Fintype d] {Y : C} (h : Folio N d Y)

def scanner : Hull.Scanner d Y :=
  Hull.combine h.put (fun j => (Bundle.basic (h.frame j)).scanner)

/-- Local markers, exact assembly foil and a budget property. -/
structure Valid [Phases] [Space C]
    (free : (c : Col) → Sb (c.eval Y) → Prop) : Prop where
  marker (j : h.ι) : (Bundle.basic (h.frame j)).Valid
  foil : Hull.Foil (fun j => Space.scalar (h.obj j)) (Space.scalar Y) h.put
  budget (c u) (m : ℕ) :
    (∀ j (l : Length N ℝ), l.sb (u j) = m * l (h.obj j)) → free c (h.put c u)

end Folio

variable [Fintype Λ] {e : Exhibition Λ X z} [Space C] [Space D]

namespace Stamp

variable (s : Stamp N e)

open scoped Classical in
def scanner (w : Tree) : Hull.Scanner (Lane w) (w.eval z) :=
  Hull.combine (Hull.merge (fun l => (e.cell w l).incl))
    (fun l => (s.post w l).scanner)


structure Valid [Phases] : Prop where
  budgeted (w i) : (s.pre w i).Valid (e.free w i)
  marker (w l) : (s.post w l).Valid
  rate (w l) : (s.post w l).T = e.toll w l
  coil : s.F.Valid
  restrict (w l p t) :
    (e.cell w l).incl ≫ₐ s.F w p t = (s.post w l).F p t ≫ₐ (e.cell w l).incl
  matching (w) :
    Hull.Matching (e.toll w) (e.land w) (fun i => (s.pre w i).scanner) (s.scanner w)
  scalar_bid (w a) :
    e.bid w (.plus .one .one) 0 (Space.scalar (w.eval z) a).graph
  v_bid (w l a) :
    ∃ f : Mor (w.eval z) (w.eval z),
      (e.cell w l).incl ≫ₐ f = (s.post w l).V a ≫ₐ (e.cell w l).incl ∧
        (∀ m, f.push (e.cell w m) ≤ e.cell w m) ∧
        e.bid w (.plus .one .one) 0 f.graph
  sample_bid (w) {J : Type} [Fintype J] (q : Hull.Query (Lane w) J) :
    q.Good 0 → (∀ l, q.Good (e.toll w l)) →
      e.bid w (Col.num J) q.p (s.scanner w J q)

end Stamp

variable (N)

/-- All marker obligations for an exhibition. -/
def Exhibition.Stamped [Phases] (e : Exhibition Λ X z) :=
  ∃ s : Stamp N e, s.Valid

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
