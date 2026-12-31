module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Market
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Lease

/-! Fee readings at the actual station. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Stereo Stand Filter


variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {t : Twin} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U t.fx t.fy m} {M : Type}

variable (σ : Tide.Strait t) (c : Trolley h M)
         (fee : Qty → M → ℝ) (v : h.seed) (p : h.tX.Packet) (q : h.tY.Packet)

abbrev turn :=
  v.grain.year + p.val.tag.year + (c.sat.year + q.val.tag.year)

abbrev weight :=
  let r := rank (x.machine m) U
  r v.grain.box * r p.val.box * (r c.sat.box * r q.val.box)

abbrev cost (w : M) := weight c v p q * fee (c.label v p q) w

abbrev slice := c.recipe.k (c.label v p q) (c.joint v p q)

variable [GeneralizedBooleanAlgebra M]

abbrev prize := due x U m c.recipe c.Ω (c.label v p q) (c.joint v p q)

abbrev takeout := len (coeff x U m).C (prize c v p q).tgt

/-- Quantitative authority on a hot joint. -/
structure Purse : Prop where
  wide : σ.Wide (c.label v p q)
  swell : Swell (x.machine m) (m.station U t.face) (c.label v p q) (c.joint v p q)
    (turn c v p q) (m.mark t.face) (weight c v p q)
  revenue : Revenue (slice c v p q) (cost c fee v p q)
  funds : Assembly c.Ω (slice c v p q) (cost c fee v p q) (prize c v p q).cash
  nullMask (w : M) : fee (c.label v p q) w = 0 → slice c v p q w = ⊤


structure Fiscal : Prop where
  complete : LengthComplete (coeff x U m).C
  purse (v : _) (p : _) (q : _) : c.HotX v p → c.HotY q → Purse σ c fee v p q
  value (v w : h.seed) (p : h.tX.Packet) (q : h.tY.Packet) :
    v.grain.width = w.grain.width →
    Tendsto (fun i =>
      ((x.machine m).bench i).rank (v.grain.aux i) - ((x.machine m).bench i).rank (w.grain.aux i))
      U.f (nhds 0) →
    c.HotX v p → c.HotX w p → c.HotY q → takeout c v p q = takeout c w p q

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

