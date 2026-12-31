module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Beacons
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Fire
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.RawIce

/-!
# Ice on every bright reel
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space Mint

variable {R : Roster} {S : Shape R} [CourtyardAPI R.k]

namespace Lug.Adornment
variable {m : ℕ} {Z : Lug S m} {l : ℕ} (k : m ≤ l)

lemma space_pqp (a : Z.Adornment) : PerfectQP Z.space :=
  a.proper.rep.domain (S.atlas_pqp _)

lemma rise_pqp (a : Z.Adornment) : PerfectQP (Z.rise k).space :=
  a.proper.rep (Z.rise_pullback k) (S.atlas_pqp _)

end Lug.Adornment

variable [ChartedAPI R.k]

lemma Lug.charted_twist {m : ℕ} (Z : Lug S m) (hc : Charted Z.space)
    {r : Reed S} (hr : Charted r.Y) (k : m ≤ r.level) :
    Charted (Z.twist r k).space :=
  hc.pullback hr (S.atlas_pqp m).charted (Z.twist_pullback k)

namespace Eon.Valid

variable [ReelBase R]
 {a : ℕ} {q : Eon} (h : q.Valid S a) (b : S.Bright q.l) (i : R.I) (α : Type) [Finite α]
 [LandAPI S] [AmpleAPI] [GD.TileAPI R.k] [ScanAPI R]

include b
omit [CourtyardAPI R.k] in
lemma floor : (h.node i α).gd.Floor :=
  (h.reed_valid i α).floor b

variable [WrapAPI R.k]

lemma ice [Gr.StageAPI R.k] : (h.node i α).Ice R.p (h.beacon i α) := by
  have : NeZero q.l := ⟨b.1.ne'⟩
  have obj := S.atlas_pqp q.l
  exact ⟨h.floor b i α,obj,(Reframe.src_pqpRep q.l _).domain obj,
    S.approximable,S.atlas_smooth _,h.bead i α⟩

lemma twist_ice {m : ℕ} {Z : Lug S m} (z : Z.Adornment) (k : m ≤ (h.reed i α).level) :
    (Z.node h i k α).Ice R.p (Z.crestMap k) := by
  have obj := z.rise_pqp k
  refine ⟨?_,obj,(Reframe.src_pqpRep q.l _).domain obj,
    z.approx k,z.smooth k,h.twist_bead i α Z k⟩
  obtain ⟨L,ha⟩ := z.ample
  have f := h.floor b i α
  exact f.ample_cart (Z.twist _ k).equivariant.reed_cart
    (Z.charted_twist z.space_pqp.charted f.chart k)
    (L.pull (Z.twist_equivariant k).map) (ha.base (Z.twist_pullback k))

end Eon.Valid
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
