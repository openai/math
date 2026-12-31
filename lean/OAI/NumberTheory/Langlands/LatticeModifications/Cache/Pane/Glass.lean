module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Weather
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Album

/-! Well-lit readings of leased rows. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Rees Stand Filter

-- Control projection defeq cost on nested categories
set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U F G m} {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Trolley h M}
    {D : Gleaner x U m}

structure Glass (t : Trolley h M) (D : Gleaner x U m) extends Album t D where
  clear : Clear t
  lx : Filter h.tX.Packet
  ly : Filter h.tY.Packet
  gx : (aerial h.ex U F m D lx).Good
  gy : (aerial h.ey U G m D ly).Good
  sx : Silver lx
  sy : Silver ly
  hotx (v) : ∀ᶠ p in lx, t.HotX v p
  hoty : ∀ᶠ q in ly, t.HotY q

theorem Weather.glass (w : Weather t) (d : D.Good 1) : Nonempty (Glass t D) := by
  obtain ⟨_,x,s,u⟩ := w.left _ d
  obtain ⟨_,y,r,v⟩ := w.right _ d
  exact ⟨⟨(w.clear.light _ d).album,w.clear, _,_,x,y,s,r,u,v⟩⟩

namespace Glass
variable (A : Glass t D)

abbrev X := aerial h.ex U F m D A.lx
abbrev Y := aerial h.ey U G m D A.ly

include A

theorem richX {q : Tint t} {v r} (i : LX q v r) {p} (hp : t.HotX v p) :
    Rich t.Ω D.metal (r.map (seeX h D p)) :=
  ⟨_,_,_,_,A.lit.mint,A.clear.complete,A.clear.assembly _ _,⟨(A.left i hp).symm⟩⟩


theorem richY {a : Gilt t} {r} (i : LY a r) {q} (hq : t.HotY q) :
    Rich t.Ω D.metal (r.map (seeY h D q)) :=
  ⟨_,_,_,_,A.lit.mint,A.clear.complete,A.clear.assembly _ _,⟨(A.right i ⟨_,hq⟩).symm⟩⟩

theorem fatX {q : Tint t} {v r} (i : LX q v r) :
    A.X.Fat t.Ω r := (A.hotx v).mono fun _ => A.richX i

theorem fatY {a : Gilt t} {r} (i : LY a r) :
    A.Y.Fat t.Ω r := A.hoty.mono fun _ => A.richY i

end Glass
end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
