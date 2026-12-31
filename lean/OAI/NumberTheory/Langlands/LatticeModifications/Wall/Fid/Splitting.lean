module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Resolve
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stand
public import OAI.NumberTheory.Langlands.AG.GD.TilePort
import OAI.NumberTheory.Langlands.AG.Cup.Atom
import OAI.NumberTheory.Langlands.AG.DimensionBasic

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open AG Space _root_.CategoryTheory Cup

variable {R : Roster} [ChartDimAPI R.k] [ChowBM R.k] [Biv (Space R.k)] [ChartChow R.k]
  [ECyAPI R.k]

public theorem resolved {X : Space R.k} {H : GD X} {n}
    (ch : Charted X) (dim : DimLE X n) (fresh : H.Fresh) : Resolved H n := by
  refine ⟨ch.finite_hasDim dim,?_,?_,?_,?_⟩
  · intro x hx
    have := ch.quasiSober
    exact stable_of_imp (fresh.stable_component ch (pt_isMin_iff.mp (top_min dim hx)))
  · intro x hx
    have hy := Atom.charted ch x
    have hj := Atom.closed ch x
    have full := whole_red ch hx
    obtain ⟨y,ht,dense⟩ := id full
    refine ⟨⟨_,_,_,hj,_,Atom.cart ch dim fresh hx,hy,
      Atom.dim ch dim x,range_red _⟩,full.irred,⟨y,dense,ht⟩,
      fun z => ⟨_,ECy.push_part_of_support ch hy hj dim ?_⟩⟩
    intro a ha hd
    have ne : a ∉ ({x} : Set _) := fun e => ha ((range_red _).symm.subset (subset_closure e))
    rw [ECy.coeff_clip ch dim _ _ _ hd, ite_eq_right ne]
  · intro x hx L h
    refine Submodule.span_mono ?_ (port_span H ch x hx h)
    rintro _ ⟨p,d,rfl,hd⟩
    exact ⟨p,d,hd,rfl⟩
  · intro x hx d hd
    have hs : Slim d.zeros (n-1) := .of_dense ch (by simpa using dim) d.closed
      (hx.mono (Set.singleton_subset_iff.mpr hd))
    exact ⟨⟨_,_,_,ch.red_closed d.closed,_,
      cart_red ch fresh.toAiry d.closed d.stable,
      ch.red d.closed.isLocallyClosed,hs.dim_red ch d.closed,range_red _⟩⟩

variable [RiseAPI R]

public theorem resolve {S : Shape R} [S.BedAPI] : Resolve S := by
  constructor
  intro O ho high X H f n p
  have : NeZero O.level := ⟨high.ne'⟩
  have fresh := p.toStage.fresh ho.bed.fresh
  exact resolved p.charted p.dim fresh

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
