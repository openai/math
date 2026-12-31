module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading.Priced.Edge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Envelope

/-! Constructing the rates. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading

open AG Space _root_.CategoryTheory Cup.Degree

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [ChartDimAPI R.k] [ECyAPI R.k] [Steam R.k] [RiseAPI R]
  [WeightAtlasAPI R] [WeightAtlas.Sheer R.k]
  [CycleAPI R.k] [FlatAPI R.k] [EulerAPI R.k] [CarrierAPI R.k]
  {S : Shape R} [S.Canvas] [S.BedAPI] [S.CanopyAPI] [S.EnvelopeAPI]

lemma service {D : Setting R} {O : Layer S} [NeZero O.level]
    (r : Reading D O) (ho : O.Valid) {ν} (hν : D.Balanced ν) :
    r.Rated ν (r.rate ν) := by
  obtain ⟨M⟩ := WeightAtlasAPI.atlas r ho hν
  obtain ⟨d⟩ := M.dispersion
  have hg : M.Glues := M.glues ho
  obtain ⟨μ,h⟩ := exists_priced ho d hg
  refine rated_of ⟨μ, ⟨ho.bed.charted, ho.bed.fresh, h.nonneg ho hν, h.push ho, ?_⟩,
    fun orchard _ _ t c => h.eqn t ⟨orchard,c⟩⟩
  intro p _ _ _ X X₀ X₁ f H hx hd hi q e c k₀ k₁ ck₀ ck₁ z
  obtain ⟨Y,T,I,g,v,a,t,u,ss,s,hu,hy,rfl,rfl,ends⟩ :=
    Shape.EnvelopeAPI.raw ho ⟨hx,hd,hi,e,c⟩
  choose w hw using fun i => hg s hy ss.dim (d.l i) (ECy.push u z)
  have value (i : Fin 2) {X' Y' : Space R.k} {k : X' ⟶ X} {j : Y' ⟶ Y} {b : X' ⟶ Y'}
      (low : Fiber (S.gd O.level) (S.overhead O.level) g (coord v i) j)
      (high : Fiber O.spAct.gd (S.overhead O.level) (u ≫ t) (coord ((u ≫ a) ≫ v) i) k)
      (sq : IsPullback b k j (u ≫ a)) :
      μ.mass (k ≫ u ≫ t) (ECy.cap (eulerAt (coord ((u ≫ a) ≫ v) i) k) _ z) =
      ∑ h, d.c h * (S.rawDegree O.level).mass (j ≫ g)
        (ECy.cap (eulerAt (coord v i) j) _ (w h)) := by
    have rk := (ProjLine.O1 (pt R.k)).isLine.pull (v ≫ perfection.proj p _)
    have rank : (eulerAt (coord v i) j).HasDegree
        (S.overhead O.level + 1 - S.overhead O.level) := by
      rw [add_sub_cancel_left]
      exact eulerAt_degree rk _ low.closed.carries low.range.ge
    rw [← h.edge ho d s hy hx.charted hu z hw sq low.thin high.thin rank,
        eulerAt_base rk _ low.closed.carries low.range.ge]
    rfl
  obtain ⟨_,_,_,c₀,s₀⟩ := ends 0 ck₀
  obtain ⟨_,_,_,c₁,s₁⟩ := ends 1 ck₁
  rw [value 0 c₀ ck₀ s₀,value 1 c₁ ck₁ s₁]
  simp only [(S.weight _).valid.pencil p ss.stage ss.dim ss.irred v
    ss.invariant ss.closed c₀ c₁]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading
