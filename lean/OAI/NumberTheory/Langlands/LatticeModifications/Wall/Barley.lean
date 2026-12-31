module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Soundings
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bed
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ArborAPI
public import OAI.NumberTheory.Langlands.AG.BalconyAPI.Balcony
import OAI.NumberTheory.Langlands.AG.GD.Bed.FloorEye

/-! # Orbit heights and positivity -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space Filter Cup

variable {R : Roster} (S : Shape R)
    [ChartDimAPI R.k] [CourtyardAPI R.k] [LandAPI S]

omit [ChartDimAPI R.k] [CourtyardAPI R.k] in
lemma fresh (l : ℕ) : (S.gd l).Fresh :=
  LandAPI.fresh (S.atlasAct _)

/-- As `Shape.bedAPI` (`Shape.BedProof`), replacing WeightLaw with geometry. -/
public theorem Shape.bed_sound [S.OrbitLaw] : S.BedAPI where
  raw l _ := by
    have v := (S.atlas_pqp l).charted
    refine ⟨v, fresh S _, ?_⟩
    intro s hc hs ne slim
    have d := slim.dim_red v hc
    refine OrbitLaw.lower (v.red hc.isLocallyClosed) (d.mono (by omega))
      ?_ (v.red_closed hc) (by rwa [range_red]) d
    rw [← range_red s] at ne
    obtain ⟨_,x,-⟩ := ne
    exact ⟨x⟩

variable [GD.TileAPI R.k] [MiniEtaleAPI R.k] [BalconyAPI R.k]
  {S} {O : Layer S}

lemma gild (h : O.Valid) (pos : 1 ≤ O.level)
    (r : S.Rooted O.level) : O.Gilded := by
  have x := S.atlas_pqp O.level
  obtain ⟨c,m⟩ := h.tiny_sp R.line_pqp x
  let F := O.land.baseMap
  have a : F.Cart := O.land.equivariant_base.actor_cart
  have u := fresh S O.level
  have e := BalconyAPI.tile x u (LandAPI.flat (S.atlasAct _)) F a c m
  have b : (S.gd O.level).TileBase :=
    ⟨x.charted,fun sq hy => (u.base sq hy).1.reduced⟩
  refine ⟨pos, r.tiled.transfer b F a c (.one _) e, fun {w} hw => ?_⟩
  have hl : (1 : ℕ∞) ≤ O.level := by exact_mod_cast pos
  rw [Special.hrz_eq _ hl,Special.pull_low]
  exact r.tiled.positive_of_one b F a c e (r.positive hl hw)

public theorem barley (s : Shape R) [LandAPI s] [s.BedAPI]
    (h : Shape.ArborLaw) : CrownAPI s where
  short {O} Y _ pos c d := by
    have : NeZero O.level := ⟨by omega⟩
    obtain ⟨r,p,q,-⟩ := (Y.bed c).rank d
    exact ⟨r,p,q⟩
  eventually_gilded := by
    obtain ⟨n,hn⟩ := eventually_atTop.mp (h s)
    filter_upwards [eventually_ge_atTop n, eventually_ge_atTop 1]
      with l a b O c d using gild c (b.trans d) (hn _ (a.trans d))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
