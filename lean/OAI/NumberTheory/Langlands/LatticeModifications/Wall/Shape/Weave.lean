module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Moire
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Cashmere
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Pearl
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fresh
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pattern

/-!
Uniform raw weight grids, closing the mass formula with nonnegativity.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [MarkerOrientation R.p R.k R.n R.E]
    [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
    [ChartChow R.k] [Good (pt R.k)]
variable {a t m l n : ℕ} {X : Space R.k}

variable {S} [S.Hall] [S.Store] [S.PortLaw] [S.CruiseLaw]
    [ChartDimAPI R.k] [ECyAPI R.k] [CycleAPI R.k] [ChowPointAPI R.k]
    [ArenaLaws R] [ShipMassLaw R]

variable [DockOrientLaws R] [S.River] [ChartNormalization R.k] [S.Tidy]
    [MeadowQP R.toGround]

variable [R.Valid] [S.Luster] [S.EchoLaw]
    [MarkerAPI R.p R.k R.n R.E] [PointMarkerAPI R.p R.k R.n R.E]

variable [ClosedMarkerAPI R.p R.k R.n R.E] [S.OrbitLaw] [S.Satin]
    [CourtyardAPI R.k] [FlatAPI R.k] [EulerAPI R.k] [CarrierAPI R.k]
open Cup

lemma weightOpal (r : ProjMap (ProjLine.π (pt R.k))) (ha : S.Visible a)
    {q : Eon} (v : q.Valid S a) [NeZero l] (g : (l : ℕ∞) ≤ q.m) :
    S.WeightSpec (opal v.fits g) := by
  have fresh : (S.gd l).Fresh := (S.atlasAct l).fresh
  refine ⟨opal_valid _ _ r fresh ?_, fun hx _ _ _ e => moire hx v g e ha⟩
  intro X f hx z hz
  rw [← Atom.sum_parts hx.charted hx.dim z,map_sum]
  refine Finset.sum_nonneg fun p hp => ?_
  obtain ⟨hy,ir⟩ := atom_piece hx fresh hp
  obtain ⟨x,b,e⟩ := pattern hy
  have cp := Atom.closed hx.charted p
  have he := hz.part hx.charted hy.charted cp hx.dim
  rw [opal_push _ _ hx cp hy, moire hy v g e ha]
  exact div_nonneg (by exact_mod_cast Satin.nonneg hy x he) ENNReal.toReal_nonneg

variable [BasicMarkAPI R.p R.k R.n R.E]

lemma cashmere (r : ProjMap (ProjLine.π (pt R.k))) : S.Cashmere := by
  obtain ⟨a,ha⟩ := S.visibility
  constructor
  intro k
  obtain ⟨q,v,_,g,_⟩ := ((Eon.high_valid S a).and (Eon.high_large k)).exists
  exact ⟨_,q.l,inferInstance,v.fits,by exact_mod_cast g, fun _ _ => weightOpal r ha v⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
