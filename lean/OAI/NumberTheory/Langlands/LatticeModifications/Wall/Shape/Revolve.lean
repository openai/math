module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Droplet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Outset
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ridge

/-!
Orbit laws via rainfall.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
open Filter
variable {R : Roster} (S : Shape R)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [ChartDimAPI R.k] [CourtyardAPI R.k] [S.Tidy] [S.River]

variable [S.Hall] [OrbitLow R.p R.k R.n R.E] [SceneAPI R.k]
variable {t : ℕ} [NeZero t]

variable [ClosedMarkerAPI R.p R.k R.n R.E] [MarkerAPI R.p R.k R.n R.E]
  [BasicMarkAPI R.p R.k R.n R.E]
variable [S.CruiseLaw] [S.Store] [R.Valid] [S.PortLaw] [S.EchoLaw]
  [PointMarkerAPI R.p R.k R.n R.E]

theorem revolve : S.OrbitLaw := by
  obtain ⟨a,ha⟩ := S.visibility
  obtain ⟨n,hn⟩ := eventually_atTop.mp S.holds_high
  exact {
    lower := by
      intro l _ X c _ ne f hf s thin
      obtain ⟨closed,w⟩ := bound.range_closed c (S.atlas_pqp _).charted thin hf
      exact S.rain_lower closed s (Set.range_nonempty _) w
    through := by
      intro l _ X c d f hf s x y e
      obtain ⟨closed,w⟩ := bound.range_closed c (S.atlas_pqp _).charted d hf
      refine S.beacon closed s (fun u hu => (w u hu).trans (by omega))
        (VClosed.field _) y (fun P => ⟨point x P, by rw [e, ptMap_point]⟩)
    through_plus := by
      intro l _ X c d f hf s A _ v
      obtain ⟨closed,w⟩ := bound.range_closed c (S.atlas_pqp _).charted d hf
      exact S.beacon closed s w v
    eventual_all := ⟨n, hn⟩
    eventual := fun b => ⟨n, fun l e => hn l e b⟩
    align_all := S.align_uniform ha
    align := fun b l => Exists.imp (fun _ h => h R.k b) (S.align_uniform ha l)
    clear := ⟨_, S.clear_high ha⟩
    deep := fun b => b.deep_act
    stabilizer := fun b => b.stabilizer_co }

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
