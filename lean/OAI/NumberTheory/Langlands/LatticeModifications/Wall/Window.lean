module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallpaperCheck.Window
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallpaperCheck.WindowProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shower
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Lifeguard
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.MiniEtaleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LowClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Wet
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Gutters

/-! Closure: wallpaper dictionary. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

public theorem wallpaperCheck {R : Roster} (S : Shape R) : WallpaperCheck S := by
  have := AG.chowField R.k R.p
  have := Concrete.courtyard R.k
  have := AG.chartedAPI R.k
  have := AG.Concrete.miniEtaleAPI R.k
  have := wetAPI R
  have := landAPI S
  have := rainGuttersClosed R
  exact WallpaperCheck.assemble S (Concrete.watch S) (fun _ hr p =>
    p.open_of_gutters hr (S.atlas_pqp _) (fun _ _ _ h => S.climbActor le_top h))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
