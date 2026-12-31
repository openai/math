module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.Gloss
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Framed.Pixel
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Pilot

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

theorem Watermark.pixel {R : Roster} (S : Shape R) : Watermark.Pixel S := by
  intro F C d hd x y badge z small shift
  exact forall_congr' fun i => Scene.Framed.pixel C.pilot_bijective.injective hd badge i
    (fun j => small (Shape.toRung ⟨i,j⟩)) ((congrFun shift i).trans (Shape.mul_shear ..))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
