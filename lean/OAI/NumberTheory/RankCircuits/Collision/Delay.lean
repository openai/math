/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Incline

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Stairs

namespace Slope

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V W : C.Obj}

lemma delay (A : Slope V) (B : Slope W) {f : V ⟶ₕ W} {d s : ℝˢ}
    (p : 0 ≤ d) (l : d + step G ≤ s) (m : G.Mod s)
    (h : ∀ x y, StairFrac x → StairFrac y → d + y ≤ x →
      f.image (A.tail x) ≤ B.tail y) :
    A.flag.Via f (B.flag.shift s m) := by
  intro t
  rw [Flag.cut_shift]
  have e := point_mono G (show t - s ≤ t by trop)
  rcases B.follows.cases (t-s) with ⟨_,b⟩ | ⟨q,b⟩ | ⟨q,b⟩
  · rw [b]; exact le_top
  · rcases A.follows.cases t with ⟨r,_⟩ | ⟨_,a⟩ | ⟨r,_⟩
    · exfalso; trop
    · rw [a, Hom.image_bot]; exact bot_le
    exfalso; trop
  rcases A.follows.cases t with ⟨r,_⟩ | ⟨_,a⟩ | ⟨r,a⟩
  · exfalso; trop
  · rw [a, Hom.image_bot]; exact bot_le
  rw [a,b]
  exact h _ _ r q (by linarith only [l,(point_speed G t).1 r.2,(point_speed G _).2 q.1])

end Slope
end OAI.NumberTheory.RankCircuits.Collision
