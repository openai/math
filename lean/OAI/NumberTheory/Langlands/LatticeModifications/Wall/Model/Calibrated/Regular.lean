module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Post
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Near.TuneBox
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallPlateau

/-!
# Sticker regularity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter Topology AG Campaign

namespace Model.Calibrated
variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {D : Setting R} {O : Layer S} {T : Trait S}
  {M : Model O T} {r : Reading D O} {t : unitBall F.K} {C : Scene S F}
  (cal : M.Calibrated r t C)

include cal

lemma patterned (d) : Sticker.Patterned (M.post r t C d) C.ball := by
  intro s x c hc ε hε
  obtain ⟨f,rfl⟩ := Scene.strings_surjective x
  filter_upwards [(r.lc f.pilot.badge.inspector _).mem_nhds (show s ∈ _ from rfl)] with b hb y hy
  obtain ⟨g,rfl,k⟩ := Scene.Near.exists_framed hy (.const hc)
  change |M.read r t _ b d - M.read r t _ s d| ≤ ε
  have e : f.pilot.badge = g.pilot.badge := (k.aligned hc).badge
  rw [cal.of_pick_eq g (s := b) (s' := s) (by rw [← e]; exact hb),
    sub_self,abs_zero]
  exact hε.le

lemma plateau [PlateauAPI R] (nice : M.Nice) (d) :
    ∀ᶠ c in atTop, Sticker.Plateau (M.post r t C d) C.ball c := by
  filter_upwards [PlateauAPI.plateau nice r cal.pos d, eventually_gt_atTop 0] with c h hc s x y hy
  obtain ⟨f,rfl⟩ := Scene.strings_surjective x
  obtain ⟨g,rfl,k⟩ := Scene.Near.exists_framed hy (.const hc)
  change M.read r t _ _ d = M.read r t _ _ d
  rw [← cal.reads _ _ f rfl, ← cal.reads _ _ g rfl]
  exact h _ _ (k.aligned hc).symm s

lemma regular [PlateauAPI R] (nice : M.Nice)
    (bound : ∀ d, ∃ B, ∀ a : M.farm.param.Touch, |a.eval d| ≤ B) (d) :
    ∃ c, Sticker.Regular (M.post r t C d) C.ball c := by
  obtain ⟨B,k⟩ := bound d
  obtain ⟨c,p⟩ := eventually_atTop.mp (cal.plateau nice d)
  refine ⟨c,?_, M.post_natural r t C d, fun x => (cal.locally d x).continuous, p, cal.patterned d⟩
  refine ⟨|-Real.log ‖t‖| * B, fun s x => ?_⟩
  obtain ⟨a,h⟩ := cal.post s x
  rw [h d,abs_mul]
  exact mul_le_mul_of_nonneg_left (k a) (abs_nonneg _)

end Model.Calibrated
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
