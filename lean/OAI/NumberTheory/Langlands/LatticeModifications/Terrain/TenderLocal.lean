module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tender
import OAI.NumberTheory.Langlands.LatticeModifications.ColorSlide
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
The actual query depends on colors and sides only on the given face.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Supply

namespace Terrain

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {w : Sigils}
variable [GenericKit.{0}] [VelocityKit.{0}] {B : Backdrop}
    (o : Outpost B) {l : S.Scope o.p} {y : ℕ → S.QuakeShape}

private lemma rect_eq {v : Venue l y} {c d : Col → S.clock.Color} {s r : Col → Bool}
    (hc : ∀ a ∈ w.forget.face, c a = d a) (hs : ∀ a ∈ w.forget.face, s a = r a)
    {Z} (P : v.Pose Z) :
    o.vox.rect ⟨c,s,v⟩ w P = o.vox.rect ⟨d,r,v⟩ w P := by
  apply o.vox.weave.tuck_congr
  intro i hi
  have e : i.1.col ∈ w.forget.face :=
    Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hi)
  unfold Vox.signalCut
  split
  · unfold Venue.Pose.songs Venue.Pose.site
    dsimp only [sched]
    rw [hc _ e, hs _ e]
  · rfl

theorem rects_eq {t u : Terrain l y} (v : t.venue = u.venue)
    (hc : ∀ a ∈ w.forget.face, t.colors a = u.colors a)
    (hs : ∀ a ∈ w.forget.face, t.side a = u.side a) :
    rects o t w = rects o u w := by
  rcases t with ⟨c,s,e⟩
  rcases u with ⟨d,r,f⟩
  change e = f at v
  subst f
  funext n
  unfold rects
  rw [funext (rect_eq o hc hs)]
  rfl

theorem tender_local {t u : Terrain l y} (v : t.venue = u.venue)
    (hc : ∀ a ∈ w.forget.face, t.colors a = u.colors a)
    (hs : ∀ a ∈ w.forget.face, t.side a = u.side a) :
    tender o t w = tender o u w := by
  have sl : t.sched.Slides u.sched w.forget.face (fun _ => 0) :=
    ⟨rfl, fun a ha => by rw [ClockData.shift_zero]; exact (hc a ha).symm⟩
  unfold tender unit
  rw [rects_eq o v hc hs, sl.harvest le_rfl, sl.unit le_rfl]
  simp only [ClockData.vol_zero, Finset.prod_const_one, mul_one, div_one]

end Terrain
end OAI.NumberTheory.Langlands.LatticeModifications
