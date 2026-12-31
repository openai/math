module

public import OAI.NumberTheory.Langlands.LatticeModifications.EntryNoon
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Angle
import OAI.NumberTheory.Langlands.LatticeModifications.Certify
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneTender

/-!
# Bare day by horizontal slides
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open _root_.CategoryTheory PIT Supply Lab DG

theorem clearFilmLaw [CanvasLaw] [CastLaw] : ClearFilmLaw where
  clear k c := fun _ _ => k.same c _ _

theorem dayLaw [CanvasLaw] [CastLaw] [Test.RFLaw] [PackLaw]
    [Forge.DialLaw] [ZenithLaw] [ClearFilmLaw] [EveningLaw] :
    DayLaw where
  valid {_ I K _ T} x U p s := by
    have light {d F m} (h : x.Age U p s d F m) (c) :
        (x.stage U).Lights c F m := by
      have k := (ZenithLaw.polished h).toProduction
      exact Theme.Show.lights k.valid.ready (Venue.staffed (k.valid.bench c))
        (ClearFilmLaw.clear k c)
    have sale {d F m d' G n r}
        (a : x.Age U p s d F m) (b : x.Age U p s d' G n)
        (h : Theme.Records.Augment U F m G n r) (c) :
        (x.stage U).Sale c F m G n r := by
      have z := ZenithLaw.polished a
      obtain ⟨k⟩ := a.tillLink b h z.toProduction.toStocked
      refine ⟨light a c,light b c,a.includes b h,?_⟩
      rw [(x.stage U).cast_eq c (a.includes b h)]
      exact k.sold z (ZenithLaw.polished b) c c (F.safe_route G)
    exact ⟨ZenithLaw.polished,light,sale,fun a b h p q c =>
      EveningLaw.incl_iso a b h p q (sale a b h c)⟩

end OAI.NumberTheory.Langlands.LatticeModifications
