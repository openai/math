module

public import OAI.NumberTheory.Langlands.LatticeModifications.SiestaLaw.BridgeLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.ShortDay.Shift
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.ShortDay.Polished
public import OAI.NumberTheory.Langlands.LatticeModifications.Evenfall
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee
public import OAI.NumberTheory.Langlands.LatticeModifications.Eden
public import OAI.NumberTheory.Langlands.LatticeModifications.EntryTwilight
public import OAI.NumberTheory.Langlands.LatticeModifications.Certify
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneTender

/-!
# Overlay comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply PIT _root_.Filter _root_.CategoryTheory DG Lab Emission Years

theorem siestaLaw [Bare.Hand] [OpenWater] [Bare.HandLaw]
    [Upper.Theorem] [Forge.DialLaw] [GridLaw] [Forge.WheelLaw] [SwitchgearAPI]
    [CanvasLaw] [CastLaw] [Test.RFLaw] [PackLaw]
    [ClearFilmLaw] [Lab.BookLaw]
    (green : ∀ [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {x : Years K T} {U : UFrame I} {p : x.Buttons} {s d F m}, x.ShortDay U p s d F m →
      ∀ c, ((x.stage U).hedge m F).grove.Green (((x.stage U).scene F m).gen c)) : SiestaLaw where
  green h := green h
  sheen h := h.sheen
  saleIso {_ I K _ T x U p s a d F m n r} f g h ma cf c := by
    have light {d m} (h : x.ShortDay U p s d F m) :
        (x.stage U).Lights c F m := by
      have k := h.sheen.1.toProduction
      exact Theme.Show.lights k.valid.ready (Venue.staffed (k.valid.bench c))
        (ClearFilmLaw.clear k c)
    have z := f.sheen.1
    have w := g.sheen.1
    obtain ⟨k⟩ := f.link g h z.toProduction.toStocked
    have sale : (x.stage U).Sale c F m F n r := by
      refine ⟨light f,light g,f.includes g h,?_⟩
      rw [(x.stage U).cast_eq c (f.includes g h)]
      exact k.sold z w c c (F.safe_route F)

    have ref := sale.includes.refuge
      ((x.stage U).retains f.decks g.decks (Finset.singleton_subset_iff.mpr ma)
        ⟨a,Finset.mem_singleton_self _,cf⟩ (.of_forall fun _ _ _ _ _ _ _ => trivial))
      f.age.hedge_soil.role (green g c)
    exact ⟨sale,sale.iso_of_resolves (z.toProduction.valid.tiny _) ref.resolves⟩

end OAI.NumberTheory.Langlands.LatticeModifications
