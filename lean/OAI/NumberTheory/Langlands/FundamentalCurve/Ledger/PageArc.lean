module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ledger.Page.PageBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.Transport.ArcTransport
public import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ObsBasic

/-!
# Constructing an arc page by page
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ledger

open _root_.MeasureTheory TimeGroup
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {E : Ledger S}
    {w u : NNReal}

section
variable {Ω : Type} (j : (Ω → ℝ) → E.Page) {d : Ω → ℝ}

@[instance_reducible]
def arc : Arc S E.T Ω where
  mult := E.mult
  kernel w d := (j d).K w
  wCut w d := (j d).jet w

theorem transport {s : ℝ} (h : (j d).Holds s)
    {q} (t : (j d).Travels s id q) (hw : s ≤ w) (hu : w ≤ u) :
    (arc j).Transport (E.rad q w u) d where
  pre x := t hw hu x
  fills X := Page.Travels.fills (σ := Obs.id _) t h hw hu X

theorem packet [MeasurableSpace Ω] {μ : Measure Ω} (hd : Arc.EndDate μ w d)
    (h : (j d).Holds (∫ z, d z ∂μ)) :
    (arc j).Packet μ w d where
  toEndDate := hd
  mult_pos := h.pos
  mass := h.mass w
  rk_kernel := h.rk_K hd.fits
  wCut_top := h.top hd.fits
  wCut_bot := h.bot hd.fits _
  wCut_inc f _ _ := h.inc hd.fits f
  rk_wCut := h.rank hd.fits
  wCut_lcyl := h.lcyl hd.fits

end

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G]
    {a b : Profile G}

theorem earlier_profile (h : a ≤ b) : Arc.Earlier a b :=
  ⟨a.nonneg, a.measurable, h⟩

theorem exists_profile {c} (h : Arc.Earlier c b) : ∃ a : Profile G, a.toFun = c := by
  refine ⟨⟨c, { measurable := h.measurable, hasCompactSupport := ?_, bdd := ?_ },
    h.nonneg⟩, rfl⟩
  · refine b.hasCompactSupport.mono fun x hx e => hx ?_
    exact le_antisymm ((h.le x).trans e.le) (h.nonneg x)
  · obtain ⟨r,hr⟩ := b.bdd
    refine ⟨r, fun x => ?_⟩
    rw [Real.norm_of_nonneg (h.nonneg x)]
    exact (h.le x).trans (by simpa only [b.norm_apply] using hr x)

def asProfile : (TimeGroup G → ℝ) → Profile G :=
  Function.invFun Profile.toFun

@[simp] theorem asProfile_apply (a : Profile G) : asProfile a = a :=
  Function.leftInverse_invFun Profile.coe_injective a

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

theorem endDate_profile (hw : b.mass ≤ w) : Arc.EndDate (kappa G) w b :=
  ⟨b.nonneg, b.measurable, b.integrable, hw⟩

theorem ready (j : (TimeGroup G → ℝ) → E.Page)
    (h : ∀ a : Profile G, (j a).Holds a.mass)
    (r : ∀ {w : NNReal} {a b : Profile G}, a ≤ b → b.mass ≤ w → ∀ {X} (x : S.pred X),
      (j b).jet w x ⊔ (j a).den w X = (j a).jet w x)
    (hw : b.mass ≤ w) :
    (arc j).Ready (kappa G) w b where
  toPacket := packet j (endDate_profile hw) (h b)
  packet hg := by
    obtain ⟨a,rfl⟩ := exists_profile hg
    exact packet j (endDate_profile ((Profile.mass_le_mass hg.le).trans hw)) (h a)
  restrict hf hg _ x := by
    obtain ⟨b',rfl⟩ := exists_profile hg
    obtain ⟨a,rfl⟩ := exists_profile hf
    exact r hf.le ((Profile.mass_le_mass hg.le).trans hw) x

end OAI.NumberTheory.Langlands.FundamentalCurve.Ledger
