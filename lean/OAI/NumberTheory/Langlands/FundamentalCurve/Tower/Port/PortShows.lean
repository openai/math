module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Port.PortDrop
public import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.BeamArc
import OAI.NumberTheory.Langlands.FundamentalCurve.Ledger.PageArc

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open TimeGroup _root_.MeasureTheory Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y i : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal


namespace Port

variable [StageCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
variable (P : T.Port y i) (A : T.Atlas) [A.Valid]
    {w u : NNReal} {d : T.Z → ℝ} {f : Profile T.K}
open Ledger WireSys


variable (T)

theorem exists_large (hi : i ≠ y) {S : Set T.Z} (hc : IsCompact S) :
    ∃ P : T.Port y i, S ⊆ interior (P.U : Set _) := by
  obtain ⟨D,hc,sub⟩ := exists_compact_superset (hc.insert 1)
  obtain ⟨e,d,_,_⟩ := T.exists_diagonal y
  let V : Profile.Cell T.K := ⟨D,hc.measurableSet,hc.closure⟩
  have pos : 0 < V.size := ENNReal.toReal_pos
    (Measure.measure_pos_of_mem_nhds _ (mem_interior_iff_mem_nhds.mp (sub (Set.mem_insert _ _)))).ne'
    hc.measure_lt_top.ne
  exact ⟨⟨e,d,hi, V,pos⟩, (Set.subset_insert _ _).trans sub⟩

theorem exists_point (hi : i ≠ y) (z : T.Z) :
    ∃ (P : T.Port y i) (ζ : P.Pt), P.addr ζ = z := by
  obtain ⟨P,h⟩ := exists_large T hi (S := {z}) isCompact_singleton
  exact ⟨P,P.address.exists_eq (h rfl)⟩

variable {T}

theorem exists_fits (hi : i ≠ y) (hf : f.mass ≤ w) :
    ∃ P : T.Port y i, P.Fits w f := by
  obtain ⟨P,h⟩ := exists_large T hi f.hasCompactSupport
  exact ⟨P, endDate_profile hf, fun _ hz => by
    by_contra hv; exact hz (interior_subset (h (subset_tsupport _ hv)))⟩

theorem shows (hi : i ≠ y) (j : Atlas.Book i (A.page y i)) (hf : f.mass ≤ w)
    {p : T.Z → ℝ → WinRead (T.prod J)} (hp : WinRead.Scope (kappa T.K) p)
    (same : ∀ (P : T.Port y i) (ζ : P.Pt) s, (p (P.addr ζ) s).Same (P.read ζ s)) :
    (A.arc y i).Shows (kappa T.K) w f p := by
  obtain ⟨P,h⟩ := exists_fits hi hf
  apply Arc.shows_of_beam (ν := P.law) (addr := P.addr) hp h.1
  intro d hd
  obtain ⟨g,rfl⟩ := exists_profile hd
  have hg : P.Fits w g := ⟨h.1.earlier hd, fun z hz =>
    le_antisymm ((hd.le z).trans (h.2 z hz).le) (hd.nonneg z)⟩
  have b := P.complete A default hg
  refine ⟨_, { b.beam with
    factor := b.beam.factor.trans j.valid.mult.symm
    base := fun X => by rw [j.valid.mult]; exact b.beam.base X
  }, ⟨(j.valid.ready hg.1.fits).packet, ?_⟩, Eventually.of_forall fun ζ => same P ζ _⟩
  intro c hc X x
  obtain ⟨k,rfl⟩ := exists_profile hc
  exact (P.drop_all A _ hg j (hg.1.earlier hc).fits x).lands b

end Port
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
