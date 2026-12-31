module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.PodiumPicture
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.PictureTiny
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.PictureFlash
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.PictureRead

/-! Readout theorem (categorical part of PodiumLaw). -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium

open DG Filter Topology

public theorem readout [BUP.Law] [Price.PeakAPI]
    {V : Podium} {K η A vol}
    {C : DGCat.{0}} [Stable C] {G : Enh C V.C} {f : Hear C} {X inp}
    (v : V.Valid K η) (s : V.Sharp K A) (o : V.Open K)
    (hv : 0 < vol) (t : V.Tiny K vol G f)
    (real : Realizes f X inp) :
    ∃ w, Readout UFrame.omega.f K vol inp w (G.comp X) := by
  obtain ⟨δ, -, hd, td⟩ := exists_seq_strictAnti_tendsto (0:ℚ)
  have tq : Tendsto δ UFrame.omega.f (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨td.mono_left UFrame.omega_le_atTop, .of_forall hd⟩
  have tr : Tendsto (fun i => (δ i : ℝ)) UFrame.omega.f (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun i => ?_⟩
    · have c : Continuous (fun q : ℚ => (q:ℝ)) := by fun_prop
      simpa only [Rat.cast_zero, Function.comp_def] using ((c.tendsto _).comp
        (td.mono_left UFrame.omega_le_atTop))
    · show 0 < (δ i : ℝ)
      exact_mod_cast hd i
  obtain ⟨P,_,_,h⟩ := focus v s t hv δ tr
  have c : P.Clear UFrame.omega.f K vol G f :=
    ⟨h.complete,h.reads v o t hv hd tq,fun _ => h.flash v⟩
  exact c.readout hv real

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium
