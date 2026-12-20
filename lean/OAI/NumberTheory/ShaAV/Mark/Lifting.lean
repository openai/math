module

public import OAI.NumberTheory.ShaAV.Mark.API
public import OAI.NumberTheory.ShaAV.Mark.PacketArith
public import OAI.NumberTheory.ShaAV.Mark.JetAnalytic
import OAI.NumberTheory.ShaAV.Mark.Linear

/-! ## Lifting at good places -/

public section

namespace SAV.Mark

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC MvPowerSeries Filter

variable [NNData] [MetricKit]

lemma lifting [NNTheory] [DiscKit] [PacketKit]
    (arc : ∀ {X : AV} {K : Amb}, X.Defined K → (X.param.arc 0).Rat K) :
    Lifting where
  solveMarks X _ _ _ := by
    refine ⟨X.jetSlack + X.e + 3, ?_⟩
    filter_upwards [eventually_good X] with p hp e K hK m L _ hL z hz i hi b hb hb'
    have S : Setup X e K m L (fun _ : Unit => z) (fun _ => i) :=
      ⟨hp e, hK, fun _ => hz, fun _ => hi, by simp [Pairwise], by simp; omega⟩
    obtain ⟨r,hr,hri⟩ := S.solve (b := fun _ => b) (fun _ => hb')
    obtain ⟨P,hP,hsmall,huniq⟩ := column_projector (World.fin e).v Mist.Ultra.na S.system
    refine ⟨(rowForm X L (P r)).val, (rowForm X L (P r)).property,
      rowForm_cov hK ?_, rowForm_fee (hp e).slack (hsmall r hri),
      S.system_eq.mp ((hP r).trans hr) ()⟩
    intro g hg
    exact huniq r _ ((S.galois (arc hK) (fun _ => hb) hg ((hP r).trans hr)).trans hr.symm)
      (fun d hd => by simp [hd])
  observations X _ _ := by
    filter_upwards [eventually_good X] with p hp e K hK n L z hz
    obtain ⟨i,hi⟩ := X.exists_peak (.fin e) z
    let σ : Fin (n ^ X.g) ≃ (Fin X.g → Fin n) := Fintype.equivOfCardEq (by simp)
    let β := fun j => Finsupp.equivFunOnFinite.symm (fun k => (σ j k).val)
    refine ⟨fun j => (coeff (β j)).comp (jetLM hi.ne L),
      fun f hf j => jet_mem hK (arc hK) hz i hf (β j), ?_⟩
    intro f hf
    refine ⟨fun j => jet_coeff_le (hp e).disc (hp e).slack hi f.property hf (β j), ?_⟩
    intro h
    apply jet_small (hp e).disc (hp e).slack hi f.property hf (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt))
    intro d hd
    obtain ⟨j,hj⟩ := σ.surjective (fun k => ⟨d k, (d.le_degree k).trans_lt hd⟩)
    have : β j = d := by ext k; simp [β,hj]
    rw [← this]
    exact h j

end SAV.Mark
