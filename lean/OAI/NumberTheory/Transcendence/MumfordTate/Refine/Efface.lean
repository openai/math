module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.RefineDegree
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Etale
import OAI.NumberTheory.Transcendence.MixedTate.Cell.PeelCoh

/-! # Bottom effacement -/

public section
open CategoryTheory AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence.Refine
open Cube Cell ZArrow

theorem BottomEffacement.assemblyStep [Cell.LocalVanishing.{0,0}] [PunchIso.{0,0,0,1,0}] :
    BottomEffacement where
  efface {K} _ _ s A _ X d n hd he x := by
    let P := Betti.via (SFT.anFunctor s) A
    have b (i) (h : X.deg i = d) : X.BotDegree i := fun j ↦ h.trans_le (hd j)
    have e (i) (h : X.deg i = d) : X.deg i + (n-d) = n := by omega
    have choose_cov (i) : ∃ (Y : SchFT K) (f : Y ⟶ X.X i), etaleSurj f ∧
        ∀ h, (P.map f.op).H (n-d) (X.botRestr P i (b i h) (e i h) x) = 0 := by
      by_cases h : X.deg i = d
      · obtain ⟨Y,f,hf,hs,hx⟩ := he i h (X.botRestr P i (b i h) (e i h) x)
        exact ⟨Y,f,⟨hf,hs⟩,fun _ ↦ hx⟩
      · exact ⟨_,_,etaleSurj.id_mem _,fun h' ↦ (h h').elim⟩
    choose Y f hc hx using choose_cov
    have bound : CubeBound (etaleSurj (S := Sp K)) :=
      fun {_} _ _ _ cart cov s A _ n hn ↦ vanish_etale s cart cov A n hn
    obtain ⟨Z,g,hg,h⟩ := refine_degree bound n d X f hc
      (fun i hi ↦ (not_lt_of_ge (hd i) hi).elim)
    have l (j) : d ≤ Z.deg j := by
      obtain ⟨i,hi,-⟩ := h j
      exact (hd i).trans hi

    let c := Z.through d
    have fixdeg (j : c.Lo) : Z.deg j.val = d := le_antisymm j.prop (l _)
    refine ⟨Z,c.high,g,c.proj,hg,Z.through_high _,
      Cut.exact_of_botRestr_zero P c (fun j k ↦ (fixdeg j).trans_le (l k)) _ ?_⟩
    intro j
    obtain ⟨i,hi,-,hi'⟩ := h j.val
    have ei := le_antisymm (hi.trans_eq (fixdeg j)) (hd i)
    obtain ⟨a,row⟩ := hi' ei (fixdeg j)
    refine ⟨n-d, by rw [fixdeg]; omega, ?_⟩
    rw [pullHB, row.botRestr_pull P _ (b i ei) _ (e i ei), act_of, op_comp, P.map_comp,
      Cx.comp_H, AddMonoidHom.comp_apply, hx i ei, map_zero]

end OAI.NumberTheory.Transcendence.Refine
