module

public import OAI.NumberTheory.Langlands.Stock.Synth
public import OAI.NumberTheory.Langlands.AmpBuild
public import OAI.NumberTheory.Langlands.Concerto
import OAI.NumberTheory.Langlands.Stock.AmpSound
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! # Stock synthesis -/

namespace OAI.NumberTheory.Langlands.Stock

open scoped Ac

private theorem dense_seq {A B C : Ac} [Abel B] [Abel C] {F : AF A B} {G : AF B C}
    (d : F.SubquotDense) (e : G.SubquotDense) (h : G.Exact) :
    (F.seq G).SubquotDense := by
  intro Z
  obtain ⟨Y, _, i, p, hi, hp⟩ := e Z
  obtain ⟨X, _, j, q, hj, hq⟩ := d Y
  let T := (G.map q).pull i.range
  have l : (T.incl ≫ₐ G.map q).range = i.range := by
    rw [Mor.range_seq, T.range_incl]
    exact (h.map_epic hq).push_pull _
  obtain ⟨g, eg⟩ := hi.exists_lift _ l.le
  have hg : g.Epic := by
    intro x
    have r : i x ∈ (g ≫ₐ i).range := by rw [eg,l]; exact ⟨x,rfl⟩
    obtain ⟨y, e⟩ := r
    rw [Mor.seq_apply] at e
    exact ⟨y, hi e⟩
  exact ⟨X, _, _, _, T.incl_monic.seq (h.map_monic hj), hg.seq hp⟩

variable [HasRealizations.{0}] [RankQuotients.{0}] [Reamp.{0}]

public theorem synth : Synth where
  create {K H} _ _ _ _ _ {S B} _ m d _ L s c := by
    have sizes := m.wireSys.exists_mass
    obtain ⟨w, A, a, g, u, e⟩ :=
      ampBuild (WireSys.ofCategory H) (L.after m) s
    have sc : w.F.Scales 1 := by
      refine AF.scales_one_iff_rk.mpr fun X Y f => ?_
      have t := A.base.rk_app (X := Y) f.range
      have l : A.base f.range = (w.F.map f).range := by
        rw [← Mor.push_top, ← Mor.push_top]
        exact (A.base.app_map f _).trans (congrArg _ A.base.app_top)
      rw [l] at t
      change (len _).sb _ / w.port.W = _ at t
      rwa [u, div_one] at t
    have r : (w.pull m).Sound :=
      sound_amp (P := m.wireSys) (w.pull m) A.upstream (A.upstream_full a) c u
        (dense_seq d e sc.exact)
    refine ⟨⟨w, A, ⟨u, ?_, r.rich, r.split⟩, a, g, sizes⟩⟩
    intro x hx
    obtain ⟨X, he⟩ := r.avail x hx
    exact ⟨m X, he⟩

end OAI.NumberTheory.Langlands.Stock
