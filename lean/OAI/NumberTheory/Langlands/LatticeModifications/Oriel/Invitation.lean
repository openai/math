module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Wh
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Gadget
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Arsenal

/-! # Ordinary record data exist at every width -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open Supply PIT Emission XP
open scoped Ac Topology


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {t : Narrow x}
  {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {b : x.Buttons} {s : ℕ → ℕ}

def Ordinary (w : (x.scene U F m).seed.Obj) :=
  Tendsto (fun i => ((x.machine m).bench i).rank (w.1.val.aux i)) U.f (𝓝 1)

lemma ordinary_of_rankOne (w : (x.scene U F m).seed.Obj)
    (hw : PIT.RankOne (x.machine m) U w.1.val.aux) : Ordinary w :=
  tendsto_const_nhds.congr' (hw.mono fun _ h => h.symm)

theorem ordinary_seed (h : t.Backed U F a m b s) (x₀ : F → ℚ) :
    ∃ w : (x.scene U F m).seed.Obj, w.1.val.width = F.extend x₀ ∧ Ordinary w := by
  obtain ⟨_,hd⟩ := h
  have age := hd.age
  obtain ⟨_,stock⟩ := age.decks.wellStocked.has_opening
  have rs := age.scenery.rolesSeed
  have sx := F.supports_extend x₀
  obtain ⟨X,u,g⟩ := stock.signedAmmo rs Buffered.empty sx
  refine ⟨(⟨⟨X,F.extend x₀,fun _ => tUnit _⟩,?_⟩,0),rfl,
    ordinary_of_rankOne _ (.of_forall fun _ => Bench.rank_unit _)⟩
  exact ⟨u, (Approaches.const sx).congr (g.mono fun _ a => a.2.2.1.symm),
    1, .of_forall fun _ => (Bench.rank_unit _).le⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel

