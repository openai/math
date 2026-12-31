module

public import OAI.NumberTheory.Langlands.LatticeModifications.TokensMS.Recipe
public import OAI.NumberTheory.Langlands.LatticeModifications.ChartKit
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.CloseCol

/-!
# Recognizing the recipe through chart data
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Supply Dust PIT Filter
open scoped Ac

namespace TokensMS

variable {K L N : Ac.{0}} [Tensor K] [Tensor L] [Tensor N] {S : Script}

lemma fresh_quotient {m : Mill K Badge} {G : TFun K N}
    {p : Chart m G} {B : Badges} {r : N → ℝ} (q : p.Quotient B)
    (h : m.Heated B) (l : p.mill.Light r B) :
    Fresh p.mill B r := by
  intro H s j hj
  have rb := (h H s j hj).map G.toSTFun
  let e := G.bipIso (m.b.v j) (m.b.v j)
  refine ⟨_, _, p.db j, ⟨bip.map (p.base j).up (p.base j).up ≫ₐ e.inv, ?_⟩, ⟨rb,l H s⟩, ?_⟩
  · have t := q.split (Finset.mem_powerset.mp (s hj))
    change _ ≫ₐ p.π j = _ at t
    change (bip.map (p.base j).up (p.base j).up ≫ₐ e.inv) ≫ₐ e.hom ≫ₐ bip.map (p.π j) (p.π j) = aid (bip (p.base j).v (p.base j).v)
    rw [Mor.seq_assoc,IsoA.inv_hom_seq,bip.map_seq_map,t,bip.map_aid]
  · simp only [Spigot.post, Spigot.map, Chart.mill,Mor.seq_assoc]
    rfl

lemma via {x : Emission.Year L S} {m : S.Record}
    (names : m.tray.Names)
    {a : Mill K Badge} {G : TFun K x.bench.N}
    {p : Chart a G} (h : p.Valid m.tray.badges)
    (l : p.mill.Light x.bench.rank m.tray.badges)
    (heat : a.Heated m.tray.badges)
    (gear : x.gear m = p.gear m.tray) :
    PartialRecipe x m p.weave := by
  have := colKit
  have g := Book.grade_spec (ColKit.valid names h.signed)
  exact ⟨h.signed,l,fresh_quotient h.quotient heat l,
    gear.symm ▸ g.2,gear.symm ▸ g.1⟩

end TokensMS

end OAI.NumberTheory.Langlands.LatticeModifications
