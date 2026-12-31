module

public import OAI.NumberTheory.Langlands.Active.Rote
public import OAI.NumberTheory.Langlands.Porthole.Core
public import OAI.NumberTheory.Langlands.Amplifier
import OAI.NumberTheory.Langlands.Porthole.Emb.RoteEmb
import OAI.NumberTheory.Langlands.Porthole.RotePrefix

/-! # Amplifying preserves rote -/

public section
namespace OAI.NumberTheory.Langlands.Porthole
open Filter

variable {A C D : Ac.{0}} [Tensor A] [Abel C] [Measured C] [Abel D] [Measured D]
    {F : AF A C} {G : AF A D}
    (p : Porthole F) (q : Porthole G)
    {S : Store.{0}} {L : ChartBook S} {m : PackOn L A}
    {B : Ac.{0}} [Tensor B] [Abel B] [Measured B] {r : TFun B A}

lemma amplify_rote (e : p.W = q.W) (v : p.sys.Amplifier m q.sys) (h : v.Full)
    (w : p.active.Rote r) : q.active.Rote r := by
  intro x n f
  obtain ⟨a,k⟩ := (eventually_all.mpr
    (fun i => h.eventually_close (q.tag (G.graphSb (f i))))).exists
  let s : (p.prefixPort _ (v.small a)).Emb q := v.hide a
  choose g u using fun i => (k i).elim fun _ t => s.lift_graph (f i) t
  rw [← funext u]
  exact s.rehearses e (p.prefix_rote _ _ w) g

end OAI.NumberTheory.Langlands.Porthole
