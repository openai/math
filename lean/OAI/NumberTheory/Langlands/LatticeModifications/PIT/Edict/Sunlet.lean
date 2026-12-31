module
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Drawer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-! # Tester packets from a single pure-step word -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac


namespace Edict
variable {I D ι : Type} [AddCommGroup D] {M : Machine I} (e : Edict M D ι)
variable (w : Col → ℚ) (y : D)

structure Sunlet where
  bag : I → Tokens
  steps : ∀ i, (bag i).Steps
  ok : e.program.ok ⟨.word bag (fun _ => tUnit _), ⟨w,fun _ => w,y⟩⟩

variable {e w y} (s : e.Sunlet w y)

@[implicit_reducible]
def Sunlet.packet : e.Packet := ⟨_,s.ok⟩


lemma Sunlet.rank : PIT.rank M e.st.U s.packet.val.box = 1 :=
  (tendsto_const_nhds.congr' (.of_forall fun _ =>
    ((weight_word ..).trans (Bench.rank_unit _)).symm)).limUnder_eq

theorem hasSunlet {l} (o : Opening e.st.U e.st.K e.st.F l) (roles : ManyRoles e.st.U e.roles)
    (onF : e.st.F.supports w) (nn : 0 ≤ w) (y) :
    Nonempty (e.Sunlet w y) := by
  obtain ⟨j,d,_⟩ := o.fresh roles Spare.empty.roleSpare
  let bag i := (l i).bar 0 (j i) 0 w
  obtain ⟨u,a⟩ := d.bar (Wallet.const o.1 (x:=0) (fun _ _ => rfl))
    (Wallet.const o.1 onF) (.of_forall fun _ => le_rfl) (.of_forall fun _ => nn)
  let x i := tUnit (M.N i)
  have v := (Batch.use_word bag x).symm ▸ (show Usage _ _ _ _ bag from u)
  refine ⟨⟨bag,fun _ => Lane.bar_steps,⟨⟨⟨.const onF,v.toAllowed,?_⟩,v,
    ⟨1,.of_forall fun _ => ((weight_word ..).trans (Bench.rank_unit _)).le⟩⟩,trivial⟩⟩⟩
  filter_upwards [a] with i h j
  change deg (PIT.word (((Batch.word bag x) i).term j)) = _ ∧ _
  rw [Batch.word_term]
  exact ⟨rfl,h.2.trans (sub_zero _)⟩

end Edict

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
