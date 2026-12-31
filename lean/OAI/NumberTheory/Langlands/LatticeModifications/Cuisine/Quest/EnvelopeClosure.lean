module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.EnvelopeLaw.Envelope
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.ScaleDown
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Slot

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

open PIT Sleeve Supply Cube Filter
open scoped Ac Topology

open ScaleDown

theorem envelopeLaw : EnvelopeLaw where
  redeem := by
    intro I M _ Z _ s _ p wide r fee J l _ r' fee' y b n Y P f g ok t k h redeem
      x a pose A m E c pos pack
    let u (v : Vtx n) := x + level v • y
    let amt (v : Vtx n) := a + level v • b
    let B := strideBox f A E
    have hw : ∀ v, wide (u v) := fun v => (pose v).1
    have send (v w) (e : Edge v w) :=
      let le : u v ≤ u w :=
        add_le_add_right (nsmul_le_nsmul_left h (by rw [e.level]; omega)) x
      g.sends (hw v) (packed_swell pack v) (hw w) (packed_swell pack w)
        le (.of_forall fun _ => le) (B.edge v w e)
    refine ⟨fun v w e => ⟨send v w e, le_top⟩, fun z => ?_⟩

    let tot (q : Recipe s.U p Z) v := q.total z (u v) (B.obj v)
    let d v w e := mealMap s.U p (B.edge v w e)
    have asm0 {q : Recipe s.U p Z} {μ} (hg : q.Good s wide μ) (v) :
        Assembly z (q.k (u v) (B.obj v)) (fun i => c * μ (u v) i) (tot q v).β :=
      earns_test hg (hw v) (packed_swell pack v) z

    let δ (q : Recipe s.U p Z) v w e := act (tot q v).β (tot q w).β (d v w e)
    change NoGap (fun v => (tot r v).obj) (δ r)
    apply noGap_of_limit (l := l) (fun j v => (tot (r' j) v).obj) (fun j => δ (r' j))
    · intro v
      rw [(asm0 g v).attains]
      refine ((t _ (hw v) z).const_mul c).congr' ?_
      exact ok.mono fun j hj => (asm0 hj v).attains.symm
    · have kl := eventually_all.mpr fun v => k _ (hw v) (packed_swell pack v)
      filter_upwards [ok, redeem, kl] with j gj redeemj rel
      have honors : ((r' j).wage wide).Honors B u amt := redeemj x a pose pos pack

      have row v : Row r (r' j) (fun i => c * fee (u v) i) (fun i => c * fee' j (u v) i)
          (u v) (B.obj v) :=
        ⟨earns_test g (hw v) (packed_swell pack v), earns_test gj (hw v) (packed_swell pack v), rel v⟩
      exact ⟨honors.clears z, _, fun v => (row v).epi z,
        fun v w e => (row v).comm z (row w) _ (send v w e) (honors.edges v w e).sends⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
