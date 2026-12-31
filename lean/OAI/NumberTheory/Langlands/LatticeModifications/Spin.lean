module

public import OAI.NumberTheory.Langlands.LatticeModifications.Courier
import OAI.NumberTheory.Langlands.AG.Semantics

/-!
# Ferry and change of gauge
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch.Transfer

open Set _root_.CategoryTheory AG Space SlotLevel

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
  [ZeroCast k p] [PerfectRing k p] {n : ℕ} {E : Type} [Finite E]
  {σ : E ≃ E} {u v w : List (Step n E)} {L : SlotLevel v} {H : SlotLevel w}
variable [ChowBM k] [Biv (Space k)] [TrayAPI p k n E]
  {b : uAtlas p k σ w H.l ⟶ uAtlas p k σ v L.l}
  {F : GD.Map (H.world p k σ) (L.world p k σ) b}
  (r : Transfer L H F)

lemma spin_sight {A : CommAlgCat.{0} k} {I : Type} (hA : IsField A)
    {x : I → L.page p k σ A} {y : I → H.page p k σ A}
    (e : (L.world p k σ).arr A)
    (tgt : ∀ i, (L.world p k σ).tgt.app e = (atlas ..).app (x i))
    (ha : ∀ i z h, stemPage.app ((L.ribbon p k σ).act e z h) = x i ↔
      r.Aligned (stemPage.app z) (y i))
    (v : r.span.Valid) (d : H.canvas p k σ A) (hd) :
    Sight ((L.tray p k σ Unit).act e ((ferry v).f.app d) hd) d x y := by
  let G := L.world p k σ
  let P := L.ribbon p k σ
  let Q := L.tray p k σ Unit
  have pre (z) (ez : G.tgt.app e = (L.spine p k σ).app z) :
      ∃ a h, P.act e a h = z := by
    have hi := (G.src_inv _).trans ez
    refine ⟨P.act (G.inv.app e) z hi,by rw [P.app_act, G.tgt_inv],?_⟩
    rw [← P.act_comp _ _ _ (G.tgt_inv e) hi]
    refine (P.act_congr (G.inv_comp e _) rfl).trans (P.act_id _ z ((G.src_id _).trans ez))
  refine ⟨fun z z' => ∃ t h, P.act e (r.lo.app t) h = z ∧ r.hi.app t = z',
    fun z i => ?_,fun z => ?_⟩
  · constructor
    · intro hz
      have ez : G.tgt.app e = (L.spine p k σ).app z :=
        (tgt i).trans (congrArg _ hz.symm)
      obtain ⟨a,h,rfl⟩ := pre z ez
      obtain ⟨t,ea,et⟩ := (r.aligned_iff ((ha i a h).mp hz) a).mp rfl
      subst a
      exact ⟨_,⟨t,h,rfl,rfl⟩,et⟩
    · rintro ⟨z',⟨t,h,rfl,rfl⟩,hz⟩
      apply (ha i _ h).mpr
      rw [← hz]
      exact r.aligned_lo t
  · constructor
    · intro hp
      have w := Q.app_act e _ hd
      obtain ⟨a,h,rfl⟩ := pre z (w.symm.trans hp.over)
      have f := hp.act P (G.inv.app e)
        ((G.src_inv _).trans w.symm)
        ((G.src_inv _).trans (P.app_act e _ h).symm)
      change palette.Picked (Q.act _ (Q.act _ _ _) _) _ _ at f
      rw [Q.inv_act,P.inv_act] at f
      obtain ⟨t,k,ht,ea,_⟩ := ((ferries v).picked hA d a ()).mp f
      subst a
      exact ⟨_,⟨t,h,rfl,rfl⟩,ht⟩
    · rintro ⟨z',⟨t,h,rfl,rfl⟩,hp⟩
      exact (((ferries v).picked hA d (r.lo.app t) ()).mpr ⟨t,(),hp,rfl,rfl⟩).act P e hd h

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch.Transfer
