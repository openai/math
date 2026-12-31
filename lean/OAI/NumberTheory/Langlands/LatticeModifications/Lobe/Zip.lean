module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.Action
public import OAI.NumberTheory.Langlands.LatticeModifications.Lobe.Creation

/-!
# Marked creation is pushforward from the lobe
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lobe

open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {w : List (Step n E)}
  (l : Lobe p k w)
  {σ : E ≃ E} {T U : Space k} (f : T ⟶ marked p k σ ([] : List (Step n E)))


variable
  [BM (Space k)] [Biv (Space k)] [Good (pt k)]
  [MarkActionLaws p k n E] [PairProper p k n E]
  [ChainOrientation p k n E] [ChainOrientationLaws p k n E]

/-- Take a slice of the lobe over a marked base (`f`, e.g. the standard
postmark). Creating is pushing the decorated class from that slice along
the literal path lift. -/
lemma zip [Good T] (h : l.Proper) {a : U ⟶ l.space} {b : U ⟶ T}
    (s : IsPullback a b l.base ((f ≫ marked.forget ..) ≫ chain.src ..))
    (ht : BProper T.toPt) :
    ∃ g : U ⟶ marked p k σ w, g ≫ marked.forget .. = a ≫ l.path ∧
      ∀ {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : J p k n σ →* Module.End ℂ W)
        (α : Op l.base) (x : CH T) (m : W),
        MarkCH.act ρ (l.create α) (MarkCH.of ρ ht f x m) =
          MarkCH.of ρ (proper_toPt (h.base.base s) ht) g (α.act s x) m := by
  let v := f ≫ marked.forget ..
  let r := chain.src p k ([] : List (Step n E))
  let u := v ≫ r
  let j := pair.fst p k [] w
  have lo : IsPullback v (𝟙 _) r u := .of_vert_isIso ⟨(Category.id_comp u).symm⟩
  have hi := pb.isPullback j v
  have t : IsPullback (pb.fst j v) (pb.snd _ _) (j ≫ r) u := by
    simpa only [Category.comp_id] using hi.paste_vert lo
  have factor : l.pairIn ≫ j ≫ r = l.base := l.pairIn_src
  let q := t.lift (a ≫ l.pairIn) b (by rw [Category.assoc, factor]; exact s.w)
  have fst : a ≫ l.pairIn = q ≫ pb.fst _ _ := (t.lift_fst ..).symm
  have snd : q ≫ pb.snd _ _ = b := t.lift_snd ..
  have mid : IsPullback a q l.pairIn (pb.fst _ _) := by
    apply (t.paste_vert_iff fst).mp
    rw [snd, factor]
    exact s
  refine ⟨q ≫ marked.next f w, ?_, ?_⟩
  · rw [Category.assoc]
    change q ≫ pb.fst _ _ ≫ pair.snd .. = _
    rw [← Category.assoc, ← fst, Category.assoc, pairIn_snd]
  intro W _ _ ρ α x m
  have proper := h.into.base mid
  have charge : Op.act (l.create α) hi x = BM.push q (α.act s x) := by
    have first : (chain.orient ..).act lo x = x := by
      rw [chain.orient_nil]
      have e := (BEquiv.iso r).push_op lo x
      rwa [push_id] at e
    have hj : BRep j := (pair.fst_proper ..).rep
    calc
      _ = Op.act (Corr.rel (l.create α)) t x := by
        rw [Corr.rel, Op.thenAsₗ_apply,
          Op.thenAs_act _ _ (.iso _) hj lo hi (Category.comp_id _), first]
      _ = _ := by
        rw [rel_create, Op.post_act α h.into (hj.comp (.iso _)) t mid snd s]
  rw [MarkCH.act_of, charge, MarkCH.push ρ proper _ (proper_toPt (h.base.base s) ht)]

end OAI.NumberTheory.Langlands.LatticeModifications.Lobe
