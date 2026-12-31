module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Square
import OAI.NumberTheory.Langlands.TriCat.CuffCut
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Pushing a turn through a pin
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Widening

open DG DG.Graph CategoryTheory TriCat Widen

variable {ι : Type} {L : Lab ι} {G : Graph} {S T : Bedplate L G}
    {r : ℝ} {θ : S.C ⟶ T.C}
    {q : T.gen ⟶ S.gen.post θ.h}
    {d : G.Map G} {f : Enh T.C T.C} {g : Enh S.C S.C}

variable (h : S.Widening T r θ) (k : Pinned q)

include h k

lemma turn
    (price : ∀ z, z ∈ L.tube → ∃ z' ∈ L.tube,
      (∀ x, (T.price z).Z (f.ob x) = (T.price z').Z x) ∧
      (∀ x, (S.price z).Z (g.ob x) = (S.price z').Z x))
    (e : T.gen.post f.h ≅ T.gen.pre d)
    (e' : S.gen.post g.h ≅ S.gen.pre d) :
    ∃ u : (S.gen.post θ.h).post f.h ≅ (S.gen.post θ.h).pre d, ∀ i,
      f.h.map (q.app i) ≫ u.hom.app i = e.hom.app i ≫ q.app (d.obj i) := by
  have v : Knob ((Rep.postF f.h).map q) ((S.gen.post θ.h).pre d) := by
    intro i
    obtain ⟨p,s⟩ := k i
    refine ⟨p, s.map f.exact, ?_⟩
    have m : (S.gen.pre d).map p = 0 := by
      apply (cancel_epi (e'.hom.app i)).mp
      rw [← e'.hom.naturality, Limits.comp_zero]
      change g.h.map (S.gen.map p) ≫ _ = 0
      rw [h.kill s, g.exact.map_zero, Limits.zero_comp]
    change θ.h.map ((S.gen.pre d).map p) = 0
    rw [m, θ.exact.map_zero]
  have m : Banding (e.hom ≫ (Rep.preF d).map q) :=
    fun i => (CuffChain.iso (Rep.isoAt e i)).comp (k.banding _)
  refine (v.iso m ?_).imp (fun u hu i => congrArg (fun a => a.app i) hu)
  intro i j
  obtain ⟨z,hz,a,hi,hj⟩ := h.narrow (d.obj i) (d.obj j)
  refine ⟨T.price z, a, (CuffChain.iso (Rep.isoAt e i).symm).ioc hi,
    (CuffChain.iso (Rep.isoAt e j).symm).ioc hj, fun n => ?_⟩
  obtain ⟨w,hw,hf,hg⟩ := price z hz
  change (T.price z).Z (f.ob (θ.obj (S.gen.obj n))) =
    (T.price z).Z (θ.obj (S.gen.obj (d.obj n)))
  have he : (S.price z).Z (g.ob (S.gen.obj n)) =
      (S.price z).Z (S.gen.obj (d.obj n)) :=
    (S.price z).Z_iso (Rep.isoAt e' n)
  rw [hf, (h.shows hw).charge, (h.shows hz).charge, ← he, hg]

lemma turn_cancel (e : T.gen.post f.h ≅ T.gen.pre d)
    {i j} {a b : f.ob (θ.obj (S.gen.obj i)) ⟶ θ.obj (S.gen.obj j)}
    (eq : f.h.map (q.app i) ≫ a = f.h.map (q.app i) ≫ b) : a = b := by
  obtain ⟨z,hz,p,hi,hj⟩ := h.narrow (d.obj i) j
  exact ((k.banding i).map f.exact).cancel
    ((CuffChain.iso (Rep.isoAt e i).symm).ioc hi).1 ((k.banding j).ioc hj).2 eq

end OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Widening
