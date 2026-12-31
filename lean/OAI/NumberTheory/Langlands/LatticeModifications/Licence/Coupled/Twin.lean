module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Coupled
public import OAI.NumberTheory.Langlands.LatticeModifications.Grant

/-! # Twin testers -/

@[expose] public section

noncomputable section


-- Control defeq costs on nested studios
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Licence

open _root_.CategoryTheory DG

variable {ι : Type} [Fintype ι] {d : ι → ℕ}

variable {S T : Test ι} {G : Graph} {H : Heart}
variable {R : Roll G S.Packet H.C} {P : Roll G T.Packet H.C}
variable {b b' : ℕ}


namespace Coupled

variable [CanvasLaw] (h : Coupled d S T R P)
    (v : (Studio.mk S H G R).Valid (Lab.orthant ι) b)
    (w : (Studio.mk T H G P).Valid (Lab.orthant ι) b')
  (m : Seal.Mode)

include h v w

private theorem twinAux :
    let α := (Studio.mk S H G R).stage (Lab.orthant ι)
    let β := (Studio.mk T H G P).stage (Lab.orthant ι)
    ∃ f, α.At m (β.sec m).P.price (β.gen m) 1 f := by
  intro α β
  obtain ⟨s,p,q,_,e,W,k,⟨a⟩,⟨b⟩⟩ := h
  refine ⟨_,v.ready.transfer (fun _ => w.ready.complete m)
    (v.works.matches m p ?_ a k (a := 1) (Y := H.mint) ?_ ?_)⟩
  · exact fun z hz => ⟨_,hz,e z⟩
  · rw [one_mul]
    exact H.master.toGood
  · exact (w.works.beam m q).restrict (b.post _)


theorem twin :
    let α := (Studio.mk S H G R).stage (Lab.orthant ι)
    let β := (Studio.mk T H G P).stage (Lab.orthant ι)
    ∃ e : (α.sec m).C ≅ (β.sec m).C, α.At m (β.sec m).P.price (β.gen m) 1 e.hom := by
  intro α β
  obtain ⟨f,p⟩ := h.twinAux v w m
  obtain ⟨g,q⟩ := h.symm.twinAux w v m
  refine ⟨⟨f,g,?_,?_⟩,p⟩
  · exact v.ready.unique (fun _ => v.ready.complete m)
      ((p.post q.shows).of_iso q.gen.some) (.refl α m)
  · exact w.ready.unique (fun _ => w.ready.complete m)
      ((q.post p.shows).of_iso p.gen.some) (.refl β m)

/-- The category built using tester `S` has the canonical licence over
the alternate tester `T`. -/
theorem canonical (cone : T.cone = Lab.orthant ι) {Y : Mint H} (y : Y.Good 1) :
    let α := (Studio.mk S H G R).stage (Lab.orthant ι)
    Canonical d T G Y.metal (P.post Y.up) m
      (α.sec m).C (α.sec m).P.price (α.gen m) := by
  intro α
  obtain ⟨e,u⟩ := h.twin v w m
  exact (w.canonical h.symm.axis cone y m).of_iso e
    (fun _ hz => DMap.shows_one.mp (u.shows hz)) u.gen

end Coupled
end OAI.NumberTheory.Langlands.LatticeModifications.Licence
