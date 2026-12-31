module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow.TicketStub

/-!
# Banks as stamps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow

open Supply Filter


open PIT Quilt
open scoped Ac

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
variable {A : Face} {q : ℤ} {r : Run A q} {n : ℕ}

namespace Glacier
variable (g : Glacier H r)

variable (d : Gap r n) {k : ℕ} (j : Fin k)

def early (s : Station I) (i : I) : Tokens :=
  (s.K i).tokens.filter fun t => t.addr.batch < s.batch ∧ t.addr.batch ≤ t.addr.n

lemma early_valid (s : Station I) (i : I) : early s i ⊆ (s.K i).tokens :=
  Finset.filter_subset _ _

lemma early_spare (s : Station I) : BatchSpare s.U (early s) := by
  refine ⟨fun n => n - s.batch,tendsto_atTop.2 (fun k => ?_),?_⟩
  · filter_upwards [eventually_ge_atTop (k+s.batch)] with n h
    exact Nat.le_sub_of_add_le h
  · refine .of_forall fun i t x => ?_
    have := (Finset.mem_filter.mp x).2
    dsimp only
    omega

def Later := Inside H.st (early H.st) g.G

lemma late (h : g.Later) :
    ∀ᶠ i in H.st.U.f, ∀ t ∈ g.Z i, H.st.batch ≤ t.addr.batch := by
  obtain ⟨_,_,f⟩ := g.usage.spare.batchSpare
  filter_upwards [h,g.usage.valid,g.sched.before,f] with i h v b f t x
  exact le_of_not_gt fun k => Finset.disjoint_right.mp b.disjoint x (h
    (Finset.mem_filter.mpr ⟨v x,k,(Nat.le_add_right ..).trans (f t x)⟩))

lemma mZ : Inside H.st (fun i => (g.mark d j i).word) g.Z :=
  (g.slip_Z d j).mono fun _ e => Finset.subset_union_right.trans e


lemma slipNormal (h : g.Later) :
    (frank M H.st (g.mark d j)).Normal H.st := by
  have a := g.patch.mono (g.mZ d j)
  refine ⟨a.1,?_,a.2.roleSpare,(even _ _ _).factor⟩
  filter_upwards [(g.draw d k).ok,a.1.fits,g.late h,g.mZ d j] with i p f l x
  let m := g.mark d j i
  have e : m.slots = H.st.F.slots := p.stamp.1.trans g.slots
  obtain ⟨b,t⟩ : m.slots.Nonempty := e.symm ▸ g.face.image _
  exact ⟨⟨e,p.stamp.2.1,f⟩,fun _ =>
    l (m.token b) (x (Finset.mem_image_of_mem m.token t))⟩

def pass (h : g.Later) : (g.midport d k).Visit where
  stamp := frank M H.st (g.mark d j)
  normal := g.slipNormal d j h
  even := even _ _ _
  fits _ e := by
    filter_upwards [e,(g.draw d k).ok] with i e p
    exact p.before.mono e (g.mark_sub d j i)
  bill := -dues (g.chip d j).w
  total := by
    filter_upwards [(g.draw d k).ok,g.mZ d j] with i p u
    let X := (g.mark d j i).word
    let D := (g.midport d k).slack i
    have disj := (p.before.mono Finset.subset_union_right (g.mark_sub d j i)).disjoint
    have sub : X ⊆ D := fun _ t =>
      Finset.mem_sdiff.mpr ⟨u t,Finset.disjoint_right.mp disj t⟩
    change deg D + -deg (g.Z i \ ((g.draw d k).P i ∪ X)) = deg X
    have e (a b c : Tokens) : a \ (b ∪ c) = (a \ b) \ c := by
      ext t
      simp [and_assoc]
    rw [e]
    change deg D + -deg (D \ X) = deg X
    rw [← sub_eq_add_neg,sub_eq_iff_eq_add',strip sub]

end Glacier
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow
