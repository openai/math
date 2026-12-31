module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Recoat
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Drawer

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I D : Type} {M : Machine I} {s : Station I} {l : I → Lane}


theorem wallet (h : Leading s.U s.K s.F l) {p : Sheet M.N D}
    (hp : Clear s p) (ha : ∀ᶠ i in s.U.f, Nonempty (p.box i).idx) :
    Wallet s.U s.F l p.tag.year := by
  refine .of_tendsto h.1 hp.approaches.current ?_ hp.approaches.tendsto
  filter_upwards [ha,hp.term,h.all_early hp.allowed.valid] with i a k e
  obtain ⟨j⟩ := a
  rw [← (k j).2]
  exact Aligned.width (fun t w => e t ((p.box.subset_use i j) w))

lemma charge (h : Leading s.U s.K s.F l) {y A} (w : Wallet s.U s.F l y) (a : Held s A) :
    ∃ X, Held s X ∧ Off s X A ∧ ∀ᶠ i in s.U.f, (X i).width = y i := by
  have m : ManyRoles s.U (openLane I) := .univ
  obtain ⟨j,d,e⟩ :=
    m.drawer h.1 (h.2.mono fun _ h => h.has) .zero a.spare.roleSpare
  obtain ⟨v,z⟩ := d.ammo w
  refine ⟨_, v, ?_, z.mono fun _ h => h.2.2⟩
  filter_upwards [e,z] with i e z using e.symm.mono_left z.1

lemma wneg {y} (w : Wallet s.U s.F l y) : Wallet s.U s.F l (fun i => -(y i)) where
  current := w.current.mono fun _ a => a.neg
  grid := w.grid.mono fun _ g c => (g c).neg
  bound := w.bound.mono fun _ b c => by simpa only [Pi.neg_apply, abs_neg] using b c

theorem fuel (k : WellStocked s.U s.K s.F) : Fuel M D s := by
  obtain ⟨l,r⟩ := k.has_heading
  have h := r.leading
  intro p hp A ha
  by_cases a : ∀ᶠ i in s.U.f, Nonempty (p.box i).idx
  · have w := wallet h hp.toClear a
    obtain ⟨E,e,z,g⟩ := charge h w ha
    obtain ⟨F,f,y,k⟩ := charge h (wneg w) (e.union ha)
    obtain ⟨x,b⟩ := off_right.mp y
    refine ⟨E,F,e,f,off_more.mpr ⟨z,b⟩,?_⟩
    filter_upwards [g,k,x] with i g k x j
    refine ⟨g,?_⟩
    rw [Tokens.width_union x.symm, g, k, add_neg_cancel]
  · have z : Off s (fun _ => ∅) A := .of_forall fun _ => Finset.disjoint_empty_left _
    exact ⟨_,_,.empty,.empty,off_more.mpr ⟨z,z⟩,
      (Ultrafilter.eventually_not.mpr a).mono fun _ n j => (n ⟨j⟩).elim⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
