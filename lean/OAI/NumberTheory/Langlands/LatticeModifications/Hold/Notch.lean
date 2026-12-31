module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.FairFundAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
Farm whole and slow words meet the station marks.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Flight PIT Supply

namespace Hold

variable {I D : Type} {M : Machine I} {b : Farm M} {x : ℝ} {g : Grain M.N} {m : I → Marker}

lemma used (g : Grain M.N) (d : D) : (g.sheet d).box.use = g.w :=
  Batch.use_word _ _

lemma clear (a : Allowed b.U b.st.K b.F g.w) (w : HasWidth b.U b.F g.w g.width) (d : D) :
    Clear b.st (g.sheet d) where
  approaches := w
  allowed := by rwa [used]
  term := by
    refine .of_forall fun i j => ?_
    change deg (undeg (deg (g.w i))) = deg (g.w i) ∧
      (undeg (deg (g.w i))).width = (g.w i).width
    simp [undeg_deg]

lemma mass (h : b.Normalized g m x) : HasMass b.st m g.box x := by
  apply h.congr'
  refine .of_forall fun i => ?_
  dsimp [Station.unit, Grain.box]
  rw [weight_word, mul_comm]

lemma marked (a : Allowed b.U b.st.K b.F g.w) (w : HasWidth b.U b.F g.w g.width)
    (o : b.st.Open g.w)
    (z : ∀ᶠ i in b.U.f, (m i).For b.F ∧ b.st.Gate (m i) ∧ (b.st.K i).Marked (g.w i) (m i))
    (n : b.Normalized g m x) (d : D) :
    Marked b.st m (g.sheet d) where
  toClear := clear a w d
  regular := by rwa [used]
  badge := by
    filter_upwards [z] with i h
    refine ⟨fun _ => ?_, h.1, h.2.1⟩
    change (b.st.K i).Marked (undeg (deg (g.w i))) _
    rw [undeg_deg]; exact h.2.2
  mass := bounded_above (mass n)

lemma wide {y} (p : b.FreshWord g y) (a : b.F.supports y) : HasWidth b.U b.F g.w g.width := by
  rw [p.width]
  exact (Approaches.const a).congr (p.year.mono fun _ e => e.symm)

lemma openWord {y} (p : b.FreshWord g y) : b.st.Open g.w :=
  ⟨p.usage.spare.roleSpare, p.usage.regular⟩

lemma slow (s : b.Fair) (p : b.Slow g x) (d : D) :
    ∃ m, Marked b.st m (g.sheet d) ∧ HasMass b.st m g.box x := by
  obtain ⟨m, n, z⟩ := p.stamped
  let f := p.toFreshWord
  exact ⟨m, marked p.usage.toAllowed (wide f s.delta.1) (openWord f) z n d, mass n⟩

structure Notch (b : Farm M) : Prop extends b.Fair where
  regular : b.st.Open b.frozen.w
  gate : ∀ᶠ i in b.U.f, b.st.Gate (b.mark i)

namespace Notch
variable (s : Notch b) {y : Qty}
include s

lemma frozen (d : D) : Marked b.st b.mark (b.frozen.sheet d) := by
  refine marked s.frozenAllowed s.frozenWidth s.regular ?_ s.frozenNorm d
  have h := s.finalMark.later _ s.frozenSpare
    (s.frozenAllowed.valid.mono fun _ h => Finset.Subset.trans Finset.sdiff_subset h)
  filter_upwards [s.finalMark.valid, s.gate, s.frozenMark, h] with i v a j t
  exact ⟨v.1, a, j, t⟩

lemma hasMass (p : b.Seed g y) :
    HasMass b.st b.mark (b.whole g) b.h := by
  have h := s.tends.mul (mass s.frozenNorm)
  rw [mul_one] at h
  apply h.congr'
  refine .of_forall fun i => ?_
  dsimp only [Farm.whole]
  rw [weight_mul, mul_assoc, ← p.aux]
  unfold Grain.box
  rw [weight_word M g.w]

theorem whole [AddCommGroup D] (p : b.Seed g y) (a : b.F.supports y) (d : D) :
    Marked b.st b.mark (g.sheet d * b.frozen.sheet d) := by
  have w := wide p.toFreshWord (a.sub s.frozenWidth.supports)
  have u := clear p.usage.toAllowed w d
  have v := s.frozen d
  have f : Fresh b.U (g.sheet d).box (b.frozen.sheet d).box := by
    unfold Fresh
    rw [used, used]
    exact p.fresh.mono fun _ h => h.mono_right Finset.subset_union_left
  refine ⟨u.mul v.toClear f, ?_, ?_, bounded_above (s.hasMass p)⟩
  · have r : b.st.Open (g.sheet d).box.use := by
      rw [used]; exact openWord p.toFreshWord
    exact (r.union v.regular).mono (u.clean.use_mul v.clean)
  · have t : b.st.Before (g.sheet d).box.use (fun i => (b.mark i).word) := by
      rw [used]
      exact s.finalMark.later _ p.usage.spare p.usage.valid
    rw [Sheet.mul_box]
    filter_upwards [v.badge, u.clean.cat v.clean f, t] with i h c e
    refine ⟨?_, h.2⟩
    rintro ⟨j, k⟩
    rw [(c j k).2.2, Finset.union_comm]
    exact (h.1 k).union (e.mono ((g.sheet d).box.subset_use i j) (Finset.Subset.refl _))

end Notch
end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
