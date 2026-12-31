module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Flute
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Line

/-!
# Static pairing bill

When the column pivot is set to the symbol in the coefficient of a
line, the platinum row marker (hot reading of that line) can in both
directions be predicted from an alternative reading living off the
column marker. Thus the row-column pair is nearly nonnegative.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch

variable {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]

namespace Bank

variable (b : Bank R ι) (j : ι)

private def tap := (b.g.coord j).trans (.right b.Y _)

variable (r : b.Y → b.g.S)

private def radio (v : ι → b.g.S) (h : v j = 1) :=
  ((b.tap j).trans (b.shift (fun y => Pi.single j (r y))).port).trans
    (b.substGate (slide j v h)).port

private lemma listen (v : ι → b.g.S) (h) (x) :
    (b.radio j r v h).get x = v ⬝ᵥ x.2 + r x.1 := by
  change (slide j v h x.2 + (Pi.single j (r x.1) : ι → b.g.S)) j = _
  rw [Pi.add_apply, slide_self, Pi.single_eq_same]



private lemma compare (k) (jk : j ≠ k) (q : b.g.S → Equiv.Perm b.Y)
    (v : ι → b.g.S) (h : v j = 1) (c : ℝ)
    (few : Few c fun x : b.Y × b.g.S => r (q x.2 x.1) - (r x.1 + v k * x.2))
    (bd : b.T.Bound) :
    ∃ D : b.S.Flag b.Label, dist D (b.T.tag (b.radio j r v h) 1)^2 ≤ 4*b.T.rate*c ∧
      D.pair (b.S.run (b.kick k q).port (b.T.tag (b.tap k) (-1))) = 0 := by
  let w := v - (Pi.single k (v k) : ι → b.g.S)
  have wj : w j = 1 := by simp [w,jk,h]
  have wk : w k = 0 := by simp [w]
  let p := b.radio j r w wj
  refine ⟨b.S.run (b.kick k q).port (b.T.tag p 1), ?_, ?_⟩
  · rw [Thermal.run_tag]
    apply bd.copies
    apply Few.copies
    convert few.comp (fun x : b.Label => (x.1, x.2 k)) using 1
    funext x
    dsimp [p]
    rw [listen, listen]
    change w ⬝ᵥ x.2 + r (q (x.2 k) x.1) - _ = _
    rw [sub_dotProduct, single_dotProduct]
    abel
  · rw [Rack.pair_run]
    refine b.T.pair_tag_off ?_ zero_le_one _
    intro x z
    unfold p
    rw [listen, listen, dot_replace w k (x:=x.2) (by
      intro l ne
      exact Function.update_of_ne ne _ _), wk, zero_mul, add_zero]
    rfl



lemma duet (k) (jk : j ≠ k) (u : b.Sensor) (q : b.Kick)
    (v : ι → b.g.S) (h : v j = 1) (c : ℝ) (a : b.Pane)
    (few : Few c fun x : b.Y × b.g.S => u a (q a x.2 x.1) - (u a x.1 + v k * x.2))
    (bd : b.T.Bound) (mass : b.T.mass b.g.Solo = 1) :
    -√(4*b.T.rate*c) ≤
      (b.move (slide j v h) (b.row j u) a).pair (b.col k q a) := by
  obtain ⟨D,d,e⟩ := b.compare j (u a) k jk (q a) v h c few bd
  let y := b.T.tag (b.radio j (u a) v h) 1
  let z := b.S.run (b.kick k (q a)).port (b.T.tag (b.tap k) (-1))
  have dz : dist z 0 = 1 := by
    apply dist_one
    unfold z
    rw [Rack.pair_run, (b.T.hum_tag ..).pair_self, mass]
    norm_num
  have w := (abs_le.mp (abs_pairing_sub_le D y z)).2
  rw [dz, mul_one, Score2.pairing_eq, Score2.pairing_eq, e] at w
  have ww : -√(4*b.T.rate*c) ≤ y.pair z := by
    linarith [Real.le_sqrt_of_sq_le d]
  simpa only [y,z,row,col,axis,marker,move, Thermal.run_tag, radio, tap] using ww

end Bank


namespace Rig

open _root_.Filter
open scoped Topology

variable {I : Type} {U : UFrame I}
variable (b : Rig U R ι)

lemma duet (j k : ι) (jk : j ≠ k) (u : b.Sensor) (q : b.Kick) (cost : I → ℝ)
    (small : Tendsto (fun i => 4*(b i).T.rate*cost i) U.f (𝓝 0))
    (w : ι → R) (wj : w j = 1)
    (good : ∀ᶠ i in U.f, (b i).T.Bound ∧ (b i).T.mass (b i).g.Solo = 1)
    (few : ∀ᶠ i in U.f, ∃ c, (b i).g.red c = w k ∧ ∀ a,
      Few (cost i) fun x : (b i).Y × (b i).g.S =>
        u i a (q i a x.2 x.1) - (u i a x.1 + c*x.2)) :
    ∃ v : b.Line j, v.Lifts w ∧ b.PairLower (v.endpoint u) (b.col k q) 0 := by
  let C (i) := { c // (b i).g.red c = w k }
  have : ∀ i, Nonempty (C i) := fun i => by
    obtain ⟨x,h⟩ := (b i).g.red_surj (w k)
    exact ⟨⟨x,h⟩⟩
  have : ∀ᶠ i in U.f, ∃ c : C i, ∀ a,
      Few (cost i) fun x : (b i).Y × (b i).g.S =>
        u i a (q i a x.2 x.1) - (u i a x.1 + c.val*x.2) :=
    few.mono fun _ ⟨x,h,g⟩ => ⟨⟨x,h⟩,g⟩
  obtain ⟨c,hc⟩ := U.eventually_exists.mp this
  let v : b.Line j :=
    { coef := fun i l => if l = j then 1 else
        if l = k then (c i).val else ((b i).g.red_surj (w l)).choose
      pivot := fun i => ite_eq_left rfl }
  refine ⟨v,?_,?_⟩
  · intro i l
    simp only [v]
    split
    · subst l; rw [map_one, wj]
    split
    · subst l; exact (c i).property
    · exact ((b i).g.red_surj (w l)).choose_spec
  · intro d hd
    filter_upwards [good, hc,
      small.sqrt.neg.eventually (lt_mem_nhds (a := d) (by simpa using hd))]
      with i ok h s a
    refine le_trans (le_of_lt s) ?_
    refine (b i).duet j k jk (u i) (q i) _ (v.pivot i) _ a ?_ ok.1 ok.2
    have vk : v.coef i k = (c i).val := by simp [v,jk.symm]
    rw [vk]
    exact h a

end Rig
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

