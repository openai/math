module

public import OAI.NumberTheory.ShaFiniteness.Tape.ReadLimit
public import OAI.NumberTheory.ShaFiniteness.Tape.Observe
public import OAI.NumberTheory.ShaFiniteness.Tape.Bezout

/-!
# Vertical rebate

Bound on the total defect of image formation on low digits, summed over primes. Applying
the joint-observation limit formula to the target cut `I` with conditions of lying in
the formed digit image, the result follows from the finite-width bound on the missing
part of its saturated sections.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness
open Stage.Obj OAI.NumberTheory.HeckeWeil.AR Filter
variable {D : Script} {S : Square D}

namespace Square
variable (S)

def lowObs (q : Nat.Primes) (d : ℝ) : S.Observe where
  obj := (S.V d).obj
  e := S.low q d
  pre := S.low_prefix q d
  mod := by
    intro f hf _ v w hw
    rw [Hom.gc]
    change _ ≤ ((S.low q d w).comp (S.send f v w)).ker
    rw [S.low_send q d hf hw]
    intro x hx
    rw [Hom.mem_ker,Hom.comp_apply,Hom.mem_ker.mp hx,map_zero]

theorem lowObs_separates {p q} (hp : p ≠ q) (d e) :
    (S.lowObs p d).Separates (S.lowObs q e) := by
  obtain ⟨g,hg,hs,l,r⟩ := S.low_separate hp d e
  refine Observe.separates_scalar _ _ hg hs (fun _ _ hw => ?_) (fun _ _ hw => ?_)
  · change (S.low ..).comp _ = _
    rw [S.low_send p d hg hw,l]
    rfl
  · change (S.low ..).comp _ = _
    rw [S.low_send q e hg hw,r,Hom.zero_comp]
    rfl

end Square

namespace Tape

variable (t : Tape S) [t.Register] [t.Low]
open Square.Observe

theorem rebate (s : Finset Nat.Primes) {f : D.R} (hf : f.Good D.n) {X Y}
    (hX : t.Small X) (hY : t.Small Y) (d : Nat.Primes → ℝ) :
    let I := (t.act f).map X ⊔ Y
    (∑ q ∈ s, gap (t.read q (d q) I)
        ((S.lowAct q (d q) f).map (t.read q (d q) X) ⊔ t.read q (d q) Y))
      ≤ t.ht X + t.ht Y + f.cost D.n := by
  intro I
  let P q := S.lowObs q (d q)
  let U q := (S.lowAct q (d q) f).map (t.read q (d q) X) ⊔ t.read q (d q) Y
  have eqI q : t.read q (d q) I = (P q).image (t.sat I) :=
    t.read_eq_sample q (d q) (t.small_grade hf hX hY).2
  simp only [eqI]
  refine le_of_tendsto ((tendsto_tests P (t.sat_module I) s (fun _ _ _ _ h =>
    S.lowObs_separates h _ _) U).comp
    (tendsto_atTop_add_const_right (f := fun x => x) _ (f.cost D.n) tendsto_id)) ?_
  filter_upwards [eventually_ge_atTop 0] with w hw
  refine le_trans ?_ (t.grade_parts hf hX hY hw).2.2
  dsimp only [Function.comp_apply]
  refine gap_anti_right _ ?_
  erw [le_tests]
  intro q _
  change (S.low q (d q) _).map _ ≤ U q
  rw [Hom.map_sup, ← Hom.comp_map, S.low_send q (d q) hf le_rfl, Hom.comp_map]
  exact sup_le_sup (Hom.map_mono _ (t.low_sat_le_read q (d q) hX _))
    (t.low_sat_le_read q (d q) hY _)

end Tape
end OAI.NumberTheory.ShaFiniteness
