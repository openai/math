module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics
public import OAI.NumberTheory.Langlands.LatticeModifications.Box
public import OAI.NumberTheory.Langlands.LatticeModifications.Chassis
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Site.PostBox
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic

/-!
# Reading just one summand through a string box

For 'seeing' on one summand, check price thresholds only on its panels.
Indeed, in the second site we can freely vary all unrelated factors,
so we can afford to impose arbitrarily high closeness on them before
applying the ordinary lemma.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Site

open MGL

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {s : Bool}
  {x y : q.Site s} {depth : (q.shape.profile s).BoxIdx → ℝ}

set_option backward.isDefEq.respectTransparency.types false in
private def select (x y : q.Site s) (b : Option S.clock.Aux) : q.Site s where
  string := { (if b = none then y.string else x.string) with
    aux := fun i => if b = some i then y.string.aux i else x.string.aux i
    auxMod := by intro i; split <;> exact Tags.String.auxMod .. }
  label := y.label

private lemma pick_v (x y : q.Site s) (b v) :
    (select x y b).plate.vertex v = (if b = none then y else x).plate.vertex v := by
  cases b <;> rfl

private lemma pick_a (x y : q.Site s) (b i) :
    (select x y b).plate.aux i = (if b = some i then y else x).plate.aux i := by
  have e : (select x y b).string.aux i = (if b = some i then y else x).string.aux i := by
    simp only [select]
    split <;> rename_i h
    · rw [ite_eq_left (by exact h)]
    · rw [ite_eq_right (by exact h)]
  exact congrArg (fun a => (Coset.mk_surjective a).choose ()) e

private lemma path_select (x y : q.Site s) (d : S.Dial) (b j) :
    (select x y b).path d b j = y.path d b j := by
  cases b with
  | none => rfl
  | some i =>
    change ((select x y (some i)).plate.traj d (some i)).shift j =
      (y.plate.traj d (some i)).shift j
    dsimp only [Plate.traj]
    unfold Plate.auxM Plate.auxAt
    rw [pick_a, ite_eq_left rfl]
    rfl

public lemma see_reading [HaveKinematics] (x y : q.Site s)
    {d : S.Dial} {t j : ℝ} {b : S.clock.Summand} {f : S.clock.Panel → ℝ}
    (hh : x.label = y.label)
    (hd : d.Sorted p q.shape s) (ht : 0 < t)
    (hc : x.plate.Near y.plate f)
    (hf : ∀ i, S.clock.reads i = b → t * Real.exp j * S.clock.speed d.color i ≤ f i) :
    (x.path d b j).See (y.path d b j) 1 t := by
  let g i := if b = S.clock.reads i then f i else t * Real.exp j * S.clock.speed d.color i
  have hg (i) : t * Real.exp j * S.clock.speed d.color i ≤ g i := by
    unfold g
    split
    · exact hf i (by symm; assumption)
    · exact le_rfl
  rw [← path_select x y d b j]
  refine l.kinematics.near x.realized (select x y b).realized ?_ hd ht
    ⟨fun i => ⟨1, ?_⟩, fun i => ?_, fun hempty => ?_⟩ hg b
  · exact (x.toAuto_base.trans hh).trans (select x y b).toAuto_base.symm
  · simp [plate, Quake.plate]
  · cases i with
    | inl j =>
      dsimp only [Plate.post, Plate.lat]
      rw [pick_v]
      split
      · rename_i h
        unfold g
        rw [ite_eq_left (by exact h)]
        exact hc.close (.inl j)
      · exact .refl ..
    | inr i =>
      dsimp only [Plate.post, Plate.ap]
      erw [pick_a]
      split
      · rename_i h
        unfold g
        rw [ite_eq_left (by exact h)]
        exact hc.close (.inr i)
      · exact .refl ..
  · unfold Plate.lat
    rw [pick_v]
    split
    · exact hc.empty hempty
    · exact ⟨1, one_pos, .refl ..⟩

public lemma see_box_at [HaveKinematics]
    (hb : Tags.String.Box (Fr.ideal p) depth x.string y.string)
    (h0 : 0 < depth (.inl 0))
    {g} (he : x.label = (y.offset g).label)
    {d : S.Dial} (hd : d.Sorted p q.shape s) {t j : ℝ} (ht : 0 < t)
    (b : Option S.clock.Aux)
    (hw : ∀ i : (q.shape.profile s).Panel, Sum.elim (fun _ => none) some i = b →
      t * Real.exp j * S.clock.speed d.color ((q.shape.arr s).panelEquiv i) ≤
        depth ((q.shape.profile s).outIdx i)) :
    (x.path d b j).See (y.path d b j) (S.move b g) t := by
  have h : (x.path d b j).See ((y.offset g).path d b j) 1 t := by
    refine see_reading _ _ he hd ht (plate_near_box hb h0) ?_
    rintro i hi
    obtain ⟨i,rfl⟩ := (q.shape.arr s).panelEquiv.surjective i
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact hw i (by cases i <;> exact hi)
  simpa using h.trans (l.kinematics.offset y g d b j t).symm

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Site
