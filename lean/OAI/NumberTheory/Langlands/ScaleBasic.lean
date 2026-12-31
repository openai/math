module

public import OAI.NumberTheory.Langlands.LabelScale
public import OAI.NumberTheory.Langlands.UltraBasic

/-!
# Full representation in scale kits

Every additive label in a `LabScale` ultraproduct kit comes from a family
of additive labels.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter Lab

lemma Lab.nonempty_addCommGroup (A : Lab finiteKit) : Nonempty (AddCommGroup A) := by
  let := Fintype.ofFinite A
  exact ⟨(Fintype.equivFin A).addCommGroup⟩

/-- Some additive structure on a finite label. -/
def Lab.anyGroup (A : Lab finiteKit) : ALab finiteKit where
  carrier := A
  str := A.str
  addCommGroup := Classical.choice A.nonempty_addCommGroup
  plus := True.intro
  minus := True.intro

namespace LabScale

variable {I : Type} (s : LabScale I)

lemma hasReps : s.kit.HasReps :=
  s.family.hasReps fun _ => finiteKit_hasReps

lemma lift_group (A : ALab s.kit) :
    ∃ g : ∀ i, AddCommGroup (A.lab.seq i),
      ∀ x y, A.lab.cls (fun i => (g i).add (x i) (y i)) = (A.lab.cls x : A) + A.lab.cls y := by
  obtain ⟨z, hz⟩ := A.lab.surjective_cls (0 : A)
  obtain ⟨n, hn⟩ := A.minus
  obtain ⟨m, hm⟩ := A.plus
  let a i x y := m i (x, y)
  have ha x y : A.lab.cls (fun i => a i (x i) (y i)) = (A.lab.cls x : A) + A.lab.cls y :=
    (hm (fun i => (x i, y i))).symm

  have hn' x : A.lab.cls (fun i => n i (x i)) = -(A.lab.cls x : A) := (hn x).symm
  have laws : ∀ᶠ i in s.U.f,
        (∀ x y w, a i (a i x y) w = a i x (a i y w)) ∧
        (∀ x y, a i x y = a i y x) ∧
        (∀ x, a i (z i) x = x) ∧
        (∀ x, a i x (z i) = x) ∧
        (∀ x, a i (n i x) x = z i) := by
    simp only [eventually_and, s.U.eventually_forall, ← A.lab.cls_eq_iff, ha, hn', hz]
    exact ⟨fun _ _ _ => add_assoc .., fun _ _ => add_comm ..,
      fun _ => zero_add _, fun _ => add_zero _, fun _ => neg_add_cancel _⟩
  have hex : ∀ᶠ i in s.U.f, ∃ g : AddCommGroup (A.lab.seq i), g.add = a i := by
    refine laws.mono ?_
    rintro i ⟨ha, hc, hl, hr, hi⟩
    let : Zero (A.lab.seq i) := ⟨z i⟩
    let : Add (A.lab.seq i) := ⟨a i⟩
    let : Neg (A.lab.seq i) := ⟨n i⟩
    exact ⟨{
      zero := z i
      add := a i
      neg := n i
      add_assoc := ha
      add_comm := hc
      zero_add := hl
      add_zero := hr
      neg_add_cancel := hi
      nsmul := nsmulRec
      zsmul := zsmulRec }, rfl⟩
  have : ∀ i, Nonempty (AddCommGroup (A.lab.seq i)) := fun _ => Lab.nonempty_addCommGroup _
  obtain ⟨g, hg⟩ := s.U.eventually_exists.mp hex
  refine ⟨g, fun x y => ?_⟩
  rw [← ha, A.lab.cls_eq_iff]
  filter_upwards [hg] with i hi
  rw [hi]


/-- Give every additive label its replica. Definitional quality:
`(s.rep A).obj = A`, `((s.rep A).seq i).lab = A.lab.seq i`. -/
def rep (A : ALab s.kit) : Replica s.family where
  seq i := {
    carrier := A.lab.seq i
    str := (A.lab.seq i).str
    addCommGroup := (lift_group s A).choose i
    plus := True.intro
    minus := True.intro }
  ok := A.lab.ok_seq
  carrier := A
  cls := A.lab.cls
  surjective_cls := A.lab.surjective_cls
  cls_eq_iff := A.lab.cls_eq_iff
  cls_add := (lift_group s A).choose_spec

@[simp] lemma rep_obj (A : ALab s.kit) : (s.rep A).obj = A := rfl

lemma exists_replica (A : ALab s.kit) : ∃ r : Replica s.family, r.obj = A :=
  ⟨s.rep A, rfl⟩

end LabScale

end OAI.NumberTheory.Langlands
