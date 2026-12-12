module

public import OAI.NumberTheory.Transcendence.Geo.SA.FrameCell

/-! # Cell modeling via restriction

We are interested in actual cochains, e.g. with values on all
continuous simplices, but with algorithmic description tested only on
a suitable family (semialgebraic simplices). Suppose the restriction
is as in `Restriction`: a quasi-isomorphism and preserving the actual
`getE` task on cochains. Suppose on the restricted complex we have
an effective frame with perfection. Then we say the whole frame has a
presentation (`present`). We can get the computation of cohomology
on the whole frame, and we will also be able to search for cycles
on the restricted frame and use them for duality.

For cells, it suffices to give a termwise such restriction; i.e. a
diagram of restricted simplicial sets. Then we can use the dévissage
result on the restricted frame.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.FramePerf
open CategoryTheory Betti Frame
open scoped BettiEff

def present (G : Frame) [CoReps G] : ETask :=
  SOME (F : Frame) [GenReps F] [CoReps F] (f : F ⟶ G),
    ensureE (Restriction f) (frData F ∧ₑ model F)

lemma present_compute :
    Can (ALL (G : Frame) [CoReps G], present G ⟶ₑ frHData G) := by
  eff_intro' G +h
  eff_obtain F _ _ f hf := h
  eff_apply transfer_restriction F G f hf
  eff_apply model_data <;> eff

lemma Restriction.comp {F G H : Frame} [CoReps F] [CoReps G] [CoReps H]
    {f : F ⟶ G} {g : G ⟶ H} (hf : Restriction f) (hg : Restriction g) :
    Restriction (f ≫ g) where
  weak := hf.weak.comp hg.weak
  surj A _ i := (hf.surj A i).comp (hg.surj A i)
  same A _ _ i x := (hf.same A i _).trans (hg.same A i x)

lemma Restriction.present_mono {F G : Frame} [CoReps F] [CoReps G]
    {f : F ⟶ G} (hf : Restriction f)
    (r) (hr : Solves (present F) r) : Solves (present G) r := by
  obtain ⟨H,_,_,g,hg,h⟩ := hr
  exact ⟨H,_,_,g ≫ f,hg.comp hf,h⟩

lemma presentation_eq {F G : Frame} [CoReps F] [CoReps G]
    {f : F ⟶ G} {g : G ⟶ F} (hf : Restriction f) (hg : Restriction g) :
    present F = present G :=
  task_ext fun _ => ⟨hf.present_mono _,hg.present_mono _⟩

section
variable {C : Type*} [Category* C] (X : Cell C) [ERep X.ι]
  {K L : C ⥤ SSet.{0}} [TermReps X K] [TermReps X L]
  (t : K ⟶ L)
  (h : ∀ i, Restriction (SS.frameMap (t.app (X.X i))))

include h

lemma restrict_cell : Restriction (SS.cellNat X t) where
  weak A _ := X.qiso_cohNat (f := SS.viaPull A t) fun i => (h i).weak A
  surj A _ _ := X.surj_cohNat (SS.viaPull A t) fun i => (h i).surj A _
  same A _ _ _ x := by
    change (INPUT i n, getE (((SS.frameMap (t.app (X.X i))).pull A).f n (x.val i n))) =
      (INPUT i n, getE (x.val i n))
    exact congrArg _ (funext fun i => congrArg _ (funext fun n => (h i).same A n _))

omit [ERep X.ι] in
lemma act_task (A : Type) [AddCommGroup A] [ERep A] (i j) :
    getE (ZArrow.act (SS.via K A) (X.d i j)) =
    getE (ZArrow.act (SS.via L A) (X.d i j)) := by
  change (INPUT n x, getE ((ZArrow.act (SS.via K A) (X.d i j)).f n x)) =
    (INPUT n x, getE ((ZArrow.act (SS.via L A) (X.d i j)).f n x))
  refine congrArg _ (funext fun n => ?_)
  have same (k : X.ι) y :
      getE (((SS.viaPull A t).app (Opposite.op (X.X k))).f n y) = getE y :=
    (h k).same A n y
  refine task_ext fun r => ⟨?_,?_⟩
  · intro hr x
    dsimp only
    rw [← same i, ← ZArrow.act_nat_apply, ← same j x]
    exact hr _
  · intro hr x
    dsimp only
    have hs : Function.Surjective (((SS.viaPull A t).app (Opposite.op (X.X j))).f n) :=
      (h j).surj A _
    obtain ⟨y,rfl⟩ := hs x
    rw [ZArrow.act_nat_apply, same i, same j]
    exact hr y

end

lemma present_cell :
    Can (ALL (C : Type*) [Category* C] (X : Cell C) [ERep X.ι]
      (K L : C ⥤ SSet.{0}) [TermReps X K] [TermReps X L]
      (t : K ⟶ L) (_ : ∀ i, Restriction (SS.frameMap (t.app (X.X i)))),
      finData X.ι ⟶ₑ getE X.deg ⟶ₑ
      (INPUT i, frData (SS.frame (K.obj (X.X i))) ∧ₑ model (SS.frame (K.obj (X.X i)))) ⟶ₑ
      (BCoef A, addGroupOps A ⟶ₑ
        INPUT i j, getE (ZArrow.act (SS.via L A) (X.d i j))) ⟶ₑ
      present (SS.cellFrame X L)) := by
  eff_intro' C X K L t h +_ +_ +_ +_
  eff_have : termData X K
  · eff_split
    · eff
    eff_split
    · eff
    eff_split
    · eff
    eff_intro' A i j
    rw [act_task X t h]
    eff
  eff_use SS.cellFrame X K
  eff_use inferInstance
  eff_use inferInstance
  eff_use SS.cellNat X t
  eff_split
  · eff [model_cell]
  · exact restrict_cell X t h

/-! ## Presentation of singular frame invariant under mapping -/

abbrev goal {C : Type*} [Category* C] (X : Cell C) (F : C ⥤ TopCat.{0})
    [ERep X.ι] [∀ i, SACode (F.obj (X.X i))] : ETask :=
  present (SS.cellFrame X (singDiagram F))

lemma goal_map {C : Type*} [Category* C] (X : Cell C) (F : C ⥤ TopCat.{0})
    [ERep X.ι] [r : ∀ i, SACode (F.obj (X.X i))] :
    goal X F = @goal _ _ (X.map F) (𝟭 _) _ r := by
  let : ∀ i, SACode ((𝟭 TopCat.{0}).obj ((X.map F).X i)) := r
  let K := singDiagram (𝟭 TopCat.{0})
  let e : SS.cellFrame X (singDiagram F) ≅ SS.cellFrame (X.map F) K :=
    SS.cellIso X F K
  refine presentation_eq (f := e.hom) (g := e.inv)
    ⟨?_,?_, fun _ _ _ _ _ => rfl⟩ ⟨?_,?_,fun _ _ _ _ _ => rfl⟩
  · exact fun A _ => Cx.iso_qiso (X.cohMapIso F (SS.via K A))
  · exact fun A _ i => (Cx.iso_bijective (X.cohMapIso F (SS.via K A)) i).2
  · exact fun A _ => Cx.iso_qiso (X.cohMapIso F (SS.via K A)).symm
  · exact fun A _ i => (Cx.iso_bijective (X.cohMapIso F (SS.via K A)).symm i).2

end OAI.NumberTheory.Transcendence.Effective.FramePerf
