module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Honest
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Bounce

/-!
# Span of coefficient readings for a Rally

Given compatible readings of the stages (`Rally.Span`), we upgrade a
Track deformation by pullbacks through iterated ultralimits (`Carries`)
to team data for the rally specialization theorem.

We keep categories for stage Tracks and categories for positive coefficients
separate; readings come with intertwining isomorphisms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees

open _root_.CategoryTheory Limits DG

open scoped Ac

variable {C : Ac.{0}} [Abel C] [Measured C] {P : Type}

/-- Diagonal into sequences. -/
def seqConst (V : UFrame P) (C : Ac.{0}) [Abel C] [Measured C] :
    AF C (stagePlan V C).Seq where
  obj X := (stagePlan V C).seqObj (fun _ => X)
    ⟨_, Filter.Eventually.of_forall fun _ => le_rfl⟩
  map f := (stagePlan V C).seqMor _ _ (fun _ => f)
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

def diagAF [Serre.Available.{0}] (V : UFrame P) (C : Ac.{0}) [Abel C] [Measured C] :
    AF C (stage V C) :=
  (seqConst V C).seq (stagePlan V C).q

namespace Rally

variable {src dst : Turf} {e : Rally src dst}

/-- Exactness needed on-part. -/
def ShowsCards {C : Ac.{0}} [Abel C] {D : DGCat.{0}} [Stable D] (F : C ⥤ D.Obj) :=
  ∀ {X Y L : C} {a : Mor Y X} {b : Mor Y L} {c : Mor X L} {d : Mor L L},
    ShortExactA (bip.lift a b) (bip.desc c d) →
      Card D.triCat (F.map a) (F.map b) (F.map c) (F.map d)


variable {T : Type} [Serre.Available.{0}]

/-- Readings at each stage. We make the outer frame index type independent
of the Rally type for convenience (normally the same). -/
structure Span (e : Rally src dst) (V : UFrame P) (U : UFrame T)
    (srcRead : C ⥤ src.D.Obj)
    (dstRead : stage U (stage V C) ⥤ dst.D.Obj) : Prop where
  src_ok (X) : src.ok (srcRead.obj X)
  add : srcRead.Additive
  readings :
    ∃ (part : stage V C ⥤ e.part.D.Obj)
      (pre : (stagePlan U (stage V C)).Seq ⥤ e.pre.D.Obj),
      part.Additive ∧ pre.Additive ∧
      (∀ X, e.part.ok (part.obj X)) ∧ (∀ X, e.pre.ok (pre.obj X)) ∧
      ShowsCards part ∧
      Nonempty (viewAF (diagAF V C) ⋙ part ≅ srcRead ⋙ e.stair.h) ∧
      Nonempty (pre ⋙ e.top.h ≅ viewAF (stagePlan U (stage V C)).q ⋙ dstRead) ∧
      ∀ i, ∃ t, Nonempty
        (viewAF ((stagePlan U (stage V C)).eval t) ⋙ part ≅ pre ⋙ (e.spot i).h)

section Path
omit [Serre.Available]
variable {S : Type} [SmallCategory S] [Preadditive S] {r : Rack S}

variable {J : Type} {f : J → r.trip ⥤ src.D.Obj}

namespace Path

private lemma iso {g g' : r.trip ⥤ e.part.D.Obj} (i : g ≅ g')
    (p : ∀ x, e.part.ok (g'.obj x)) (m : Trip.Multi g') : e.Path r f g g' :=
  Relation.ReflTransGen.single ⟨p,m,Or.inl ⟨i⟩⟩


private lemma of_pb {A : Ac.{0}} [Abel A] {R : A ⥤ e.part.D.Obj}
    [R.Additive] (p : ∀ X, e.part.ok (R.obj X)) (c : ShowsCards R)
    {δ : J → Track (arcs r.trip) A}
    (h : ∀ j, (δ j).Honest)
    (i : ∀ j, (h j).diagram ⋙ R ≅ f j ⋙ e.stair.h)
    {j g} (z : PBPath δ (δ j) g) :
    ∃ q : g.Honest, e.Path r f (f j ⋙ e.stair.h) (q.diagram ⋙ R) := by
  induction z with
  | refl =>
    exact ⟨h j,iso (i j).symm (fun _ => p _) ((h j).multi.post R)⟩
  | tail _ step ih =>
    obtain ⟨q,r⟩ := ih
    rcases step with ⟨⟨u⟩⟩ | ⟨k,b⟩
    · have q' := u.honest q
      exact ⟨q', Relation.ReflTransGen.tail r
        ⟨fun _ => p _, q'.multi.post R,
          Or.inl ⟨Functor.isoWhiskerRight (u.diagram _ _) R⟩⟩⟩
    · have q' := b.honest q (h k)
      refine ⟨q', Relation.ReflTransGen.tail r
        ⟨fun _ => p _, q'.multi.post R,
          Or.inr ⟨k, Bounce.of_iso ?_ (.refl _) (.refl _) (i k)⟩⟩⟩
      obtain ⟨a,b,d,v,t⟩ := b
      exact ⟨Functor.whiskerRight (a.diagram _ _) R, Functor.whiskerRight (b.diagram _ _) R,
        Functor.whiskerRight (d.diagram _ _) R, Functor.whiskerRight (v.diagram _ _) R,
        fun x => c (t x)⟩

end Path
end Path


omit [Serre.Available] in
private def rebracket {A B B' C D : Type} [SmallCategory A] [SmallCategory B]
    [SmallCategory B'] [SmallCategory C] [SmallCategory D]
    {F : A ⥤ B} {G : B ⥤ D} {H : A ⥤ B'} {K : B' ⥤ D} (P : C ⥤ A)
    (i : F ⋙ G ≅ H ⋙ K) :
    (P ⋙ F) ⋙ G ≅ (P ⋙ H) ⋙ K :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft P i ≪≫ (Functor.associator _ _ _).symm

variable {S : Type} [SmallCategory S] [Preadditive S] [Linear ℚ S]
  {r : Rack S} {V : UFrame P} {U : UFrame T}

lemma Span.team
    {A : C ⥤ src.D.Obj} {B : stage U (stage V C) ⥤ dst.D.Obj}
    (m : e.Span V U A B) (s : e.Sound)
    {J : Type} {δ : J → Track (arcs r.trip) C}
    {ω : J → Track (arcs r.trip) (stage U (stage V C))}
    (p : Carries V U δ ω) (h : ∀ j, (δ j).Honest) {G : J → r.Pack dst.D}
    (glance : ∀ j, Nonempty ((p.honest h j).diagram ⋙ B ≅ (r.glance _).obj (G j))) :
    e.Team r (fun j => (h j).diagram ⋙ A) G := by
  have := m.add
  refine ⟨fun _ _ => m.src_ok _, fun j => (h j).multi.post A, fun j => ?_⟩
  obtain ⟨R,Q,a,b,x,y,c,⟨diag⟩,⟨top⟩,spot⟩ := m.readings
  have d k := (h k).diag V
  obtain ⟨last,H,t,⟨i⟩⟩ := p j
  have q w := (t w).honest d (d j)
  have l := Track.seq_honest H q
  have mo := l.multi.post Q
  refine ⟨l.diagram ⋙ Q, fun _ => y _, mo, ?_, ?_⟩
  · have r := i.diagram ((l.post _).law) (p.honest h j).law
    exact ⟨rebracket _ top ≪≫ Functor.isoWhiskerRight r B ≪≫ (glance j).some⟩
  · intro u
    obtain ⟨w,⟨g⟩⟩ := spot u
    obtain ⟨_,path⟩ := Path.of_pb (f := fun j => (h j).diagram ⋙ A)
      x c d (fun k => rebracket (h k).diagram diag) (t w)
    refine Relation.ReflTransGen.tail path
      ⟨fun _ => s.spot u _ (y _), mo.post _, Or.inl ⟨?_⟩⟩
    exact rebracket l.diagram g

section
omit [Serre.Available] [Measured C]

variable {D : DGCat.{0}} [Stable D] (F : C ⥤ D.Obj) [F.Additive]

private def sumIso (X Y : C) : F.obj (bip X Y) ≅ F.obj X ⊞ F.obj Y where
  hom := biprod.lift (F.map bip.fst.cat) (F.map bip.snd.cat)
  inv := biprod.desc (F.map bip.inl.cat) (F.map bip.inr.cat)
  hom_inv_id := by
    rw [biprod.lift_desc, ← F.map_comp, ← F.map_comp, ← F.map_add, ← F.map_id]
    exact congrArg F.map (bip.total _ _)
  inv_hom_id := by
    apply biprod.hom_ext'
    all_goals
      ext
      all_goals
        simp only [Category.assoc, biprod.lift_fst, biprod.lift_snd,
          biprod.inl_desc_assoc, biprod.inr_desc_assoc, Category.id_comp,
          ← F.map_comp]
    · rw [biprod.inl_fst, ← F.map_id]
      exact congrArg F.map (bip.inl_fst _ _)
    · rw [biprod.inl_snd, ← F.map_zero]
      exact congrArg F.map (bip.inl_snd _ _)
    · rw [biprod.inr_fst, ← F.map_zero]
      exact congrArg F.map (bip.inr_fst _ _)
    · rw [biprod.inr_snd, ← F.map_id]
      exact congrArg F.map (bip.inr_snd _ _)


lemma showsCards (h : ∀ {X Y Z : C} {f : Mor X Y} {g : Mor Y Z},
    ShortExactA f g → D.triCat.tri (F.map f) (F.map g)) : ShowsCards F := by
  intro X Y L a b c d s
  refine (h s).of_iso (.refl _) (sumIso F X L) (.refl _) ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp]
    ext
    · simp only [Category.assoc, sumIso, biprod.lift_fst, ← F.map_comp]
      exact congrArg F.map (bip.lift_fst a b)
    · simp only [Category.assoc, sumIso, biprod.lift_snd, ← F.map_comp]
      exact congrArg F.map (bip.lift_snd a b)
  · rw [Iso.refl_hom, Category.comp_id, ← cancel_epi (sumIso F X L).inv,
      Iso.inv_hom_id_assoc]
    apply biprod.hom_ext'
    · simp only [sumIso, biprod.inl_desc_assoc, biprod.inl_desc, ← F.map_comp]
      exact congrArg F.map (bip.inl_desc c d)
    · simp only [sumIso, biprod.inr_desc_assoc, biprod.inr_desc, ← F.map_comp]
      exact congrArg F.map (bip.inr_desc c d)

end
end Rally
end OAI.NumberTheory.Langlands.LatticeModifications.Rees
