module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.SceneBorder
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Run
public import OAI.NumberTheory.Transcendence.Geo.Blowup.Projective
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-!
# Keeping track of the interior
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {B U : Scheme.{0}} {f : B ⟶ Sp k} {V : Set B} {g : U ⟶ B}
  {X Y : Scene k}

/-- A projective model in progress over a base `B`, with interior `U` via
the specified map `g`. The interior is the full preimage of `V`. -/
structure Journey (f : B ⟶ Sp k) (V : Set B) (g : U ⟶ B) (X : Scene k) where
  p : X.X ⟶ B
  [proj : IsProjective p]
  over : p ≫ f = X.π
  j : U ⟶ X.X
  [op : IsOpenImmersion j]
  comm : j ≫ p = g
  interior : Set.range j = p ⁻¹' V
  ample : AmpleUnit V → AmpleUnit (Set.range j)

attribute [instance] Journey.proj Journey.op

namespace Step

variable (s : Step X Y) {y : Y.X}

/-- The center avoids the image of `j`. -/
def Avoids (j : U ⟶ X.X) : Prop := ∀ u, s.C.stalk (j u) = ⊤

lemma lift {j : U ⟶ X.X} [IsOpenImmersion j] (h : s.Avoids j) :
    ∃ j' : U ⟶ Y.X, IsOpenImmersion j' ∧ j' ≫ s.f = j ∧
      Set.range j' = s.f ⁻¹' Set.range j := by
  have := s.blow.isIso_restrict j.opensRange (by
    rintro _ ⟨u,rfl⟩ hu
    exact (mem_support_iff_stalk_ne_top _).mp hu (h u))
  let i := j.isoOpensRange.hom ≫ inv (s.f ∣_ j.opensRange)
  let W := s.f ⁻¹ᵁ j.opensRange
  refine ⟨i ≫ W.ι, inferInstance, ?_, ?_⟩
  · unfold i W
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc,
      j.isoOpensRange_hom_ι]
  · change Set.range (W.ι ∘ i) = _
    rw [Set.range_comp, i.surjective.range_eq, Set.image_univ, W.range_ι]
    rfl

lemma wall_off (e : s.C.stalk (s.f y) = ⊤) (i : ℕ) :
    (Y.wall i).stalk y = ((X.wall i).comap s.f).stalk y := by
  rw [stalk_comap]
  exact (s.cross y).map_passive e i

lemma transform_off (e : s.C.stalk (s.f y) = ⊤) (I : X.X.IdealSheafData) :
    (s.transform I).stalk y = (I.comap s.f).stalk y := by
  rw [transform_stalk, stalk_comap]
  exact (s.move y).strict_passive e

end Step

/-- Off all the walls except possibly those in `H`. -/
def Scene.Free (X : Scene k) (H : Set ℕ) (x : X.X) : Prop :=
  ∀ i, i ∉ H → (X.wall i).stalk x = ⊤

lemma Scene.free_empty (X : Scene k) (x : X.X) :
    X.Free ∅ x ↔ (X.border x).Bare :=
  ⟨fun h i => h i (by simp), fun h i _ => h i⟩

lemma Step.free_iff (s : Step X Y) {H : Set ℕ} (h : X.n ∉ H) (y : Y.X) :
    Y.Free H y ↔ X.Free H (s.f y) ∧ s.C.stalk (s.f y) = ⊤ := by
  constructor
  · intro hy
    have e := hy _ h
    rw [s.exceptional_wall, Step.exceptional, stalk_comap, map_top_iff] at e
    refine ⟨fun i hi => ?_,e⟩
    have e' := hy _ hi
    rwa [s.wall_off e, stalk_comap, map_top_iff] at e'
  · rintro ⟨hx,e⟩ i hi
    rw [s.wall_off e, stalk_comap, map_top_iff]
    exact hx _ hi

namespace Journey

variable (T : Journey f V g X) {H : Set ℕ}

include T in
lemma qp [IsQuasiProjective f] : IsQuasiProjective X.π := by
  have := IsProjective.isQuasiProjective T.p
  rw [← T.over]
  infer_instance

lemma base : T.j ≫ X.π = g ≫ f := by rw [← T.over, ← Category.assoc, T.comm]

def Complete (H : Set ℕ) : Prop :=
  ∀ x, X.Free H x ↔ x ∈ Set.range T.j

lemma bare_iff (h : T.Complete ∅) (x : X.X) :
    (X.border x).Bare ↔ x ∈ Set.range T.j := (X.free_empty x).symm.trans (h x)

structure Follows (s : Step X Y) (T' : Journey f V g Y) : Prop where
  avoids : s.Avoids T.j
  comm : T'.j ≫ s.f = T.j
  p : T'.p = s.f ≫ T.p

lemma step [IsQuasiProjective f] (s : Step X Y) (h : s.Avoids T.j) :
    ∃ T', T.Follows s T' := by
  obtain ⟨j,_,e,range⟩ := s.lift h
  have := T.qp
  have := s.blow.isProjective s.C.fg X.π
  let T' : Journey f V g Y := {
    p := s.f ≫ T.p
    over := by rw [Category.assoc, T.over, s.over]
    j := j
    comm := by rw [← Category.assoc, e, T.comm]
    interior := by rw [range, T.interior]; rfl
    ample := fun ha => by
      rw [range]
      exact (T.ample ha).blowup s.blow s.C.fg (by rintro _ ⟨u,rfl⟩; exact h u) }
  exact ⟨T',h,e,rfl⟩

namespace Follows

variable {T} {s : Step X Y} {T' : Journey f V g Y} (q : T.Follows s T')

include q

lemma mem_iff (y : Y.X) :
    y ∈ Set.range T'.j ↔ s.f y ∈ Set.range T.j := by
  rw [T.interior, T'.interior, q.p]; rfl

lemma off {y : Y.X} (hy : y ∈ Set.range T'.j) :
    s.C.stalk (s.f y) = ⊤ := by
  obtain ⟨u,e⟩ := (q.mem_iff y).mp hy
  rw [← e]
  exact q.avoids u

lemma complete (h : T.Complete H) (hn : X.n ∉ H) : T'.Complete H := by
  intro y
  rw [s.free_iff hn, h, ← q.mem_iff]
  exact ⟨And.left,fun hy => ⟨hy,q.off hy⟩⟩

lemma transform (I : X.X.IdealSheafData) :
    (s.transform I).comap T'.j = I.comap T.j := by
  rw [← q.comm, comap_comp]
  refine ext_stalk fun u => ?_
  rw [stalk_comap, stalk_comap, s.transform_off (q.off (Set.mem_range_self u))]

lemma wall (i : ℕ) :
    (Y.wall i).comap T'.j = (X.wall i).comap T.j := by
  rw [← q.comm, comap_comp]
  refine ext_stalk fun u => ?_
  rw [stalk_comap, stalk_comap, s.wall_off (q.off (Set.mem_range_self u))]

end Follows

end Journey

/-- Goal before adding horizontal labels. -/
def Vertical (f : B ⟶ Sp k) (V : Set B) (g : U ⟶ B) : Prop :=
  ∃ (X : Scene k) (T : Journey f V g X), T.Complete ∅

namespace Journey

/-- For producing vertical resolutions when the initial immersion
is an open immersion into a smooth scheme. -/
private lemma from_open [IsQuasiProjective f] (T : Journey f V g X)
    {I : X.X.IdealSheafData} (r : Run False X I)
    (inv : ∀ x, X.Free ∅ x ∧ I.stalk x = ⊤ ↔ x ∈ Set.range T.j) :
    Vertical f V g := by
  induction r with
  | finish h =>
    exact ⟨_, T, fun x =>
      (and_iff_left ((Scene.good_normal x).mp (h x))).symm.trans (inv x)⟩
  | @step X Y I s suit _ ih =>
    obtain ⟨T',q⟩ := T.step s fun u => suit.avoids _ (.inl
      (((inv _).mpr (Set.mem_range_self u)).2))
    apply ih T'
    intro y
    rw [s.free_iff (by simp)]
    by_cases e : s.C.stalk (s.f y) = ⊤
    · rw [and_iff_left e, s.transform_off e, stalk_comap, map_top_iff, inv, q.mem_iff]
    · exact iff_of_false (fun h => e h.1.2) (fun h => e (q.off h))

end Journey

lemma vertical_open (f : B ⟶ Sp k) [IsQuasiProjective f] [Smooth f]
    (a : U ⟶ B) [IsOpenImmersion a] : Vertical f (Set.range a) a := by
  have : QuasiCompact f := IsQuasiProjective.quasiCompact
  have := QuasiCompact.compactSpace_of_compactSpace f
  let T : Journey f (Set.range a) a (Scene.trivialBorder f) := {
    p := 𝟙 B
    proj := inferInstanceAs (IsProjective (𝟙 B))
    op := inferInstanceAs (IsOpenImmersion a)
    over := Category.id_comp f
    j := a
    comm := Category.comp_id a
    interior := rfl
    ample := id }
  let I : B.IdealSheafData :=
    vanishingIdeal ⟨_, a.opensRange.isOpen.isClosed_compl⟩
  apply T.from_open ((Scene.trivialBorder f).run False I)
  intro x
  rw [Scene.free_empty, and_iff_right (Scene.bare_trivialBorder f x)]
  have h : x ∉ Set.range a ↔ I.stalk x ≠ ⊤ := mem_support_iff_stalk_ne_top I
  exact (not_iff_not.mp h).symm

end OAI.NumberTheory.Transcendence.Resolution
