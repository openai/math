module

public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainMail

/-!
# Scenes on disjoint slots

Two partial poses on disjoint slots may have contradictory offsets:
poses include offsets for **all** badges. They can be glued
up to agreement on slot offsets. This suffices for economic
statements at slot-local sites.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

lemma CatWords.slots_union {A B E : Badges} (w : CatWords A B E) :
    E.slots = A.slots ∪ B.slots :=
  w.eq ▸ Finset.image_union ..

lemma CatWords.slots_left {A B E : Badges} (w : CatWords A B E) :
    A.slots ⊆ E.slots :=
  w.slots_union ▸ Finset.subset_union_left

lemma CatWords.slots_right {A B E : Badges} (w : CatWords A B E) :
    B.slots ⊆ E.slots :=
  w.symm.slots_left

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {v : Venue l y}
  {X Y Z : Finset ℕ}

namespace Venue.Pose

structure Twin (x y : v.Pose X) : Prop where
  pair : x.pair = y.pair
  offset (b : Badge) : b.slot ∈ X → x.offset b = y.offset b

def LocalSite {M : Type*} (site : v.Pose X → M) : Prop :=
  ∀ ⦃x y⦄, x.Twin y → site x = site y

lemma glue (d : Disjoint X Y) (e : Z = X ∪ Y)
    (lx : X ⊆ Z) (ly : Y ⊆ Z) (x : v.Pose X) (y : v.Pose Y) :
    ∃ z : v.Pose Z, x.Twin (z.restrict lx) ∧ y.Twin (z.restrict ly) := by
  let z : v.Pose Z := {
    pair := fun j => if h : j.val ∈ X then x.pair ⟨_,h⟩ else
      y.pair ⟨_,(Finset.mem_union.mp (e ▸ j.2)).resolve_left h⟩
    offset := fun b => if b.slot ∈ X then x.offset b else y.offset b
  }
  refine ⟨z, ⟨?_,?_⟩, ⟨?_,?_⟩⟩
  · funext j
    simp [z,j.2]
  · intro b hb; simp [z,hb]
  · funext j
    simp [z,Finset.disjoint_right.mp d j.2]
  · intro b hb; simp [z,Finset.disjoint_right.mp d hb]

lemma twin_forall {R : ∀ j, (v.quake j).Pair → Prop} {x : v.Pose X} {y : v.Pose Y} {z : v.Pose Z}
    (e : Z = X ∪ Y) {lx : X ⊆ Z} {ly : Y ⊆ Z}
    (hx : x.Twin (z.restrict lx)) (hy : y.Twin (z.restrict ly))
    (a : ∀ j : X, R _ (x.pair j)) (b : ∀ j : Y, R _ (y.pair j)) :
    ∀ j : Z, R _ (z.pair j) := by
  rw [hx.pair] at a
  rw [hy.pair] at b
  rintro ⟨j,h⟩
  rcases Finset.mem_union.mp (e ▸ h) with h | h
  · exact a ⟨j,h⟩
  · exact b ⟨j,h⟩

section
variable {M : Type*} {N : Type*} {P : Type*}
  (a : v.Pose X → M) (b : v.Pose Y → N) (c : v.Pose Z → P)
  (i : P → M) (j : P → N)

def ProjectsSites : Prop :=
  ∀ (lx : X ⊆ Z) (ly : Y ⊆ Z) x y z,
    Twin x (restrict z lx) → Twin y (restrict z ly) →
    a x = i (c z) ∧ b y = j (c z)

variable {a b c i j}

lemma ProjectsSites.ofLocal (ha : LocalSite a) (hb : LocalSite b)
    (lx : X ⊆ Z) (ly : Y ⊆ Z)
    (h : ∀ z, a (restrict z lx) = i (c z) ∧ b (restrict z ly) = j (c z)) :
    ProjectsSites a b c i j := by
  intro _ _ x y z hx hy
  rw [ha hx, hb hy]
  exact h z

lemma ProjectsSites.alone (h : ProjectsSites a b c i j) (lx : X ⊆ Z) (ly : Y ⊆ Z) (z : v.Pose Z) :
    a (z.restrict lx) = i (c z) ∧ b (z.restrict ly) = j (c z) :=
  h lx ly _ _ _ ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ => rfl⟩

end
end Venue.Pose

variable {t : Terrain l y} {A B E : Badges}

namespace Terrain

lemma Allows.glue {n : ℕ} {z : Badge → ℕ}
    {a : t.poses A} {b : t.poses B} {c : t.poses E}
    (ha : t.Allows (A.withZoom z) n a) (hb : t.Allows (B.withZoom z) n b)
    (w : CatWords A B E)
    (ac : a.Twin (c.restrict w.slots_left)) (bc : b.Twin (c.restrict w.slots_right)) :
    t.Allows (E.withZoom z) n c := by
  rw [allows_withZoom] at ha hb ⊢
  refine ⟨Venue.Pose.twin_forall (R := fun _ P => P.Tier n) w.slots_union ac bc ha.1 hb.1,?_⟩
  intro i hi
  rcases Finset.mem_union.mp (w.eq.symm ▸ hi) with hi | hi
  · have ei : a.offset i = c.offset i := ac.offset _ (Finset.mem_image_of_mem _ hi)
    rw [← ei]
    exact ha.2 _ hi
  · have ei : b.offset i = c.offset i := bc.offset _ (Finset.mem_image_of_mem _ hi)
    rw [← ei]
    exact hb.2 _ hi

end Terrain

lemma Venue.Pose.Twin.rect [GenericKit.{0}]
    {K : LabelKit} {R : RateAtlas K} {C : Ac.{0}}
    [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {a : t.poses A} {c : t.venue.Pose Z} {h : A.slots ⊆ Z}
    (ac : a.Twin (c.restrict h)) (D : Vox R p C) (z : Badge → ℕ) :
    D.rect t (A.withZoom z) a = D.rect t (A.withZoom z) c := by
  unfold Vox.rect Vox.panelCut
  refine D.weave.tuck_congr _ _ _ fun i hi => ?_
  have j : i.1.slot ∈ A.slots := Finset.mem_image_of_mem _ (Badges.mem_withZoom.mp hi).1
  have e : a.songs t.sched i.1 j = c.songs t.sched i.1 (h j) := by
    funext m l
    unfold Venue.Pose.songs Venue.Pose.site
    rw [ac.offset i.1 j, ac.pair]
    rfl
  rw [D.signalCut_eq _ _ _ _ _ _ j, D.signalCut_eq _ _ _ _ _ _ (h j), e]

end OAI.NumberTheory.Langlands.LatticeModifications
