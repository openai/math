module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Depths

/-!
# Nearness across scenes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C C' C'' : Scene S F}

variable (C C') in
/-- Nearness of tags through a given depth. -/
def TagsNear (s : ℝ) : Prop :=
  ∀ i, (C.tag i).α - (C'.tag i).α ∈ Tags.integralDepth R.p F.K s

namespace TagsNear

variable {s t : ℝ}

lemma refl (C : Scene S F) (s : ℝ) : TagsNear C C s := by intro; simp

lemma symm (h : TagsNear C C' s) : TagsNear C' C s := fun i => by simpa using neg_mem (h i)

lemma trans (h : TagsNear C C' s) (k : TagsNear C' C'' s) : TagsNear C C'' s :=
  fun i => by simpa using add_mem (h i) (k i)

lemma mono (h : TagsNear C C' t) (le : s ≤ t) : TagsNear C C' s :=
  fun i => Witt.bracket_anti (div_le_div_of_nonneg_right le
    (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.Prime.one_lt Fact.out).le))) (h i)

end TagsNear

/-- Nearness of lattices (tags not compared). -/
structure CrossNear (d : S.Depths) (x : C.Strings) (y : C'.Strings) : Prop where
  lat (i j) : Coset.Close (F.depth (d i (.inl j))) ((x i).lat j) ((y i).lat j)
  aux (i j) : Coset.Close (F.depth (d i (.inr j))) ((x i).aux j) ((y i).aux j)

variable {d e : S.Depths} {x : C.Strings}

lemma Near.crossNear {y : C.Strings} (h : C.Near d x y) : CrossNear d x y :=
  ⟨fun i => (h i).lat, fun i => (h i).aux⟩

lemma CrossNear.near {y : C.Strings} (h : CrossNear d x y) : C.Near d x y :=
  fun i => ⟨h.lat i, h.aux i⟩

lemma crossNear_iff {y : C.Strings} : CrossNear d x y ↔ C.Near d x y :=
  ⟨CrossNear.near, Near.crossNear⟩

namespace CrossNear

variable {y : C'.Strings} {z : C''.Strings}

lemma refl (x : C.Strings) (d) : CrossNear d x x := (Near.refl x d).crossNear

lemma symm (h : CrossNear d x y) : CrossNear d y x :=
  ⟨fun i j => (h.lat i j).symm, fun i j => (h.aux i j).symm⟩

lemma trans (h : CrossNear d x y) (k : CrossNear d y z) : CrossNear d x z :=
  ⟨fun i j => (h.lat i j).trans (k.lat i j), fun i j => (h.aux i j).trans (k.aux i j)⟩

lemma mono (h : CrossNear d x y) (le : e ≤ d) : CrossNear e x y :=
  ⟨fun i j => (h.lat i j).mono (F.depth_anti (le i _)),
    fun i j => (h.aux i j).mono (F.depth_anti (le i _))⟩

end CrossNear
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
