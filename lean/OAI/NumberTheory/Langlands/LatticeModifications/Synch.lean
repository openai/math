module

public import OAI.NumberTheory.Langlands.LatticeModifications.TagsResidue

/-!
# Cross-tag agreement

Heterogeneous box comparison, one profile. Cf. Scene.CrossNear.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {n p : ℕ} {E : Type} {P : Profile n E} [Fact p.Prime]
  {K : Type} [NormedField K] [IsUltrametricDist K] [CharP K p] [PerfectRing K p]
  {D D' D'' : Tags P (WittVector p (unitBall K)) (Witt.Frame p K)}
  {t s : ℝ}

namespace Tags

lemma depth_antitone : Antitone (depth p K) :=
  fun _ _ h => Witt.Frame.ideal_anti (div_le_div_of_nonneg_right h
    (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.Prime.one_lt Fact.out).le)))

lemma integralDepth_antitone : Antitone (integralDepth p K) := by
  intro _ _ h
  rw [← comap_depth, ← comap_depth]
  exact Ideal.comap_mono (depth_antitone h)

end Tags

def TagSynch {ι : Type} (t : ℝ) (z w : ι → Tag p K) : Prop :=
  ∀ i, (z i).α - (w i).α ∈ Tags.integralDepth p K t

namespace TagSynch

variable {ι : Type} {u v w : ι → Tag p K}

@[refl, simp] lemma refl (u : ι → Tag p K) : TagSynch t u u :=
  fun _ => by rw [sub_self]; exact zero_mem _

@[symm] lemma symm (h : TagSynch t u v) : TagSynch t v u :=
  fun _ => by rw [← neg_sub]; exact neg_mem (h _)

@[trans] lemma trans (h : TagSynch t u v) (k : TagSynch t v w) : TagSynch t u w :=
  fun i => by simpa using add_mem (h i) (k i)

lemma mono (h : TagSynch t u v) (le : s ≤ t) : TagSynch s u v :=
  fun i => Tags.integralDepth_antitone le (h i)

lemma residual [Finite ι] (u : ι → Tag p K) :
    ∃ t > (0 : ℝ), TagSynch t u (fun _ => Tag.residual p K) := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1,one_pos,isEmptyElim⟩
  choose a ha h using fun i => (u i).deep
  obtain ⟨i,hi⟩ := Finite.exists_min a
  exact ⟨_,ha i,fun j => Tags.integralDepth_antitone (hi j) (h j)⟩

end TagSynch

namespace Tags.String

structure LinkBox (d : P.BoxIdx → ℝ) (x : D.String) (y : D'.String) : Prop where
  lat (j : P.Vertex) : Coset.Close (depth p K (d (.inl j))) (x.lat j) (y.lat j)
  aux (i : P.Aux) : Coset.Close (depth p K (d (.inr i))) (x.aux i) (y.aux i)

abbrev Synch (t : ℝ) (x : D.String) (y : D'.String) := LinkBox (fun _ => t) x y

variable {d d' : P.BoxIdx → ℝ} {x : D.String} {y : D'.String} {z : D''.String}

lemma link_iff {y : D.String} : LinkBox d x y ↔ Box (depth p K) d x y :=
  ⟨fun h => ⟨h.lat,h.aux⟩, fun h => ⟨h.lat,h.aux⟩⟩

alias ⟨LinkBox.box, Box.link⟩ := link_iff

namespace LinkBox

@[simp] lemma refl (x : D.String) : LinkBox d x x :=
  (Box.refl ..).link

lemma symm (h : LinkBox d x y) : LinkBox d y x :=
  ⟨fun i => (h.lat i).symm, fun i => (h.aux i).symm⟩

lemma trans (h : LinkBox d x y) (k : LinkBox d y z) : LinkBox d x z :=
  ⟨fun i => (h.lat i).trans (k.lat i), fun i => (h.aux i).trans (k.aux i)⟩

lemma mono (h : LinkBox d x y) (le : d' ≤ d) : LinkBox d' x y :=
  ⟨fun i => (h.lat i).mono (depth_antitone (le _)), fun i => (h.aux i).mono (depth_antitone (le _))⟩

end LinkBox

namespace Synch

@[simp] lemma refl (x : D.String) : Synch t x x := LinkBox.refl x

lemma symm (h : Synch t x y) : Synch t y x := LinkBox.symm h

lemma trans (h : Synch t x y) (k : Synch t y z) : Synch t x z := LinkBox.trans h k

lemma mono (h : Synch t x y) (le : s ≤ t) : Synch s x y := LinkBox.mono h fun _ => le

lemma bounded_iff {m : ℤ} (h : Synch t x y) (ht : 0 < t) : x.Bounded m ↔ y.Bounded m :=
  (h.lat _).bounded_iff ht
