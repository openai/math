module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco

/-!
# Filter of movements

To turn countably many raw price estimates into actual bills on a test,
we pull along a movement. Its essential feature is to send countably many
prescribed elements into a single finite word. It also may be required
to fix any prescribed finite word.

We use a filter description for ease of combining requirements. When
applying descent, we also insist on a genuine movement over the stack and
other compatibilities. This will happen frequently in the filter defined
here. But some arguments need no such structure, e.g., nullity for a
meromorphic sequence on a single word.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Forms Filter

variable {k : Type} [Field k] {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
variable {B : CommAlgCat.{0} k}

namespace Kit

/-- Word index. -/
abbrev Rows (K : Kit k) := Finset K.g.pool.I

theorem word_mono : Monotone (K.word b) := (K.g.stage b.c).word_mono

theorem exists_word (x : K.A b) : ∃ I, x ∈ K.word b I :=
  (show K.g.Chart b.c from x).cover

end Kit

namespace Panel

/-- Minimal data of a movement. -/
structure Fold (F : Panel K b B) (d : Deco B) where
  f : K.A b ⟶ K.A b
  pull : B ⟶ B
  hom : d.Hom d pull
  map_cut (x) : pull (F.cut x) = F.cut (f x)
  uniform {x : ℕ → K.A b} {c : ℕ → ℝ} :
    K.g.Uniform K.s b.c x c → K.g.Uniform K.s b.c (fun j => f (x j)) c

variable {F : Panel K b B} {d : Deco B}

namespace Fold
variable (r : F.Fold d)

def Fixes (I : K.Rows) : Prop := ∀ x ∈ K.word b I, r.f x = x

def Stores (s : Set (K.A b)) : Prop := ∃ I, ∀ x ∈ s, r.f x ∈ K.word b I

variable {r}
theorem Fixes.mono {I J} (h : r.Fixes I) (hle : J ≤ I) : r.Fixes J :=
  fun x hx => h x (Kit.word_mono hle hx)

theorem Stores.mono {s t} (h : r.Stores s) (hle : t ⊆ s) : r.Stores t := by
  obtain ⟨I,h⟩ := h
  exact ⟨I, fun x hx => h x (hle hx)⟩

theorem stores_empty (r : F.Fold d) : r.Stores ∅ :=
  ⟨∅, fun _ h => h.elim⟩

end Fold

variable (F d)

/-- Filter of sufficiently deep folds. -/
def folds : Filter (F.Fold d) where
  sets := {u | ∃ I s, s.Countable ∧ ∀ r, r.Fixes I → r.Stores s → r ∈ u}
  univ_sets := ⟨∅,∅,Set.countable_empty, fun _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨I,s,hc,h⟩ h'
    exact ⟨I,s,hc,fun r hf hs => h' (h r hf hs)⟩
  inter_sets := by
    classical
    rintro _ _ ⟨I,s,hc,h⟩ ⟨J,t,hc',h'⟩
    refine ⟨I ∪ J,s ∪ t,hc.union hc', fun r hf hs => ?_⟩
    exact ⟨h r (hf.mono Finset.subset_union_left) (hs.mono Set.subset_union_left),
      h' r (hf.mono Finset.subset_union_right) (hs.mono Set.subset_union_right)⟩

theorem frequently_folds {P : F.Fold d → Prop}
    (h : ∀ (I : K.Rows) (s : Set (K.A b)), s.Countable →
      ∃ r : F.Fold d, r.Fixes I ∧ r.Stores s ∧ P r) : ∃ᶠ r in F.folds d, P r := by
  rintro ⟨I,s,hc,hnot⟩
  obtain ⟨r,hf,hs,hP⟩ := h I s hc
  exact hnot r hf hs hP

theorem fixes (I) : ∀ᶠ r in F.folds d, r.Fixes I :=
  ⟨I,_,Set.countable_empty,fun _ hf _ => hf⟩

theorem stores {s : Set (K.A b)} (hs : s.Countable) : ∀ᶠ r in F.folds d, r.Stores s :=
  ⟨∅,s,hs,fun _ _ h => h⟩

theorem eventually_f (x : K.A b) : ∀ᶠ r in F.folds d, r.f x = x := by
  obtain ⟨I,h⟩ := Kit.exists_word x
  exact (F.fixes d I).mono fun _ hf => hf x h

theorem eventually_pull (x : B) : ∀ᶠ r in F.folds d, r.pull x = x := by
  obtain ⟨x,rfl⟩ := F.surjective x
  filter_upwards [F.eventually_f d x] with r hr
  rw [r.map_cut, hr]

/-- Meromorphic tropical term on a support. We use a semantic notion of
support: postcomposition only sees restrictions to that set. -/
def Holds (s : Set (K.A b)) (D : Trop k d.Mer) : Prop :=
  ∀ ⦃T : CommAlgCat.{0} k⦄ (f g : d.Mer ⟶ T),
    (∀ x ∈ s, f (d.mer (F.cut x)) = g (d.mer (F.cut x))) →
    Trop.map f.hom D = Trop.map g.hom D

/-- Written simultaneously on one word. -/
def Written {ι : Type*} (D : ι → Trop k d.Mer) : Prop :=
  ∃ I, ∀ i, F.Holds d (K.word b I) (D i)

variable {F d} {s : Set (K.A b)} {D E : Trop k d.Mer}

theorem Holds.mono (h : F.Holds d s D) {t} (hle : s ⊆ t) : F.Holds d t D :=
  fun _ f g h' => h f g fun x hx => h' x (hle hx)

theorem Holds.zero : F.Holds d s 0 := fun _ _ _ _ => by rw [map_zero, map_zero]

theorem Holds.add (h : F.Holds d s D) (h' : F.Holds d s E) : F.Holds d s (D+E) :=
  fun _ f g hfg => by rw [map_add, map_add, h f g hfg, h' f g hfg]

theorem Holds.sub (h : F.Holds d s D) (h' : F.Holds d s E) : F.Holds d s (D-E) :=
  fun _ f g hfg => by rw [map_sub, map_sub, h f g hfg, h' f g hfg]

theorem Holds.sup (h : F.Holds d s D) (h' : F.Holds d s E) : F.Holds d s (D ⊔ E) :=
  fun _ f g hfg => by rw [Trop.map_sup, Trop.map_sup, h f g hfg, h' f g hfg]

theorem Holds.inf (h : F.Holds d s D) (h' : F.Holds d s E) : F.Holds d s (D ⊓ E) :=
  fun _ f g hfg => by rw [Trop.map_inf, Trop.map_inf, h f g hfg, h' f g hfg]

theorem Holds.smul (h : F.Holds d s D) (q : ℚ) : F.Holds d s (q • D) :=
  fun _ f g hfg => by rw [map_smul, map_smul, h f g hfg]

theorem fraction (d : Deco B) (x : d.Mer) :
    ∃ a b : B, b ∈ d.denom ∧ x * d.mer b = d.mer a := by
  obtain ⟨⟨a,b⟩,e⟩ :=
    IsLocalization.surj d.denom (S := Localization d.denom) x
  exact ⟨a,b,b.2,e⟩

variable (F d)

theorem finite_holds (D : Trop k d.Mer) : ∃ s, s.Finite ∧ F.Holds d s D := by
  classical
  induction D with
  | mx s hs =>
    choose a b hden heq using fun x => fraction d x
    choose X hX using F.surjective
    refine ⟨(X ∘ a) '' s ∪ (X ∘ b) '' s,
      (s.finite_toSet.image _).union (s.finite_toSet.image _), ?_⟩
    intro T f g hfg
    have h (x) (hx : x ∈ s) : f.hom x = g.hom x := by
      have ha : f.hom (d.mer (a x)) = g.hom (d.mer (a x)) := by
        rw [← hX (a x)]
        exact hfg _ (.inl ⟨x,hx,rfl⟩)
      have hb : f.hom (d.mer (b x)) = g.hom (d.mer (b x)) := by
        rw [← hX (b x)]
        exact hfg _ (.inr ⟨x,hx,rfl⟩)
      apply ((d.mer_unit (hden x)).map f.hom).mul_left_inj.mp
      rw [← map_mul, hb, ← map_mul, heq, ha]

    rw [Trop.map_mx, Trop.map_mx]
    congr 1
    exact Finset.image_congr h
  | zero => exact ⟨∅, Set.finite_empty, .zero⟩
  | smul q D h =>
    obtain ⟨s,hs,h⟩ := h
    exact ⟨s,hs,h.smul q⟩
  | add D E h h' =>
    obtain ⟨s,hs,h⟩ := h
    obtain ⟨t,ht,h'⟩ := h'
    exact ⟨_,hs.union ht,.add (h.mono Set.subset_union_left) (h'.mono Set.subset_union_right)⟩
  | sup D E h h' =>
    obtain ⟨s,hs,h⟩ := h
    obtain ⟨t,ht,h'⟩ := h'
    exact ⟨_,hs.union ht,.sup (h.mono Set.subset_union_left) (h'.mono Set.subset_union_right)⟩
  | inf D E h h' =>
    obtain ⟨s,hs,h⟩ := h
    obtain ⟨t,ht,h'⟩ := h'
    exact ⟨_,hs.union ht,.inf (h.mono Set.subset_union_left) (h'.mono Set.subset_union_right)⟩

variable {F d} {n' : ℕ} {L : Kit k} {c : Bunch L.G.Z n'}
variable {C : CommAlgCat.{0} k} {G : Panel L c C} {d' : Deco C}

theorem Holds.map (h : F.Holds d s D) {t : Set (L.A c)} {g : B ⟶ C}
    (hg : d.Hom d' g) (hst : ∀ x ∈ s, ∃ y ∈ t, g (F.cut x) = G.cut y) :
    G.Holds d' t (Trop.map hg.merMap.hom D) := by
  intro T f f' hff
  rw [← Trop.map_comp, ← Trop.map_comp]
  refine h (hg.merMap ≫ f) (hg.merMap ≫ f') fun x hx => ?_
  obtain ⟨y,hy,e⟩ := hst x hx
  have em : hg.merMap (d.mer (F.cut x)) = d'.mer (G.cut y) := by
    rw [← e]
    exact congrArg (fun f => f (F.cut x)) hg.mer_merMap
  change f (hg.merMap _) = f' (hg.merMap _)
  rw [em]
  exact hff y hy

theorem Holds.fix (h : F.Holds d s D) (r : F.Fold d) (hf : ∀ x ∈ s, r.f x = x) :
    Trop.map r.hom.merMap.hom D = D := by
  refine (h r.hom.merMap (𝟙 _) ?_).trans (Trop.map_id _)
  intro x hx
  change (d.mer ≫ r.hom.merMap) (F.cut x) = d.mer (F.cut x)
  rw [r.hom.mer_merMap]
  change d.mer (r.pull (F.cut x)) = _
  rw [r.map_cut, hf x hx]

theorem eventually_merMap (F : Panel K b B) (d : Deco B) (D : Trop k d.Mer) :
    ∀ᶠ r in F.folds d, Trop.map r.hom.merMap.hom D = D := by
  obtain ⟨s,hs,h⟩ := F.finite_holds d D
  filter_upwards [((eventually_all_finite hs).mpr fun x _ => F.eventually_f d x)] with r hr
  exact h.fix r hr

variable {ι : Type*} {x y : ι → Trop k d.Mer}

theorem Written.eventually_fix (h : F.Written d x) :
    ∀ᶠ r in F.folds d, ∀ i, Trop.map r.hom.merMap.hom (x i) = x i := by
  obtain ⟨I,h⟩ := h
  filter_upwards [F.fixes d I] with r hr i
  exact (h i).fix r hr

theorem Written.zero : F.Written d (fun _ : ι => 0) := ⟨∅,fun _ => .zero⟩

theorem Written.smul (h : F.Written d x) (q : ι → ℚ) :
    F.Written d (fun i => q i • x i) := by
  obtain ⟨I,h⟩ := h
  exact ⟨I,fun i => (h i).smul _⟩

theorem Written.add (h : F.Written d x) (h' : F.Written d y) :
    F.Written d (fun i => x i + y i) := by
  classical
  obtain ⟨I,h⟩ := h
  obtain ⟨J,h'⟩ := h'
  exact ⟨I ∪ J, fun i => .add ((h i).mono (Kit.word_mono Finset.subset_union_left))
    ((h' i).mono (Kit.word_mono Finset.subset_union_right))⟩

theorem Written.sub (h : F.Written d x) (h' : F.Written d y) :
    F.Written d (fun i => x i - y i) := by
  classical
  obtain ⟨I,h⟩ := h
  obtain ⟨J,h'⟩ := h'
  exact ⟨I ∪ J, fun i => .sub ((h i).mono (Kit.word_mono Finset.subset_union_left))
    ((h' i).mono (Kit.word_mono Finset.subset_union_right))⟩

theorem Written.map (h : F.Written d x) {g : B ⟶ C} (hg : d.Hom d' g)
    {r : Shift K L b c} (hr : F.Maps G r g) :
    G.Written d' (fun i => Trop.map hg.merMap.hom (x i)) := by
  obtain ⟨I,h⟩ := h
  obtain ⟨J,hJ⟩ := r.word I
  exact ⟨J, fun i => (h i).map hg fun y hy => ⟨_,hJ y hy,hr.map_cut y⟩⟩

variable (F d)

theorem eventually_written [Countable ι] (x : ι → Trop k d.Mer) :
    ∀ᶠ r in F.folds d, F.Written d (fun i => Trop.map r.hom.merMap.hom (x i)) := by
  choose s hs h using fun i => F.finite_holds d (x i)
  filter_upwards [F.stores d (Set.countable_iUnion fun i => (hs i).countable)] with r hr
  obtain ⟨I,hI⟩ := hr
  exact ⟨I, fun i => (h i).map _ fun y hy =>
    ⟨_,hI _ (Set.mem_iUnion.mpr ⟨i,hy⟩),r.map_cut y⟩⟩

end Panel
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
