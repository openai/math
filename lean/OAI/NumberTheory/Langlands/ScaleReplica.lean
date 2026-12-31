module

public import OAI.NumberTheory.Langlands.UltraBasic
public import OAI.NumberTheory.Langlands.ALab.Approx
public import OAI.NumberTheory.Langlands.ScaleBasic
import OAI.NumberTheory.Langlands.LabScale.Make

/-!
# Raw maps of replicas; smallness via tiny ranges
-/

@[expose] public section

noncomputable section

/-!
## Replica maps

A convenient spelling of the representative predicate for maps between replica
labels.
-/

namespace OAI.NumberTheory.Langlands.Replica

open Lab

variable {I : Type} {F : LabelFamily I} {A B C : Replica F}

/-- Representative predicate for functions between replicas. -/
abbrev Reps (A B : Replica F) (f : A.obj → B.obj) (g : (i : I) → A.seq i → B.seq i) : Prop :=
  A.obj.lab.Reps B.obj.lab f g

/-- Function induced by a raw family between replicas. -/
def raw (A B : Replica F) (g : (i : I) → A.seq i → B.seq i) : A.obj → B.obj :=
  A.obj.lab.rawUltra B.obj.lab g

lemma reps_raw (A B : Replica F) (g) : A.Reps B (A.raw B g) g :=
  A.obj.lab.reps_rawUltra B.obj.lab g

@[simp] lemma raw_cls (A B : Replica F) (g x) :
    A.raw B g (A.cls x) = B.cls (fun i => g i (x i)) :=
  A.reps_raw B g x

namespace Reps

variable {f f' : A.obj → B.obj} {g g' : (i : I) → A.seq i → B.seq i}

lemma apply_cls (h : A.Reps B f g) (x) :
    f (A.cls x) = B.cls (fun i => g i (x i)) :=
  h x

lemma comp {f' : B.obj → C.obj} {g'} (h' : B.Reps C f' g') (h : A.Reps B f g) :
    A.Reps C (fun x => f' (f x)) (fun i x => g' i (g i x)) :=
  Lab.Reps.comp h' h

lemma sub (h : A.Reps B f g) (h' : A.Reps B f' g') :
    A.Reps B (fun x => f x - f' x) (fun i x => g i x - g' i x) := by
  intro x
  dsimp only
  rw [h x, h' x]
  exact (B.cls_sub _ _).symm

lemma fst (A B : Replica F) : (A.prod B).Reps A Prod.fst (fun _ => Prod.fst) :=
  fun _ => rfl

lemma snd (A B : Replica F) : (A.prod B).Reps B Prod.snd (fun _ => Prod.snd) :=
  fun _ => rfl

lemma plus (A : Replica F) :
    (A.prod A).Reps A (fun x => x.1 + x.2) (fun _ x => x.1 + x.2) :=
  fun x => (A.cls_add (fun i => (x i).1) (fun i => (x i).2)).symm

lemma defect (h : A.Reps B f g) :
    (A.prod A).Reps B (fun x => f (x.1 + x.2) - f x.1 - f x.2)
      (fun i x => g i (x.1 + x.2) - g i x.1 - g i x.2) :=
  ((h.comp (plus A)).sub (h.comp (fst A A))).sub (h.comp (snd A A))

lemma map_add (h : A.Reps B f g)
    (hg : ∀ i x y, g i (x + y) = g i x + g i y) (x y : A.obj) :
    f (x + y) = f x + f y := by
  obtain ⟨xs, rfl⟩ := A.surjective_cls x
  obtain ⟨ys, rfl⟩ := A.surjective_cls y
  rw [← A.cls_add, h.apply_cls, h.apply_cls, h.apply_cls, ← B.cls_add]
  exact congrArg B.cls (funext fun i => hg i _ _)

end Reps
end OAI.NumberTheory.Langlands.Replica

/-!
## Small maps in a finite-label ultraproduct kit

For use with additive maps modulo small errors (P7 wave-entropy EN6).
We use rate-zero labels as "negligible" labels. Factoring through one is
equivalent to having a tiny range (normalized log cardinality tending to zero).
-/

namespace OAI.NumberTheory.Langlands

open Lab Filter

variable {I : Type}

namespace LabScale

variable (s : LabScale I)

/-- The rate-zero labels as negligible labels. -/
def nulls : ALab.Nulls s.kit where
  null A := s.rate A.lab = 0
  unit := (s.rate_eq_zero_iff _).mpr (s.tiny_subsingleton (fun _ => Unit))
  prod {A B} hA hB := (s.rate_prod A.lab B.lab).trans (by rw [hA, hB, add_zero])

lemma null_iff (A : ALab s.kit) :
    s.nulls.null A ↔ s.Tiny (fun i => A.lab.seq i) :=
  s.rate_eq_zero_iff _

end LabScale

namespace Lab.Reps

variable {s : LabScale I} {A B : Lab s.kit} {f : A → B} {fs : (i : I) → A.seq i → B.seq i}

/-- In a finite-label ultraproduct kit every internally represented function is allowed. -/
lemma isMap (hf : A.Reps B f fs) : A.IsMap B f :=
  ⟨fun i => ⟨fs i, True.intro⟩, hf⟩

lemma small_iff (hf : A.Reps B f fs) :
    ALab.Small s.nulls A B f ↔ s.Tiny (fun i => Set.range (fs i)) := by
  constructor
  · rintro ⟨C, hC, u, v, eq⟩
    refine ((s.null_iff C).mp hC).mono ?_
    filter_upwards [(hf.eq_iff (v.reps_seq.comp u.reps_seq)).mp (funext eq)] with i hi
    rw [hi]
    have hsub : Set.range (fun x => v.seq i (u.seq i x)) ⊆ Set.range (v.seq i) := by
      rintro _ ⟨x, rfl⟩
      exact ⟨_, rfl⟩
    exact (logCard_le_of_injective (Set.inclusion_injective hsub)).trans
      (logCard_le_of_surjective Set.rangeFactorization_surjective)
  · intro h
    let X (i : I) := Set.range (fs i)
    let a (i : I) := Lab.ofFinite (X i)
    let : ∀ i, AddCommGroup (X i) := fun i => Classical.choice (a i).nonempty_addCommGroup
    let C := (s.make (fun i => X i) h.regular).obj
    let u : Map A C.lab :=
      .ultra _ _ fun i => ⟨Set.rangeFactorization (fs i), True.intro⟩
    let v : Map C.lab B := .ultra _ _ fun _ => ⟨Subtype.val, True.intro⟩
    refine ⟨C, (s.null_iff C).mpr h, u, v, fun x => ?_⟩
    obtain ⟨xx, rfl⟩ := A.surjective_cls x
    simp only [hf.apply_cls, u, v, Map.ultra_cls]
    rfl

end Lab.Reps

end OAI.NumberTheory.Langlands

/-!
## Representatives of approximately additive maps
-/

namespace OAI.NumberTheory.Langlands

variable {I : Type}

/-- Range criterion for approximate additivity. -/
def LabScale.TinyDefect (s : LabScale I)
    {X Y : I → Type*} [∀ i, Add (X i)] [∀ i, Sub (Y i)] (f : (i : I) → X i → Y i) : Prop :=
  s.Tiny fun i => Set.range (fun p : X i × X i => f i (p.1 + p.2) - f i p.1 - f i p.2)

namespace Replica

variable {s : LabScale I} (A B : Replica s.family)

section
variable (g : (i : I) → A.seq i →+ B.seq i)

/-- Additive map induced by a family. -/
def hom : A.obj.Hom B.obj :=
  let h := A.reps_raw B (fun i => g i)
  ⟨AddMonoidHom.mk' _ (h.map_add fun i => map_add (g i)), h.isMap⟩

lemma reps_hom : A.Reps B (A.hom B g) (fun i => g i) := A.reps_raw B _

@[simp] lemma hom_cls (x) :
    A.hom B g (A.cls x) = B.cls (fun i => g i (x i)) :=
  A.reps_hom B g x
end

section
variable (g : (i : I) → A.seq i → B.seq i)

/-- Approximately additive map induced by a family with tiny defect. -/
def approx (hg : s.TinyDefect g) : ALab.Approx s.nulls A.obj B.obj :=
  let h := A.reps_raw B g
  ⟨A.raw B g, h.isMap, h.defect.small_iff.mpr hg⟩

lemma reps_approx (hg : s.TinyDefect g) : A.Reps B (A.approx B g hg) g := A.reps_raw B g

@[simp] lemma approx_cls (hg : s.TinyDefect g) (x) :
    A.approx B g hg (A.cls x) = B.cls (fun i => g i (x i)) :=
  A.reps_approx B g hg x

end

lemma Reps.tinyDefect {A B : Replica s.family}
    {f : ALab.Approx s.nulls A.obj B.obj} {g}
    (h : A.Reps B f g) : s.TinyDefect g :=
  h.defect.small_iff.mp f.err

end Replica
end OAI.NumberTheory.Langlands
