import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import OAI.Analysis.FunctionSimplex

/-!
Piecewise plots on convex cells are stable under affine restriction. A simplex retraction extends
compatible plots across a horn.
-/

namespace OAI.Topology

noncomputable section

section
open Set Function

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

namespace AffinePlot

structure Cell (s : Set E) : Prop where
  nonempty : s.Nonempty
  compact : IsCompact s
  convex : Convex ℝ s

end AffinePlot

open AffinePlot

structure AffinePlot (X : Type) where
  Admissible : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {s : Set E},
    Cell s → (E → X) → Prop
  const : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} (hs : Cell s) (x : X), Admissible hs (fun _ => x)
  pull : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {s : Set E} {t : Set F} {hs : Cell s} {ht : Cell t} {f : E → X} {g : F → X},
    Admissible ht g → ∀ (a : E →ᵃ[ℝ] F), MapsTo a s t → EqOn f (g ∘ a) s → Admissible hs f

namespace AffinePlot
variable {X Y : Type}
variable (P : AffinePlot X) (Q : AffinePlot Y)

inductive Piecewise (f : E → X) : Set E → Prop where
 | one {s : Set E} (hs : Cell s) : P.Admissible hs f → Piecewise f s
 | empty : Piecewise f ∅
 | union {s t} : Piecewise f s → Piecewise f t → Piecewise f (s ∪ t)

variable {P Q}
variable {f f' : E → X} {s u : Set E}

lemma Admissible.restrict {hs : Cell s} {hu : Cell u} (h : P.Admissible hs f) (i : u ⊆ s)
    (e : EqOn f' f u := by intro; intros; rfl) : P.Admissible hu f' :=
  P.pull h (AffineMap.id ℝ E) i e

lemma Admissible.mono {hs : Cell s} {hu : Cell u} (h : P.Admissible hs f) (i : u ⊆ s) :
    P.Admissible hu f :=
  h.restrict i

lemma Admissible.congr {hs : Cell s} (h : P.Admissible hs f) (e : EqOn f' f s) :
    P.Admissible hs f' :=
  h.restrict Subset.rfl e

lemma Piecewise.compact (h : P.Piecewise f s) : IsCompact s := by
  induction h with
  | empty => exact isCompact_empty
  | union _ _ i j => exact i.union j
  | one hs _ => exact hs.compact

lemma Piecewise.congr (h : P.Piecewise f s) (e : EqOn f' f s) : P.Piecewise f' s := by
  induction h with
  | empty => exact .empty
  | union _ _ i j => exact .union (i (e.mono subset_union_left)) (j (e.mono subset_union_right))
  | one hs h => exact .one hs (h.congr e)

lemma Piecewise.pull {t : Set F} {g : F → X} (h : P.Piecewise g t) (hs : Cell s)
    (a : E →ᵃ[ℝ] F) (i : MapsTo a s t) (e : EqOn f (g ∘ a) s) : P.Piecewise f s := by
  rw [← inter_eq_self_of_subset_left (show s ⊆ a ⁻¹' t from i)]
  clear i
  induction h with
  | empty => simp only [preimage_empty, inter_empty]; exact .empty
  | union _ _ r p => rw [preimage_union, inter_union_distrib_left]; exact .union r p
  | @one b hb h =>
    rcases (s ∩ a ⁻¹' b).eq_empty_or_nonempty with k|k
    · rw [k]; exact .empty
    refine .one
      ⟨k, hs.compact.inter_right (hb.compact.isClosed.preimage a.continuous_of_finiteDimensional),
       hs.convex.inter (hb.convex.affine_preimage a)⟩
      (P.pull h a (fun _ hx => hx.2) (e.mono inter_subset_left))

lemma Piecewise.restrict (h : P.Piecewise f s) (hu : Cell u) (i : u ⊆ s) : P.Piecewise f u :=
  h.pull hu (.id ℝ E) i (fun _ _ => rfl)

lemma Piecewise.by_piece {g : E → Y} (h : P.Piecewise f s)
    (k : ∀ t, ∀ ht : Cell t, t ⊆ s → P.Admissible ht f → Q.Piecewise g t) : Q.Piecewise g s := by
  induction h with
  | empty => exact .empty
  | one ht o => exact k _ ht Subset.rfl o
  | union _ _ r p =>
    exact .union (r (fun b hb i => k b hb (i.trans subset_union_left)))
      (p (fun b hb i => k b hb (i.trans subset_union_right)))

lemma Piecewise.iUnion {ι : Type*} [Finite ι] {s : ι → Set E}
    (h : ∀ i, P.Piecewise f (s i)) : P.Piecewise f (⋃ i, s i) := by
  suffices ∀ v : Set ι, v.Finite → P.Piecewise f (⋃ i ∈ v, s i) by
    simpa using this univ (finite_univ)
  intro v hv; induction v, hv using Set.Finite.induction_on with
  | empty => simp only [biUnion_empty]; exact Piecewise.empty
  | @insert i _ _ _ k => rw [biUnion_insert]; exact (h i).union k

variable (P Q)

def Map (h : X → Y) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} {hs : Cell s} {f : E → X}, P.Admissible hs f → Q.Admissible hs (h ∘ f)

def PieceMap (h : X → Y) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} {f : E → X}, P.Piecewise f s → Q.Piecewise (h ∘ f) s

variable {P Q}

lemma Map.piece {h : X → Y} (m : Map P Q h) : PieceMap P Q h := by
  intro _ _ _ _ _ _ o
  exact o.by_piece (fun _ ht _ a => .one ht (m a))

variable {Z : Type} (P Q)

def induced (q : Z → X) : AffinePlot Z where
 Admissible hs g := P.Admissible hs (q ∘ g)
 const hs x := P.const hs (q x)
 pull h a i e := P.pull h a i (fun _ hx => congrArg q (e hx))

lemma piecewise_induced {q : Z → X} {f : E → Z} :
    (P.induced q).Piecewise f s ↔ P.Piecewise (q ∘ f) s :=
  ⟨fun h => h.by_piece (fun _ ht _ a => .one ht a),
   fun h => h.by_piece (fun _ ht _ a => .one ht a)⟩

def and (Q : AffinePlot X) : AffinePlot X where
 Admissible hs g := P.Admissible hs g ∧ Q.Admissible hs g
 const hs x := ⟨P.const hs x, Q.const hs x⟩
 pull h a i e := ⟨P.pull h.1 a i e, Q.pull h.2 a i e⟩

lemma piecewise_and (Q : AffinePlot X) :
    (P.and Q).Piecewise f s ↔ P.Piecewise f s ∧ Q.Piecewise f s := by
  refine ⟨fun h => ⟨h.by_piece (fun _ ht _ a => .one ht a.1),
        h.by_piece (fun _ ht _ a => .one ht a.2)⟩, ?_⟩
  rintro ⟨h, k⟩
  exact h.by_piece fun _ ht i a => (k.restrict ht i).by_piece fun _ hu j b =>
    Piecewise.one hu ⟨a.mono j, b⟩

def prod : AffinePlot (X × Y) :=
  (P.induced Prod.fst).and (Q.induced Prod.snd)

lemma piecewise_prod {f : E → X × Y} :
    (P.prod Q).Piecewise f s ↔ P.Piecewise (Prod.fst ∘ f) s ∧ Q.Piecewise (Prod.snd ∘ f) s := by
  rw [prod, piecewise_and, piecewise_induced, piecewise_induced]

def iInf {ι : Type*} (Q : ι → AffinePlot X) : AffinePlot X where
 Admissible hs g := ∀ i, (Q i).Admissible hs g
 const hs x i := (Q i).const hs x
 pull h a i e j := (Q j).pull (h j) a i e

lemma piecewise_iInf {ι : Type*} [Finite ι] (Q : ι → AffinePlot X) (hs : Cell s) :
    (iInf Q).Piecewise f s ↔ ∀ i, (Q i).Piecewise f s := by
  refine ⟨fun h i => h.by_piece (fun _ ht _ a => .one ht (a i)), ?_⟩
  intro h
  suffices H : ∀ v : Set ι, v.Finite → (iInf fun i : v => Q i.val).Piecewise f s by
    exact (H univ finite_univ).by_piece fun _ ht _ o => .one ht (fun i => o ⟨i, trivial⟩)
  intro v hv; induction v, hv using Set.Finite.induction_on with
  | empty => exact Piecewise.one hs (fun i => False.elim i.prop)
  | @insert i v _ _ k =>
    refine ((piecewise_and _ _).mpr ⟨h i, k⟩).by_piece fun _ ht _ o => .one ht ?_
    rintro ⟨j,(rfl|hj)⟩
    · exact o.1
    · exact o.2 ⟨_, hj⟩

def top (X : Type) [TopologicalSpace X] : AffinePlot X where
 Admissible {_} _ _ _ {s} _ f := ContinuousOn f s
 const _ _ := continuousOn_const
 pull h a i e := (h.comp (a.continuous_of_finiteDimensional.continuousOn) i).congr e

lemma Piecewise.continuousOn [TopologicalSpace X] (h : (top X).Piecewise f s) :
    ContinuousOn f s := by
  induction h with
  | empty => exact continuousOn_empty _
  | one _ h => exact h
  | union a b i j => exact i.union_of_isClosed j a.compact.isClosed b.compact.isClosed

def discrete (X : Type) : AffinePlot X where
 Admissible {_} _ _ _ {s} _ f := ∃ x, EqOn f (fun _ => x) s
 const _ x := ⟨x, fun _ _ => rfl⟩
 pull h a i e := by
   obtain ⟨x, hx⟩ := h
   exact ⟨x, fun _ hy => (e hy).trans (hx (i hy))⟩

lemma Piecewise.eq_of_discrete (h : (discrete X).Piecewise f s) (hc : IsPreconnected s) {x y : E}
    (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  let : TopologicalSpace X := ⊥
  let : DiscreteTopology X := ⟨rfl⟩
  have hf : (top X).Piecewise f s := h.by_piece fun _ ht _ => by
    rintro ⟨a, e⟩
    exact .one ht (continuousOn_const.congr e)
  exact (hc.image _ hf.continuousOn).subsingleton ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

def affine (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : AffinePlot E where
 Admissible {F} _ _ _ {s} _ f := ∃ a : F →ᵃ[ℝ] E, EqOn f a s
 const _ x := ⟨AffineMap.const ℝ _ x, fun _ _ => rfl⟩
 pull h a i e := by
   obtain ⟨b, hb⟩ := h
   exact ⟨b.comp a, fun _ hy => (e hy).trans (hb (i hy))⟩

variable {P}

lemma Piecewise.comp {t : Set F} {g : F → X} (h : P.Piecewise g t) {a : E → F}
    (ha : (affine F).Piecewise a s) (i : MapsTo a s t) : P.Piecewise (g ∘ a) s := by
  refine ha.by_piece fun _ hs' j => ?_
  rintro ⟨b, hb⟩
  exact h.pull hs' b (fun _ hy => hb hy ▸ i (j hy)) (fun _ hy => congrArg g (hb hy))

open scoped _root_.Topology

structure Family (P : AffinePlot X) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (s : Set E) where
  get : s → X
  piece : ∃ f, P.Piecewise f s ∧ ∀ x : s, f x = get x

lemma Family.ext {a b : Family P s} (eq : a.get = b.get) : a = b := by
  cases a; cases b; cases eq; rfl

lemma Family.piecewise (z : Family P s) (e : ∀ x : s, f x = z.get x) : P.Piecewise f s := by
  obtain ⟨g, h, k⟩ := z.piece
  exact h.congr fun x hx => (e ⟨x, hx⟩).trans (k ⟨x, hx⟩).symm

namespace Family

variable {t : Set F}

def pull (z : Family P t) (hs : Cell s) (a : E →ᵃ[ℝ] F) (i : MapsTo a s t) : Family P s where
  get x := z.get ⟨a x.val, i x.prop⟩
  piece := by
    obtain ⟨g, h, k⟩ := z.piece
    exact ⟨g ∘ a, h.pull hs a i (fun _ _ => rfl), fun x => k ⟨_, i x.prop⟩⟩

variable {Q}

def prod (z : Family P s) (w : Family Q s) : Family (P.prod Q) s where
  get x := (z.get x, w.get x)
  piece := by
    obtain ⟨g, hg, kg⟩ := z.piece; obtain ⟨b, hb, kb⟩ := w.piece
    exact ⟨fun x => (g x, b x), (piecewise_prod ..).mpr ⟨hg, hb⟩, fun x => Prod.ext (kg x) (kb x)⟩

end Family
end AffinePlot
end

noncomputable section

namespace AffinePlot
open Set Function

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma Cell.prod {s : Set E} {t : Set F} (hs : Cell s) (ht : Cell t) : Cell (s ×ˢ t) :=
  ⟨hs.nonempty.prod ht.nonempty, hs.compact.prod ht.compact, hs.convex.prod ht.convex⟩

lemma intervalCell : Cell (Icc (0 : ℝ) 1) :=
  ⟨nonempty_Icc.mpr zero_le_one, isCompact_Icc, convex_Icc _ _⟩

/-- Check piecewise on regions with distinguished minimum. -/
lemma Piecewise.of_min {X : Type} {P : AffinePlot X} {s : Set E} {f : E → X} (hs : Cell s)
    {ι : Type*} [Finite ι] [Nonempty ι] (a : ι → E →ᵃ[ℝ] ℝ)
    (h : ∀ i t, Cell t → t ⊆ s → (∀ x ∈ t, ∀ j, a i x ≤ a j x) → P.Piecewise f t) :
    P.Piecewise f s := by
  let t i := s ∩ ⋂ j, {x | 0 ≤ (a j - a i) x}
  have test i x : x ∈ t i ↔ x ∈ s ∧ ∀ j, a i x ≤ a j x := by
    simp [t, mem_iInter]
  have e : s = ⋃ i, t i := by
    refine Subset.antisymm ?_ (iUnion_subset fun _ => inter_subset_left)
    intro x hx
    obtain ⟨i, hi⟩ := Finite.exists_min (fun i => a i x)
    exact mem_iUnion.mpr ⟨i, (test i x).mpr ⟨hx, hi⟩⟩

  rw [e]
  refine Piecewise.iUnion fun i => ?_
  rcases (t i).eq_empty_or_nonempty with k|k
  · rw [k]; exact .empty
  refine h i (t i) ⟨k, ?_, ?_⟩ inter_subset_left (fun x hx => ((test i x).mp hx).2)
  · exact hs.compact.inter_right (isClosed_iInter fun _ =>
      isClosed_le continuous_const (AffineMap.continuous_of_finiteDimensional _))
  · exact hs.convex.inter (convex_iInter fun j =>
      (convex_Ici _).affine_preimage (a j - a i))

end AffinePlot

end

end

end OAI.Topology

namespace OAI.Topology.AffinePlot

noncomputable section

section
open _root_.CategoryTheory MonoidalCategory CartesianMonoidalCategory
open Set Simplicial

abbrev simplexAmbient (n : SimplexCategory) := Fin (n.len+1) → ℝ

abbrev standardSimplex (n : SimplexCategory) :=
  OAI.Analysis.FunctionSimplex.stdSimplex ℝ (Fin (n.len+1))

lemma simplexCell (n : SimplexCategory) : Cell (standardSimplex n) :=
  ⟨⟨_, (OAI.Analysis.FunctionSimplex.stdSimplex.vertex 0).prop⟩,
      Analysis.FunctionSimplex.isCompact_stdSimplex _ _, Analysis.FunctionSimplex.convex_stdSimplex
      _ _⟩

variable {X Y Z : Type} {P : AffinePlot X} {Q : AffinePlot Y} {R : AffinePlot Z}
variable {m n : SimplexCategory}

def push (f : m ⟶ n) : standardSimplex m → standardSimplex n :=
  OAI.Analysis.FunctionSimplex.stdSimplex.map f

def pushAff (f : m ⟶ n) : simplexAmbient m →ᵃ[ℝ] simplexAmbient n :=
  (FunOnFinite.linearMap ℝ ℝ f).toAffineMap

def restrictSimplex (f : m ⟶ n) (z : P.Family (standardSimplex n)) : P.Family (standardSimplex m) :=
  z.pull (simplexCell _) (pushAff f) (fun _ hx => (push f ⟨_, hx⟩).prop)

def singularSet (P : AffinePlot X) : SSet.{0} where
  obj n := P.Family (standardSimplex n.unop)
  map f := ↾(restrictSimplex f.unop)
  map_id _ := by
    apply ConcreteCategory.hom_ext; intro z
    apply Family.ext; funext x
    exact congrArg z.get (OAI.Analysis.FunctionSimplex.stdSimplex.map_id_apply x)
  map_comp f g := by
    apply ConcreteCategory.hom_ext; intro z
    apply Family.ext; funext x
    exact congrArg z.get (OAI.Analysis.FunctionSimplex.stdSimplex.map_comp_apply g.unop f.unop
        x).symm

lemma dim0 (x y : standardSimplex ⦋0⦌) : x = y := by
  apply Subtype.ext; funext i
  have : Subsingleton (Fin (⦋0⦌.len + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  rw [Subsingleton.elim i 0]
  have h (z : standardSimplex ⦋0⦌) : z.val 0 = 1 := by
    simpa using z.prop.2
  rw [h, h]

end
/-! Kan property and criterion for fibrations. -/

noncomputable section

open _root_.CategoryTheory Simplicial Set

variable {N M : SimplexCategory}

namespace Horn
variable {X : Type} {P : AffinePlot X} {n : ℕ}
local notation "K" => Fin (n+2)

variable {i : Fin (n+2)}

variable (H : (SSet.horn (n+1) i : SSet.{0}) ⟶ P.singularSet)

abbrev Out (i : K) := {j : K // j ≠ i}

local instance (i : K) : Nonempty (Out i) := by
  obtain ⟨j, hj⟩ := exists_ne i
  exact ⟨⟨j, hj⟩⟩

end Horn

end

end

end OAI.Topology.AffinePlot
