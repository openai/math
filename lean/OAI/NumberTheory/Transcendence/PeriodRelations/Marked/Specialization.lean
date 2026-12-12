module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.AlgebraicFrame
public import OAI.NumberTheory.Transcendence.Groups.RSys.Rational
import OAI.NumberTheory.Transcendence.Groups.RationalPoint
import OAI.NumberTheory.Transcendence.PeriodRelations.ConstructibleMaps.Ultrapower

/-!
# Specialization test by tuned streams

`Flows s f` says the value at the indicated generic visit
(embedding s, gauge one) matches the limit on every stream
tuned to s. See ConstructibleMaps.Sync for the sense of limit.

* For regular functions, this is the very definition of tuning.
* For a predicate with this property we can spread it
  (if true generically then true over some larger model).
* For families of complex vector subspaces with this property
  we get algebraicity: over a sufficiently large model there are
  columns of regular functions giving a basis of the subspace
  everywhere.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked
open Matrix Filter Module
open ModelQ Groups ConstructibleMaps

variable {k : Type} [Field k] [CharZero k] {M N : ModelQ k}
variable {s : k →+* ℂ}

def Flows (s : k →+* ℂ) {α : Type*} [Rel α] (f : Visit M → α) : Prop :=
  ∀ R : Tune s, Tracks R.lens (fun i => f (R.visit M i)) (f (.generic M s))

namespace Flows

variable {α β γ : Type*} [Rel α] [Rel β] [Rel γ] {f : Visit M → α} {g : Visit M → β}

lemma res_iff (e : M ≤ N) : Flows s (fun v => f (v.res e)) ↔ Flows s f := by
  constructor
  · exact fun h R => (h R).congr ((R.compat e).mono fun _ eq => congrArg f eq)
  · exact fun h R => (h R).congr ((R.compat e).mono fun _ eq => congrArg f eq.symm)

lemma restrict (h : Flows s f) (e : M ≤ N) :
    Flows s (fun v => f (v.res e)) :=
  (res_iff e).mpr h

lemma constant (a : α) (h : Stable a := by ac_sync) :
    Flows (M := M) s (fun _ => a) :=
  fun _ => Tracks.constant _ _ h

lemma map (h : Flows s f) (F : α → β) (hf : Stable F := by ac_sync) :
    Flows s (fun v => F (f v)) :=
  fun R => (h R).map F hf

lemma map₂ (h : Flows s f) (j : Flows s g)
    (F : α → β → γ) (hf : Stable F := by ac_sync) :
    Flows s (fun v => F (f v) (g v)) :=
  fun R => (h R).map₂ (j R) F hf

lemma ap {u : Visit M → α → β} (hu : Flows s u) (h : Flows s f) :
    Flows s (fun v => u v (f v)) :=
  fun R => (hu R).ap (h R)

lemma spread [Tame.Tameness] {P : Visit M → Prop}
    (hp : Flows s P) (h : P (.generic M s)) :
    ∃ (N : ModelQ k) (e : M ≤ N), ∀ v : Visit N, P (v.res e) :=
  Tune.compact s P fun R => (hp R).target.mp h

lemma matrix {m n : Type} [Finite m] [Rel m] [Discrete m]
    [Finite n] [Rel n] [Discrete n] (s : k →+* ℂ) (D : Matrix m n M) :
    Flows s (fun v => D.map v.c) := by
  intro R
  simpa only [R.mlim_eval] using tracks_mlim R.lens (fun i => D.map (R.visit M i).c)

end Flows

variable {m n : Type}

abbrev Space (n : Type) := Submodule ℂ (n → ℂ)

def columns [Fintype m] (C : Matrix n m ℂ) : Space n := C.mulVecLin.range

instance stable_columns [Fintype m] [Finite n] [Rel m] [Discrete m] [Rel n] [Discrete n] :
    Stable (columns (n := n) (m := m)) := by
  constructor
  intro L C h
  change Sync L (fun i => ((columns (C i)) : Set (n → ℂ)))
  change Sync L (fun i => Set.range (C i).mulVec)
  ac_sync

def FullRank [Fintype m] (C : Matrix n m ℂ) : Prop := Function.Injective C.mulVec

instance [Fintype m] [Finite n] [Rel m] [Discrete m] [Rel n] [Discrete n] :
    Stable (FullRank (n := n) (m := m)) := by
  unfold FullRank Function.Injective
  ac_sync

abbrev DefinedAt (s : k →+* ℂ) (V : Space n) : Prop :=
  letI := s.toAlgebra
  DefinedOver k (V : Set (n → ℂ))

variable [Fintype n]

lemma basis_defined {K : Type} [Field K] [Algebra K ℂ] {V : Space n}
    (h : DefinedOver K (V : Set (n → ℂ))) [Fintype m]
    (dim : finrank ℂ V = Fintype.card m) :
    ∃ C : Matrix n m K,
      FullRank (C.map (algebraMap K ℂ)) ∧ columns (C.map (algebraMap K ℂ)) = V := by
  obtain ⟨D,hd,i,g⟩ := h.exists_minj_range dim
  obtain ⟨C,rfl⟩ := isRationalPoint_matrix_iff_range.mp hd
  exact ⟨C,i,g⟩

lemma stable_space [Rel n] [Discrete n] {V : Space n}
    (h : DefinedOver ℚ (V : Set (n → ℂ))) : Stable V := by
  let m := Fin (finrank ℂ V)
  obtain ⟨C,_,e⟩ := basis_defined (m := m) h (Fintype.card_fin _).symm
  -- avoid a dependent rewrite
  suffices Stable (columns (C.map (algebraMap ℚ ℂ))) from e ▸ this
  refine stable_columns.ap ?_
  constructor
  intro L
  apply sync_pi
  intro i
  apply sync_pi
  intro j
  change Sync L (fun _ => (C i j : ℂ))
  ac_sync

namespace Flows

variable [Rel n] [Discrete n] {f : Visit M → Space n}

lemma defined (h : Flows s f) : DefinedAt s (f (.generic M s)) := by
  let := s.toAlgebra
  let R := Run.gen (fun _ => s)
  obtain ⟨l,hl⟩ := R.exists_aligned s
  intro σ hσ x hx
  let l' := l.twist (Fixes.rat σ).algEquiv
  have hl' : R.aligned s l' := by
    intro N
    refine RingHom.ext fun a => ?_
    exact (congrArg σ (DFunLike.congr_fun (hl N) a)).trans (hσ (N.inc a))
  obtain ⟨y,hy,ey⟩ := Full.fill l x
  have t : Tracks l y x := ⟨y,hy,ey,.rfl⟩
  have t' : Tracks l' y (twist σ x) := by
    obtain ⟨z,t'⟩ := Tracks.extend l' y
    have eq : z = twist σ x := funext fun j =>
      (t'.ap (.constant _ j)).q.symm.trans (congrArg σ (t.ap (.constant _ j)).q)
    exact eq ▸ t'
  have ok := (t.map₂ (h ⟨R,l,hl⟩) (· ∈ ·)).target.mp hx
  exact (t'.map₂ (h ⟨R,l',hl'⟩) (· ∈ ·)).target.mpr ok

lemma lift_columns [Tame.Tameness] (h : Flows s f)
    [Fintype m] (dim : finrank ℂ (f (.generic M s)) = Fintype.card m) :
    ∀ᶠ N in atTop, ∀ e : M ≤ N, ∃ D : Matrix n m N,
      ∀ v : Visit N, FullRank (D.map v.c) ∧ columns (D.map v.c) = f (v.res e) := by
  let := s.toAlgebra
  obtain ⟨C,i,g⟩ := basis_defined h.defined dim
  have : Nonempty (ModelQ k) := ⟨M⟩
  obtain ⟨P,p,A,hA⟩ := ((eventually_ge_atTop M).and (eventually_matrix C)).exists
  subst C
  let := plain m
  obtain ⟨J,j,h⟩ := ((matrix s A).map₂ (h.restrict p)
    (fun X V => FullRank X ∧ columns X = V)).spread ⟨i,g⟩
  filter_upwards [eventually_ge_atTop J] with N b _
  exact ⟨A.map (into (j.trans b)),fun v => h (v.res b)⟩

lemma square [Tame.Tameness] (h : Flows s f) :
    ∀ᶠ N in atTop, ∀ e : M ≤ N, ∃ A : Matrix n n N,
      ∀ v : Visit N, columns (A.map v.c) = f (v.res e) := by
  let V := f (.generic M s)
  let d := finrank ℂ V
  have hd : d ≤ Fintype.card n := V.finrank_le.trans_eq (finrank_pi _)
  let i := (Fin.castLEEmb hd).trans (Fintype.equivFin n).symm.toEmbedding
  filter_upwards [h.lift_columns (Fintype.card_fin d).symm] with N g e
  obtain ⟨D,hD⟩ := g e
  let A := Matrix.of fun a b => Function.extend i.toFun D.col 0 b a
  refine ⟨A,fun v => ?_⟩
  rw [← (hD v).2]
  simp only [columns,range_mulVecLin]
  have eq (j) : (A.map v.c).col (i j) = (D.map v.c).col j :=
    funext fun a => congrArg v.c (congrFun (i.injective.extend_apply D.col 0 j) a)
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨b,rfl⟩
    by_cases hb : b ∈ Set.range i
    · obtain ⟨j,rfl⟩ := hb
      rw [eq]
      exact Submodule.subset_span (Set.mem_range_self _)
    · have hz : (A.map v.c).col b = 0 := by
        ext a
        change ¬∃ j, i j = b at hb
        simp [col,A,Function.extend,hb]
      rw [hz]
      exact Submodule.zero_mem _
  · rintro _ ⟨j,rfl⟩
    exact ⟨_,eq j⟩

end Flows
end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
