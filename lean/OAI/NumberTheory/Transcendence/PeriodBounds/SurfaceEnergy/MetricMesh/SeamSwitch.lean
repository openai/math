module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.DyadicRefinement

/-!
# InducedLatticeBounds switches

Two meshes tile the same faces with different stitching. Control the number
of local switches required to pass from one mesh to the other (*Arithmetic estimates*
lines 6955–66). Used for comparing costs under a local gluing estimate.

`Joint` is an orbit-size bound on points of triangles, using **both**
sets of seam identifications at once. It holds with a face-count bound
times six, by barycentric weights. Uniform under dyadic subdivision.
To make a switch, one can replace the stitching on an entire small orbit
of edge midpoints at once.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Mesh

open Set Filter Topology
open scoped NNReal

variable {ι : Type} {M N : Mesh ι} {k n : ℕ}

def support (P : ι → ℂ → Prop) : Set (ι × ℂ) :=
  {a | a.2 ∈ patch ∧ P a.1 a.2}

/-- Through every point, a small finite set stable under both stitchings. -/
def Joint (M N : Mesh ι) (k : ℕ) : Prop :=
  ∀ i z, ∃ P, M.Fits P ∧ N.Fits P ∧ P i z ∧
    (support P).Finite ∧ (support P).ncard ≤ k

lemma Joint.mono (h : M.Joint N k) (le : k ≤ n) : M.Joint N n := by
  intro i z
  obtain ⟨P,m,t,hp,fin,c⟩ := h i z
  exact ⟨P,m,t,hp,fin,c.trans le⟩

lemma Joint.symm (h : M.Joint N k) : N.Joint M k := by
  intro i z
  obtain ⟨P,m,t,hp⟩ := h i z
  exact ⟨P,t,m,hp⟩

lemma Joint.bounded (h : M.Joint N k) : M.Bounded k := by
  rintro ⟨i,z⟩
  obtain ⟨P,m,_,hp,fin,c⟩ := h i z
  refine le_trans ?_ c
  exact ncard_le_ncard_of_injOn (Prod.map id corner)
    (fun _ r => ⟨corner_mem _, Eq.mp (m.rel r) hp⟩)
    (Function.injective_id.prodMap corner_injective).injOn fin

lemma joint (M N : Mesh ι) [Finite ι] : M.Joint N (Nat.card ι * 6) := by
  intro i z
  let P (_ : ι) w := ∃ σ : Equiv.Perm (Fin 3), ∀ j, wt w j = wt z (σ j)
  have fit (A : Mesh ι) : A.Fits P := by
    intro e _ t _
    obtain ⟨σ,h⟩ := A.wt_side_perm e (A.twin e)
    apply propext
    constructor
    · rintro ⟨τ,k⟩
      exact ⟨σ.trans τ, fun j => (h _ _).trans (k _)⟩
    · rintro ⟨τ,k⟩
      exact ⟨σ.symm.trans τ, fun j => by simpa [h] using k (σ.symm j)⟩
  obtain ⟨s,fin,c,sub⟩ := exists_fiber_cover (ι := ι) z
  have hs : support P ⊆ s := by
    rintro a ⟨_,_,e⟩
    exact sub a _ e
  exact ⟨P,fit M,fit N,⟨Equiv.refl _,fun _ => rfl⟩,fin.subset hs,(ncard_le_ncard hs fin).trans c⟩

lemma Bounded.joint [Finite ι] (h : M.Bounded k) : M.Joint M (3*k*6) := by
  intro i z
  let n := M.neighbors i
  obtain ⟨s,fin,c,sub⟩ := exists_fiber_cover (ι := n) z
  refine ⟨_,M.fits_rel (i,z),M.fits_rel _,.refl _,
    (finite_rel _ _).subset (fun _ hb => hb.2), ?_⟩
  refine le_trans ?_ ((ncard_image_le (f := Prod.map (Subtype.val (p := (· ∈ n))) id) fin).trans
    (c.trans (Nat.mul_le_mul_right _ (by simpa [n] using h.neighbors i))))
  refine ncard_le_ncard ?_ (fin.image _)
  rintro ⟨j,w⟩ ⟨_,(r : M.Rel (i,z) (j,w))⟩
  obtain ⟨σ,e⟩ := r.wt_perm
  exact ⟨⟨⟨j,r.bridge.neighbor (by norm_num)⟩,w⟩,sub _ σ e,rfl⟩

lemma Joint.stack (h : M.Joint N k) : (M.stack N).Joint M.split (k*2) := by
  intro a z
  obtain ⟨P,m,t,hp,fin,c⟩ := h a.1 z
  refine ⟨_,m.stack t,M.fits_split P,hp,?_⟩
  have f := fin.prod (finite_univ : (univ : Set Bool).Finite)
  let push : ((ι × ℂ) × Bool) → ((ι × Bool) × ℂ) :=
    fun x => ((x.1.1,x.2),x.1.2)
  have sub : support (P ∘ Prod.fst) ⊆ push '' (support P ×ˢ univ) :=
    fun x hx => ⟨((x.1.1,x.2),x.1.2),⟨hx,trivial⟩,rfl⟩
  refine ⟨(f.image _).subset sub,(ncard_le_ncard sub (f.image _)).trans
    ((ncard_image_le f).trans ?_)⟩
  simpa [ncard_prod,ncard_univ] using Nat.mul_le_mul_right 2 c

/-- Inflation factor for joint bounds on dyadic meshes. -/
def multiplier : ℕ := Panel.exists_through_bound.choose

lemma Joint.refine (h : M.Joint N k) (n) :
    (M.refine n).Joint (N.refine n) (k * multiplier) := by
  rintro ⟨i,v⟩ z
  obtain ⟨P,m,t,hp,fin,c⟩ := h i (v.map z)
  refine ⟨_,m.loom n,t.loom n,hp,?_⟩
  have := fin.to_subtype
  let s (a : support P) := (fun u => ((a.val.1,u),u.homeo.symm a.val.2)) ''
    {u : Panel n | a.val.2 ∈ u.piece}
  have sub : support (loom P n) ⊆ ⋃ a, s a := by
    rintro ⟨⟨j,u⟩,w⟩ ⟨hw,e⟩
    exact mem_iUnion.mpr ⟨⟨(j,u.map w),u.mapsTo hw,e⟩,u,⟨_,hw,rfl⟩,
      Prod.ext rfl (u.homeo.left_inv w)⟩
  have f := finite_iUnion (f := s) fun _ => (toFinite _).image _
  refine ⟨f.subset sub,(ncard_le_ncard sub f).trans
    ((ncard_union_bound s (n := multiplier) ?_).trans (Nat.mul_le_mul_right _ (by simpa)))⟩
  intro a
  exact (ncard_image_le (toFinite _)).trans (Panel.exists_through_bound.choose_spec n _)

lemma Bounded.refine [Finite ι] (h : M.Bounded k) (n) :
    (M.refine n).Bounded (3*k*6 * multiplier) :=
  (h.joint.refine n).bounded

/-- Edges treated differently. -/
def difference (M N : Mesh ι) : Set (Edge ι) := {e | M.twin e ≠ N.twin e}

lemma Component.ncard_difference {κ : Type} [Finite κ] {M' N' : Mesh κ} {f}
    (h : M.Component M' f) (h' : N.Component N' f) :
    (M.difference N).ncard ≤ (M'.difference N').ncard := by
  refine ncard_le_ncard_of_injOn (Prod.map f id) ?_ (h.inj.prodMap Function.injective_id).injOn
  intro e he
  change M'.twin (f e.1,e.2) ≠ N'.twin (f e.1,e.2)
  rw [h.twin, h'.twin]
  exact (h.inj.prodMap Function.injective_id).ne he

lemma ncard_difference_quarter [Finite ι] (m : M.Closed) (t : N.Closed) (hn : M.neg = N.neg) :
    (M.quarter.difference N.quarter).ncard ≤ (M.difference N).ncard * 2 := by
  have sub : M.quarter.difference N.quarter ⊆
      (fun p => M.outer p.1 p.2) '' (M.difference N ×ˢ univ) := by
    intro a
    rcases M.slot_cases a with ⟨e,rfl|rfl|⟨b,rfl⟩⟩
    · simp [difference,twin_center]
    · simp [difference,twin_inset]
    intro h
    refine ⟨(e,b),⟨fun eq => h ?_,trivial⟩,rfl⟩
    rw [M.twin_outer (m.notMem _),outer_congr hn,N.twin_outer (t.notMem _),eq]
  refine (ncard_le_ncard sub).trans ((ncard_image_le (toFinite _)).trans ?_)
  simp [ncard_prod]

lemma ncard_difference_refine [Finite ι] (m : M.Closed) (t : N.Closed) (hn : M.neg = N.neg) (n) :
    ((M.refine n).difference (N.refine n)).ncard ≤ Nat.card ι * 3 * 2^n := by
  induction n with
  | zero =>
    refine (M.component_base.ncard_difference N.component_base).trans ?_
    simpa [Edge,ncard_univ,Nat.card_prod] using ncard_le_ncard (subset_univ (M.difference N))
  | succ n ih =>
    rw [pow_succ,← mul_assoc]
    exact ((M.component_more n).ncard_difference (N.component_more n)).trans
      ((ncard_difference_quarter (m.refine n) (t.refine n)
        (by rw [refine_neg_eq, refine_neg_eq, hn])).trans (Nat.mul_le_mul_right _ ih))

/-! ## Successive switching -/

variable {X : Type*} {f : ι → ℂ → X}

/-- Value at an edge midpoint. -/
def atMid (f : ι → ℂ → X) (e : Edge ι) := f e.1 (edge e.2 (1/2))

lemma Fits.atMid (h : M.Fits f) (m : M.Closed) (e) :
    atMid f e = atMid f (M.twin e) := by
  have := fits_iff_edge.mp h e (m.notMem _) (1/2) (by norm_num)
  have he : M.swap e (1/2) = 1/2 := by unfold swap; split <;> norm_num
  rwa [he] at this

private lemma fits_choice {R : Mesh ι} (m : M.Closed) (t : N.Closed) (h₁ : R.neg = M.neg)
    (h₂ : R.neg = N.neg) (pick : ∀ e, R.twin e = M.twin e ∨ R.twin e = N.twin e)
    (fm : M.Fits f) (fn : N.Fits f) : R.Fits f := by
  intro e _ x hx
  rcases pick e with eq|eq
  · rw [eq, show R.side = M.side by unfold side; rw [h₁]]
    exact fm (m.notMem _) x hx
  · rw [eq, show R.side = N.side by unfold side; rw [h₂]]
    exact fn (t.notMem _) x hx

private lemma switch_once [Finite ι]
    (h : M.Joint N k) (m : M.Closed) (t : N.Closed) (sg : M.neg = N.neg)
    (fm : M.Fits f) (fn : N.Fits f) (a : Edge ι) (ha : a ∈ M.difference N) :
    ∃ R : Mesh ι, R.Closed ∧ R.neg = M.neg ∧ R.Fits f ∧ R.Joint N k ∧
      (M.difference R).ncard ≤ k ∧ (∀ e ∈ M.difference R, atMid f e = atMid f a) ∧
      (R.difference N).ncard < (M.difference N).ncard := by
  classical
  obtain ⟨P,pm,pn,pa,fin,c⟩ := h a.1 (edge a.2 (1/2))
  let s := {e | atMid P e ∧ atMid f e = atMid f a}
  have sa : a ∈ s := ⟨pa,rfl⟩
  have em (e) : e ∈ s ↔ M.twin e ∈ s := by
    simp only [s,mem_ofPred_eq,← pm.atMid m e,← fm.atMid m e]
  have en (e) : e ∈ s ↔ N.twin e ∈ s := by
    simp only [s,mem_ofPred_eq,← pn.atMid t e,← fn.atMid t e]
  let R : Mesh ι :=
    { neg := M.neg
      rim := ∅
      twin := fun e => if e ∈ s then N.twin e else M.twin e
      invol := by
        intro e
        by_cases he : e ∈ s <;> simp [he,← em,← en]
      fixed := fun _ h => h.elim }
  have pick (e) : R.twin e = M.twin e ∨ R.twin e = N.twin e := by
    by_cases he : e ∈ s <;> simp [R,he]
  have sub : M.difference R ⊆ s := by
    intro e he
    by_contra no
    exact he (by simp [R,no])
  refine ⟨R,rfl,rfl,fits_choice m t rfl sg pick fm fn,?_,?_,fun _ he => (sub he).2,?_⟩
  · intro i z
    obtain ⟨Q,qm,qn,hq⟩ := h i z
    exact ⟨Q,fits_choice m t rfl sg pick qm qn,qn,hq⟩
  · refine le_trans ?_ c
    refine ncard_le_ncard_of_injOn (Prod.map id (fun j => edge j (1/2))) (fun e he =>
      ⟨edge_mem _ (by norm_num), (sub he).1⟩) ?_ fin
    refine (Function.injective_id.prodMap ?_).injOn
    intro i j eq
    have := wt_edge_third i (1/2)
    dsimp at eq
    rw [eq,wt_edge_zero_iff (by norm_num)] at this
    exact add_right_cancel this
  · refine ncard_lt_ncard ⟨?_,fun back => back ha (by simp [R,sa])⟩
    intro e he eq
    rcases pick e with he'|he'
    · exact he (he'.trans eq)
    · exact he he'

/-- Local cost estimate requested for switching. Only for sewings having
the given orientations and fitting the given face values. The valence
and number of affected edges are bounded; on affected edges the midpoint
values are identical. -/
def SwitchBound (k : ℕ) (neg : ι → Bool) (f : ι → ℂ → X) (cost : Mesh ι → ℝ) (D : ℝ) : Prop :=
  ∀ M N : Mesh ι, M.Closed → N.Closed → M.neg = neg → N.neg = neg → M.Fits f → N.Fits f →
    M.Bounded k → N.Bounded k → (M.difference N).ncard ≤ k →
      ∀ a : X, (∀ e ∈ M.difference N, atMid f e = a) → |cost M - cost N| ≤ D

lemma Joint.switch [Finite ι]
    (h : M.Joint N k) (m : M.Closed) (t : N.Closed) (sg : M.neg = N.neg)
    (fm : M.Fits f) (fn : N.Fits f) {cost D} (hd : 0 ≤ D) (b : SwitchBound k M.neg f cost D) :
    |cost M - cost N| ≤ (M.difference N).ncard * D := by
  induction count : (M.difference N).ncard using Nat.strong_induction_on generalizing M with
  | h n ih =>
    by_cases eq : M.twin = N.twin
    · rw [Mesh.ext sg eq (m.trans t.symm),sub_self,abs_zero]
      positivity
    obtain ⟨a,ha⟩ := Function.ne_iff.mp eq
    obtain ⟨R,r,s,fr,hR,c,e,lt⟩ := switch_once h m t sg fm fn a ha
    rw [count] at lt
    have rest : |cost R - cost N| ≤ (R.difference N).ncard * D :=
      ih _ lt hR r (s.trans sg) fr (by rwa [s]) rfl
    calc
      |cost M - cost N| ≤ |cost M - cost R| + |cost R - cost N| := abs_sub_le ..
      _ ≤ D + (R.difference N).ncard * D :=
        add_le_add (b M R m r rfl s fm fr h.bounded hR.bounded c _ e) rest
      _ ≤ n * D := by
        rw [add_comm, ← add_one_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast lt) hd

lemma Joint.switch_refine [Finite ι]
    (h : M.Joint N k) (m : M.Closed) (t : N.Closed) (sg : M.neg = N.neg)
    (fm : M.Fits f) (fn : N.Fits f) (n) {cost D} (hd : 0 ≤ D)
    (b : SwitchBound (k * multiplier) (M.refine n).neg (loom f n) cost D) :
    |cost (M.refine n) - cost (N.refine n)| ≤ (Nat.card ι : ℝ) * 3 * 2^n * D := by
  refine ((h.refine n).switch (m.refine n) (t.refine n)
    (by rw [refine_neg_eq,refine_neg_eq,sg]) (fm.loom _) (fn.loom _) hd b).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ncard_difference_refine m t sg n) hd

/-- Switch from two layers with opposite face orientations to the isolated
pairs. The common bound `k` need not depend on the number of faces: e.g.,
when the layers are refinements of fixed meshes, we can use
`(Mesh.joint M₀ N₀).refine l`. -/
lemma Joint.switch_split [Finite ι]
    (h : M.Joint N k) (m : M.Closed) (t : N.Closed) (sg : N.neg = M.rev.neg)
    (fm : M.Fits f) (fn : N.Fits f) (n) {cost D} (hd : 0 ≤ D)
    (b : SwitchBound (k * 2 * multiplier) ((M.stack N).refine n).neg
      (loom (f ∘ Prod.fst) n) cost D) :
    |cost ((M.stack N).refine n) - cost (M.split.refine n)| ≤
      (Nat.card ι : ℝ) * 6 * 2^n * D := by
  refine (h.stack.switch_refine (m.stack t) M.closed_split (neg_stack_eq_split sg)
    (fm.stack fn) (M.fits_split _) n hd b).trans_eq ?_
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  push_cast
  ring

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Mesh
