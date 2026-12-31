module

public import OAI.NumberTheory.Langlands.Plaque.Geo
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoTransversal

/-!
# Coloring plaques

Coloring to avoid interactions (`collapse:weights` in 4 and `mark:aggregate` in 5).
The neighbor graph modulo a compact open subgroup has bounded degree; one has to ensure
absence of loops (in applications by a degree constraint), and that color classes are
legitimate plaques. We use greedy colors in the form of successively removing a maximal
independent set from the uncolored vertices. Using a countable locally finite decomposition
into independent patches gives such a set without leaving the plaque algebra.
-/

open MeasureTheory Set Filter Topology MulOpposite
open scoped Pointwise

namespace OAI.NumberTheory.Langlands.Plaque.Geo

open Topology.Langlands

variable {J D H : Type} [Group J] [MulAction Jᵐᵒᵖ D]
  [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
  [TopologicalSpace J] [TopologicalSpace D]
variable [Group H] [TopologicalSpace H]
  {G : Geo J D H} {K : Subgroup J} (ok : G.OK)

variable [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace J]
  [SecondCountableTopology J] [BorelSpace J]
  [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] [BorelSpace D]
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [BorelSpace H]
  [Nonempty D]

set_option linter.unusedSectionVars false

lemma Stable.iUnion {t : ℕ → Set D} (hK : IsCO K) (ht : ∀ n, G.Stable K (t n))
    (lf : LocallyFinite t) : G.Stable K (⋃ n, t n) := by
  have fix : Plaques.Fixed K (⋃ n, t n) := by
    intro j hj
    simp_rw [preimage_iUnion, fun n => (ht n).fixed j hj]
  refine ⟨⟨⟨.iUnion fun n => (ht n).measurableSet,?_⟩,
    fun v => by simp_rw [preimage_iUnion, fun n => (ht n).invariant v],
    ?_⟩,fix⟩
  · refine measure_mono_null ?_ (measure_iUnion_null fun n => (ht n).null)
    rw [frontier,lf.closure_iUnion]
    rintro x ⟨hx,hn⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,hi,fun h => hn (interior_mono (subset_iUnion _ i) h)⟩
  · filter_upwards [hK.mem_nhds] with j hj using fix j hj

namespace Color

def near (T : Set J) (s : Set D) : Set D :=
  {x | ∃ j ∈ T, op j • x ∈ s}

lemma reps {T : Set J} (hK : IsCO K) (hT : IsCompact T) :
    ∃ F : Finset J, ∀ s : Set D, Plaques.Fixed K s →
      near T s = ⋃ j ∈ F, (op j • ·) ⁻¹' s := by
  obtain ⟨F,hF,h⟩ := hT.elim_nhds_subcover (fun j => (j⁻¹ * ·) ⁻¹' (K : Set J)) (by
    intro j _
    exact (hK.isOpen.preimage (continuous_const.mul continuous_id')).mem_nhds
      (by simp))
  refine ⟨F,fun s fix => ?_⟩
  ext x
  constructor
  · rintro ⟨j,hj,hx⟩
    obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (h hj)
    refine mem_iUnion₂.mpr ⟨i,hi,(Set.ext_iff.mp (fix (i⁻¹*j) hi') (op i • x)).mp ?_⟩
    simpa only [mem_preimage, ← mul_smul, ← op_mul,mul_inv_cancel_left]
  · intro hx
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hx
    exact ⟨j,hF j hj,hx⟩

variable {T : Set J} (hK : IsCO K) (hT : IsCompact T)
    (symm : ∀ j ∈ T, j⁻¹ ∈ T) (left : ∀ i ∈ K, ∀ j ∈ T, i*j ∈ T)
    (free : ∀ d, ∀ j ∈ T, ∀ v, G.view d (1,j,v) ≠ d)

include ok hK hT left

lemma near_stable {s} (hs : G.Stable K s) : G.Stable K (near T s) := by
  obtain ⟨F,hF⟩ := reps (D := D) hK hT
  constructor
  · rw [hF s hs.fixed]
    clear hF
    classical
    induction F using Finset.induction_on with
    | empty => simp; exact .empty
    | insert j F _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (ok.large_smul hs.1 _).union ih
  · intro i hi
    ext x
    constructor
    · rintro ⟨j,hj,hx⟩
      exact ⟨_,left i hi j hj,by rw [op_mul,mul_smul]; exact hx⟩
    · rintro ⟨j,hj,hx⟩
      exact ⟨_,left _ (K.inv_mem hi) j hj,by
        rwa [← mul_smul, ← op_mul,mul_inv_cancel_left]⟩

include symm free

lemma pieces :
    ∃ p : ℕ → Set D, (∀ n, G.Stable K (p n)) ∧ LocallyFinite p ∧
      (⋃ n, p n) = univ ∧ ∀ n, Plaques.Independent T (p n) := by
  let := ok.compact; let := ok.topGroup
  have pick (d : D) :
      ∃ U ∈ 𝓝 (1:H), ∀ j ∈ T, ∀ v, ∀ a ∈ U, ∀ b ∈ U, G.view d (a*b⁻¹,j,v) ≠ d := by
    have c := hT.prod (isCompact_univ (X := G.V))
    let B : Set ((J × G.V) × H × H) := {z | G.view d (z.2.1*z.2.2⁻¹,z.1) ≠ d}
    have opn : IsOpen B :=
      isOpen_ne_fun ((ok.continuous_view d).comp (by fun_prop)) continuous_const
    obtain ⟨U,hU,h⟩ := widen c (y := 1) opn (by
      rintro ⟨j,v⟩ ⟨hj,_⟩
      simpa [B] using free d j hj v)
    exact ⟨U,hU,fun j hj v => h (j,v) ⟨hj,trivial⟩⟩
  choose U hU h using pick
  obtain ⟨a,-,m,-,lf,e⟩ := ok.countable_tubes hK .univ (fun _ _ => rfl) U hU
  refine ⟨_,fun n => ok.stable_tube hK (a n),lf,e,?_⟩
  intro n j hj
  refine disjoint_left.mpr ?_
  rintro _ ⟨⟨x,i,v⟩,⟨hx,hi,_⟩,rfl⟩ ⟨⟨y,k,w⟩,⟨hy,hk,_⟩,eq⟩
  have t : i*j*k⁻¹ ∈ T := by
    simpa using symm _ (left k hk _ (symm _ (left i hi j hj)))
  apply h _ _ t (v*w⁻¹) x (m n (subset_closure hx)) y (m n (subset_closure hy))
  simp only [← ok.as_smul] at eq
  have q := congrArg (G.view · (y⁻¹,k⁻¹,w⁻¹)) eq.symm
  simpa [ok.act,ok.as_shift,ok.shift_one] using q

def greedy (T : Set J) (s : Set D) (p : ℕ → Set D) (n : ℕ) : Set D :=
  (p n ∩ s) \ near T (⋃ i : Fin n, greedy T s p i)
termination_by n

lemma maximal {s} (hs : G.Stable K s) :
    ∃ r ⊆ s, G.Stable K r ∧ Plaques.Independent T r ∧ s ⊆ r ∪ near T r := by
  obtain ⟨p,hp,lf,e,ind⟩ := pieces ok hK hT symm left free
  let r := greedy T s p
  have eq n : r n = (p n ∩ s) \ near T (⋃ i : Fin n, r i) :=
    greedy.eq_def T s p n
  have sub n : r n ⊆ p n ∩ s := (eq n).subset.trans sdiff_subset
  have sep (i k : ℕ) (l : i < k) (j : J) (hj : j ∈ T)
      {x} (hx : x ∈ r k) (hy : op j • x ∈ r i) : False :=
    ((eq k).subset hx).2 ⟨_,hj, mem_iUnion.mpr ⟨⟨i,l⟩,hy⟩⟩
  refine ⟨⋃ n, r n,iUnion_subset fun n => (sub n).trans inter_subset_right,
    .iUnion hK ?_ (lf.subset fun n => (sub n).trans inter_subset_left),?_,?_⟩
  · intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rw [eq]
      refine ((hp n).inter hs).sdiff (near_stable ok hK hT left ?_)
      change G.Stable K (⨆ i : Fin n, r i)
      rw [← Finset.sup_univ_eq_iSup]
      exact Stable.sup _ (fun i _ => ih i.val i.isLt)
  · intro j hj
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp (show op j • x ∈ ⋃ n, r n from hy)
    rcases lt_trichotomy k i with l | rfl | l
    · exact sep _ _ l _ hj hi hk
    · exact disjoint_left.mp (ind _ j hj) (sub _ hi).1 (sub _ hk).1
    · exact sep _ _ l _ (symm _ hj) hk (by simpa)
  · intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp (e.symm.subset (mem_univ x))
    by_cases h : x ∈ near T (⋃ i : Fin n, r i)
    · obtain ⟨j,hj,h⟩ := h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact .inr ⟨j,hj,mem_iUnion.mpr ⟨_,hi⟩⟩
    · exact .inl (mem_iUnion.mpr ⟨n,(eq n).symm.subset ⟨⟨hn,hx⟩,h⟩⟩)

lemma many (N : ℕ) {s} (hs : G.Stable K s) :
    ∃ r : Fin N → Set D, (∀ i, r i ⊆ s) ∧
      (∀ i, G.Stable K (r i) ∧ Plaques.Independent T (r i)) ∧
      Pairwise (fun i j => Disjoint (r i) (r j)) ∧
      ∀ x ∈ s, (∀ i, x ∉ r i) → ∀ i, x ∈ near T (r i) := by
  induction N generalizing s with
  | zero =>
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    exact fun _ _ _ i => i.elim0
  | succ n ih =>
    obtain ⟨r,sub,st,ind,h⟩ := maximal ok hK hT symm left free hs
    obtain ⟨t,sub',props,p,q⟩ := ih (hs.sdiff st)
    have dj i : Disjoint r (t i) := disjoint_left.mpr fun _ hx hx' => (sub' _ hx').2 hx
    refine ⟨Fin.cons r t, ?_, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact sub
      | succ i => exact (sub' i).trans sdiff_subset
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨st,ind⟩
      | succ i => exact props i
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> intro h
      · exact (h rfl).elim
      · exact dj _
      · exact (dj _).symm
      · exact p (fun e => h (congrArg Fin.succ e))
    · intro x hx hu i
      have no : x ∉ r := hu 0
      cases i using Fin.cases with
      | zero => exact (h hx).resolve_left no
      | succ i => exact q x ⟨hx,no⟩ (fun j => hu j.succ) i

lemma colorable : G.plaques.Colorable K T := by
  obtain ⟨F,hF⟩ := reps (D := D) hK hT
  obtain ⟨r,_,p,d,h⟩ := many ok hK hT symm left free (F.card+1)
    (s := univ) ⟨.univ,fun _ _ => rfl⟩
  refine ⟨_,r,fun i => ⟨(ok.matches.large _).mpr (p i).1.1,(p i).1.2,(p i).2⟩,
    d, eq_univ_of_forall (fun x => ?_)⟩
  by_contra hx
  have pick (i : Fin (F.card + 1)) : ∃ j ∈ F, op j • x ∈ r i := by
    have e := h x trivial (fun k h => hx (mem_iUnion.mpr ⟨k,h⟩)) i
    rw [hF _ (p i).1.fixed] at e
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp e; exact ⟨_,hj,hx⟩
  choose f hf fx using pick
  have inj : Function.Injective (fun i => (⟨f i,hf i⟩ : F)) := by
    intro i j e
    have e : f i = f j := congrArg Subtype.val e
    by_contra n
    exact disjoint_left.mp (d n) (fx i) (e.symm ▸ fx j)
  simpa using Fintype.card_le_of_injective _ inj

end Color

include ok

/-- A global finite coloring. On double cosets containing the edges (excluding the
identity coset), the right action should have no stabilizers modulo noise. -/
public theorem OK.colorable (hK : IsCO K) {O : Set J} (hO : IsCompact O)
    (free : ∀ d, ∀ j ∈ (K : Set J) * O * (K : Set J), ∀ v,
      G.view d (1,j,v) = d → j ∈ K) :
    G.plaques.Colorable K (O \ (K : Set J)) := by
  let S := ((K : Set J) * O * (K : Set J)) \ (K : Set J)
  have hS : IsCompact S := ((hK.isCompact.mul hO).mul hK.isCompact).diff hK.isOpen
  let T := S ∪ S⁻¹
  have symm : ∀ j ∈ T, j⁻¹ ∈ T := by
    rintro j (h|h)
    · exact .inr (show j⁻¹⁻¹ ∈ S by simpa)
    · exact .inl h
  have bi : ∀ i ∈ K, ∀ j ∈ S, i*j ∈ S ∧ j*i ∈ S := by
    rintro i hi _ ⟨⟨_,⟨k,hk,y,hy,rfl⟩,z,hz,rfl⟩,hn⟩
    refine ⟨⟨?_,fun h => hn ?_⟩,⟨?_,fun h => hn ?_⟩⟩
    · exact ⟨_,⟨_,K.mul_mem hi hk,_,hy,rfl⟩,_,hz,by simp [mul_assoc]⟩
    · simpa using K.mul_mem (K.inv_mem hi) h
    · exact ⟨_,⟨_,hk,_,hy,rfl⟩,_,K.mul_mem hz hi,by simp [mul_assoc]⟩
    · simpa using K.mul_mem h (K.inv_mem hi)
  have left : ∀ i ∈ K, ∀ j ∈ T, i*j ∈ T := by
    rintro i hi j (h|h)
    · exact .inl (bi i hi j h).1
    · right
      change (i*j)⁻¹ ∈ S
      rw [mul_inv_rev]
      exact (bi _ (K.inv_mem hi) _ h).2
  have no : ∀ d, ∀ j ∈ T, ∀ v, G.view d (1,j,v) ≠ d := by
    rintro d j (h|h) v e
    · exact h.2 (free d j h.1 v e)
    · change j⁻¹ ∈ S at h
      refine h.2 (free d _ h.1 v⁻¹ ?_)
      simpa [ok.act,ok.as_shift,ok.shift_one] using
        congrArg (G.view · (1,j⁻¹,v⁻¹)) e.symm
  have sub : O \ (K : Set J) ⊆ T := by
    rintro j ⟨h,n⟩
    exact .inl ⟨⟨_,⟨_,K.one_mem,_,h,rfl⟩,_,K.one_mem,by simp⟩,n⟩
  obtain ⟨_,r,p,h⟩ := Color.colorable ok hK (hS.union hS.inv) symm left no
  exact ⟨_,r,fun i => ⟨(p i).1,(p i).2.1, fun _ hj => (p i).2.2 _ (sub hj)⟩,h⟩

public theorem OK.colorable_of_free (hK : IsCO K) {O : Set J} (hO : IsCompact O)
    (B : Subgroup J) (le : K ≤ B) (sub : O ⊆ B)
    (free : ∀ d, ∀ j ∈ B, ∀ v, G.view d (1,j,v) = d → j = 1) :
    G.plaques.Colorable K (O \ (K : Set J)) := by
  apply ok.colorable hK hO
  rintro d _ ⟨_,⟨_,hx,_,hy,rfl⟩,_,hz,rfl⟩ v e
  dsimp only
  rw [free _ _ (B.mul_mem (B.mul_mem (le hx) (sub hy)) (le hz)) _ e]
  exact K.one_mem

public theorem OK.colorable_compact (hK : IsCO K) (B : Subgroup J)
    (hB : IsCompact (B : Set J)) (le : K ≤ B) :
    G.plaques.Colorable K ((B : Set J) \ (K : Set J)) :=
  ok.colorable_of_free hK hB B le Subset.rfl (ok.free_compact B hB)

end OAI.NumberTheory.Langlands.Plaque.Geo
