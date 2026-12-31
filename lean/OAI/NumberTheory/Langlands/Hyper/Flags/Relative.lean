module

public import OAI.NumberTheory.Langlands.Hyper.Flags.Cells

/-!
# Simplicial relative calculation

Relative to the union of facets opposite a set D. Adding one element to D,
we relativize once more against one facet.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper.Flags

variable {V : Type*} [AddCommGroup V]

structure Relative (M : AddSubgroup V) (J D : Face) (p : ℤ) (f : Cochain V) : Prop where
  mem : ∀ s, On J s → len s = p → f s ∈ M
  van : ∀ s, On J s → len s = p → ¬ D ⊆ carrier s → f s = 0

namespace Relative

variable {M : AddSubgroup V} {I J D : Face} {p q : ℤ} {f g : Cochain V}

lemma weaken (h : Relative M J D p f) {D' : Face} (le : D' ⊆ D) :
    Relative M J D' p f :=
  ⟨h.mem, fun s hs e miss => h.van s hs e (fun l => miss (le.trans l))⟩

lemma restr (h : Relative M J D p f) (le : I ⊆ J) : Relative M I D p f :=
  ⟨fun s hs => h.mem s (hs.grow le), fun s hs => h.van s (hs.grow le)⟩

lemma sub (hf : Relative M J D p f) (hg : Relative M J D p g) :
    Relative M J D p (f - g) :=
  ⟨fun s hs e => M.sub_mem (hf.mem s hs e) (hg.mem s hs e),
    fun s hs e miss => sub_eq_zero.mpr
      ((hf.van s hs e miss).trans (hg.van s hs e miss).symm)⟩

lemma cob (h : Relative M J D p f) (e : q = p+1) : Relative M J D q (δ f) :=
  ⟨fun _ hs l => δ_prop (· ∈ M) M.zero_mem (fun _ _ => M.sub_mem)
      (fun _ ts _ => h.mem _ (hs.shrink ts) (by omega)),
    fun _ hs _ miss => δ_vanish fun _ ts _ => h.van _ (hs.shrink ts) (by omega)
      (fun sub => miss (sub.trans (hs.narrow ts)))⟩

lemma addFacet {a} (h : Relative M J D p f)
    (z : ∀ s, On (J.erase a) s → len s = p → f s = 0) :
    Relative M J (insert a D) p f := by
  refine ⟨h.mem, fun s hs l miss => ?_⟩
  by_cases ha : a ∈ carrier s
  · exact h.van s hs l (fun sub => miss (Finset.insert_subset ha sub))
  · exact z s (hs.erase ha) l

lemma zFacet {a} (h : Relative M J (insert a D) p f)
    (s) (hs : On (J.erase a) s) (l : len s = p) :
    f s = 0 :=
  h.van s (hs.grow (Finset.erase_subset ..)) l
    (fun sub => hs.miss (sub (Finset.mem_insert_self ..)))

lemma extend (h : Relative M I D p f) (J : Face) :
    ∃ g, Relative M J D p g ∧ ∀ s, On I s → g s = f s := by
  classical
  refine ⟨fun s => if On I s then f s else 0, ⟨fun s _ l => ?_, fun s _ l miss => ?_⟩,
    fun _ hs => ite_eq_left hs⟩
  · split
    · next hs => exact h.mem s hs l
    · exact M.zero_mem
  · split
    · next hs => exact h.van s hs l miss
    · rfl

/-- Acyclic for a proper subset of facets; otherwise acyclic except
at top length. -/
theorem solve (sub : D ⊆ J) (bd : D.card < J.card ∨ p < J.card)
    (h : Relative M J D p f)
    (coc : ∀ s, On J s → len s = p + 1 → δ f s = 0) :
    ∃ g, Relative M J D (p-1) g ∧ ∀ s, On J s → len s = p → δ g s = f s := by
  induction D using Finset.induction generalizing J p f with
  | empty =>
    rcases Finset.eq_empty_or_nonempty J with rfl|ne
    · have : p < 0 := by simpa using bd
      refine ⟨0, ⟨fun _ _ _ => M.zero_mem, fun _ _ _ _ => rfl⟩,
        fun s _ _ => by have := len_nonneg s; omega⟩
    refine ⟨apex J f,
      ⟨fun s hs l => ?_, fun _ _ _ miss => (miss (Finset.empty_subset _)).elim⟩,
      fun s hs l => ?_⟩
    · rw [apex]
      split
      · exact M.zero_mem
      · next hm => exact h.mem _ (hs.apex ne hm) (by rw [len_cons, l, sub_add_cancel])
    · by_cases hm : J ∈ s
      · obtain ⟨_, rfl, hn⟩ := hs.starts hm
        exact apex_eq hn
      · have eq := apex_away (f := f) hm
        rw [apex, ite_eq_right hm, coc _ (hs.apex ne hm) (by rw [len_cons, l]), add_zero] at eq
        exact eq
  | insert a D ha ih =>
    obtain ⟨aj, dj⟩ := Finset.insert_subset_iff.mp sub
    have di : D ⊆ J.erase a :=
      fun _ hm => Finset.mem_erase.mpr ⟨fun e => ha (e ▸ hm), dj hm⟩
    have := Finset.card_le_card sub
    have := Finset.card_insert_of_notMem ha
    have := Finset.card_erase_of_mem aj
    have ij := Finset.erase_subset a J
    obtain ⟨g, hg, eg⟩ :=
      ih dj (.inl (by omega)) (h.weaken (Finset.subset_insert ..)) coc
    obtain ⟨u, hu, eu⟩ :=
      ih di (by omega) (hg.restr ij) (fun s hs l => by
        rw [sub_add_cancel] at l
        rw [eg s (hs.grow ij) l]
        exact h.zFacet s hs l)
    obtain ⟨v, hv, ev⟩ := hu.extend J
    refine ⟨g - δ v, (hg.sub (hv.cob (by omega))).addFacet ?_, ?_⟩
    · intro s hs l
      have : δ v s = δ u s := δ_congr fun _ ts _ => ev _ (hs.shrink ts)
      rw [Pi.sub_apply, this, eu s hs l, sub_self]
    · intro s hs l
      rw [δ_sub, square, sub_zero, eg s hs l]

lemma any (h : Relative M J D p f) : Relative ⊤ J D p f :=
  ⟨fun _ _ _ => trivial, h.van⟩

/-- A relative top class, nonbounding even in the larger coefficient group. -/
theorem top_class {x} (hx : x ∈ M) (ne : x ≠ 0) (J : Face) :
    ∃ f, Relative M J J J.card f ∧
      ¬ ∃ g : Cochain V, Relative ⊤ J J ((J.card:ℤ)-1) g ∧
        ∀ s, On J s → len s = J.card → δ g s = f s := by
  induction J using Finset.induction with
  | empty =>
    refine ⟨fun _ => x, ⟨fun _ _ _ => hx,
      fun _ _ _ miss => (miss (Finset.empty_subset _)).elim⟩, ?_⟩
    rintro ⟨g, _, e⟩
    have := e [] Cell.nil (by simp [len_nil])
    rw [δ] at this
    exact ne this.symm
  | insert a I ha ih =>
    obtain ⟨f, hf, ess⟩ := ih
    obtain ⟨v, hv, ev⟩ := hf.extend (insert a I)
    have er := Finset.erase_insert ha
    have bd := Finset.card_insert_of_notMem ha
    rw [show ((insert a I).card:ℤ) = (I.card:ℤ)+1 by omega, add_sub_cancel_right]
    refine ⟨δ v, (hv.cob rfl).addFacet ?_, ?_⟩
    · rw [er]
      intro _ hs _
      have := hs.length
      omega
    rintro ⟨g, hg, eg⟩
    have sub := Finset.subset_insert a I
    obtain ⟨u, hu, eu⟩ :=
      solve sub (.inl (by omega)) (hv.any.sub (hg.weaken sub)) (fun s hs l => by
        rw [δ_sub, Pi.sub_apply, eg s hs l, sub_self])
    refine ess ⟨u, hu.restr sub, fun s hs l => ?_⟩
    have he : g s = 0 := hg.zFacet s (by rw [er]; exact hs) l
    rw [eu s (hs.grow sub) l, Pi.sub_apply, he, sub_zero, ev s hs]

end Relative
end OAI.NumberTheory.Langlands.Hyper.Flags
