module

public import OAI.NumberTheory.Langlands.UFrame.Strong
import Mathlib.Order.Filter.Finite
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Strong ultrafilter extension

A version of the good ultrafilter construction. To reindex an ultrafilter on ≤ κ indices
and get slow diagonalization for κ tests, use κ indices with an independent family of
2^κ coordinates, each taking values in the finite subsets of κ.

1. Start with a filter `D` maximal keeping all finite cylinders positive. Consequently for
each D-positive set, all but finitely many coordinates can take arbitrary prescribed values
on D-positive subsets thereof.
2. Deal with the 2^κ possible diagonal tasks in succession, decreasing the filter while
adding at most κ constraints per step. Before each step we therefore have a relative basis
over D of size < 2^κ; we can find a coordinate free on the D-positive intersections of
these basis sets with the task sets, and use this coordinate for the diagonal itself.

Here κ is infinite. The final ultrafilter extends this descending sequence.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open Cardinal Set Filter
universe u

variable {I T K A : Type u}

/-! ## Descending chains -/

private theorem thread_limit {S : Type u} [LinearOrder S] {D : Filter I} (hn : D.NeBot)
    (f c : S → Filter I) (hc : Antitone c) (h : ∀ s, c s ≤ D ⊓ f s) (hcn : ∀ s, (c s).NeBot) :
    (D ⊓ ⨅ s, f s).NeBot := by
  cases isEmpty_or_nonempty S
  · simpa
  · exact (iInf_neBot_of_directed' hc.directed_ge hcn).mono (le_inf
      ((iInf_le c (Classical.arbitrary S)).trans ((h _).trans inf_le_left))
      (le_iInf fun s => (iInf_le c s).trans ((h s).trans inf_le_right)))

/-- Meet all requests by successively adjoining filters, then taking the meet.
The `step` providing the next refinement takes the full history, so can use bounds
on the number of past generators, not just properties of the current filter. -/
private theorem thread [LinearOrder T] [WellFoundedLT T]
    (D : Filter I) (hn : D.NeBot) (want : T → Filter I → Prop)
    (force : A → Filter I)
    (step : ∀ (t : T) (old : Iio t → A),
      let d := D ⊓ ⨅ s, force (old s)
      ∃ w, d.NeBot → (d ⊓ force w).NeBot ∧
        ∀ f, f ≤ d ⊓ force w → f.NeBot → want t f) :
    ∃ f ≤ D, f.NeBot ∧ ∀ g ≤ f, g.NeBot → ∀ t, want t g := by
  choose next hnxt using step
  let acts (t : T) (rec : ∀ s : T, s < t → A) := next t fun s => rec s s.2
  let a := wellFounded_lt.fix (C := fun _ : T => A) acts
  let F t := force (a t)
  let d (t : T) := D ⊓ ⨅ s : Iio t, F s
  let c t := d t ⊓ F t
  have step' t : (d t).NeBot →
      (c t).NeBot ∧ ∀ f, f ≤ c t → f.NeBot → want t f := by
    have ha : a t = next t (fun s => a s) :=
      WellFounded.fix_eq (C := fun _ => A) wellFounded_lt acts t
    simp only [c, F, ha]
    exact hnxt t (fun s => a s)
  have before (t : T) (s : Iio t) : c t ≤ F s :=
    le_trans (b := d t) inf_le_left (inf_le_right.trans (iInf_le _ s))
  have lead t : c t ≤ D ⊓ F t := inf_le_inf inf_le_left le_rfl
  have hc : Antitone c := by
    intro s t h
    rcases eq_or_lt_of_le h with rfl | h
    · exact le_rfl
    · exact le_inf (le_inf ((lead t).trans inf_le_left)
        (le_iInf fun r => before t ⟨r, lt_trans r.2 h⟩)) (before t ⟨s, h⟩)
  have hd t : (d t).NeBot := by
    refine wellFounded_lt.induction (C := fun x => (d x).NeBot) t ?_
    · intro t ih
      exact thread_limit hn _ (fun s => c s) (fun _ _ le => hc le) (fun s => lead s)
        (fun s => (step' s (ih s s.2)).1)
  have hn' := thread_limit hn F c hc lead (fun t => (step' t (hd t)).1)
  refine ⟨_, inf_le_left, hn', fun _ hg hne t => (step' t (hd t)).2 _ (hg.trans ?_) hne⟩
  exact le_inf (inf_le_inf le_rfl (le_iInf fun s => iInf_le F s))
    (inf_le_right.trans (iInf_le F t))

/-! ## Adding sets -/

private def force (w : K → Set I) : Filter I := ⨅ k, 𝓟 (w k)

private theorem force_mem {w : K → Set I} {f : Filter I} (h : f ≤ force w) (k : K) :
    ∀ᶠ i in f, i ∈ w k :=
  le_principal_iff.mp (h.trans (iInf_le _ k))

private theorem freq_force {D : Filter I} {w : K → Set I} {P : I → Prop} :
    (∃ᶠ i in D ⊓ force w, P i) ↔
      ∀ s : Finset K, ∃ᶠ i in D, P i ∧ ∀ k ∈ s, i ∈ w k := by
  constructor
  · intro h s
    exact (h.and_eventually ((eventually_all_finset s).mpr
      fun k _ => force_mem inf_le_right k)).filter_mono inf_le_left
  · intro h hn
    obtain ⟨a, ha, b, hb, hab⟩ := mem_inf_iff.mp hn
    obtain ⟨s, hs⟩ := (mem_iInf_finite _).mp hb
    rw [iInf_principal_finset, mem_principal] at hs
    obtain ⟨i, ⟨hi, hk⟩, hi'⟩ := ((h s).and_eventually ha).exists
    have hi'' : i ∈ a ∩ b := ⟨hi', hs (mem_iInter₂.mpr hk)⟩
    rw [← hab] at hi''
    exact hi'' hi

/-! ## Single task from a reservoir -/

/-- Free-coordinate property for < 2^κ tests. -/
private def Pool (D : Filter I) (K : Type u) : Prop :=
  ∀ (J : Type u), #J < 2 ^ #K → ∀ P : J → I → Prop, (∀ j, ∃ᶠ i in D, P j i) →
    ∃ g : I → Finset K, ∀ j s, ∃ᶠ i in D, P j i ∧ g i = s

private def Task (p : Set (I × Finset K)) (f : Filter I) : Prop :=
  (∀ s, ∀ᶠ i in f, (i, s) ∈ p) →
    ∃ g : I → Finset K, (∀ᶠ i in f, (i, g i) ∈ p) ∧ ∀ k, ∀ᶠ i in f, k ∈ g i

private theorem prod_lt {c : Cardinal} {A B : Type u}
    (hc : ℵ₀ ≤ c) (ha : #A < c) (hb : #B < c) : #(A × B) < c := by
  rw [mk_prod, lift_id, lift_id]; exact mul_lt_of_lt hc ha hb

private theorem finset_lt {c : Cardinal} {A : Type u}
    (hc : ℵ₀ ≤ c) (ha : #A < c) : #(Finset A) < c := by
  cases finite_or_infinite A
  · let := Fintype.ofFinite A
    exact mk_lt_aleph0.trans_le hc
  · rwa [mk_finset_of_infinite]

/-- A diagonalization task. If each section `p_s` meets the current filter, use a
coordinate `g` such that any value of `g` occurs frequently on `p_s`. Adjoin the
constraints "`p_g`, and `g` contains k". A finite list for `k ∈ s` is compatible
since satisfied already when `g = s` on `p_s`. This gives the desired diagonalization
for all future refinements.
If some `p_s` is incompatible, the premise already fails for all future refinements. -/
private theorem Pool.step [Infinite K] {D : Filter I} (hu : Pool D K)
    (ha : #A < 2 ^ #K) (hist : A → Set I) (p : Set (I × Finset K)) :
    let d := D ⊓ force hist
    ∃ w : K → Set I, d.NeBot → (d ⊓ force w).NeBot ∧
      ∀ f, f ≤ d ⊓ force w → f.NeBot → Task p f := by
  intro d
  by_cases h : ∀ s, ∃ᶠ i in d, (i, s) ∈ p
  · have hk := cantor (#K)
    have hc := (aleph0_le_mk K).trans hk.le
    obtain ⟨g, hg⟩ := hu (Finset K × Finset A)
      (prod_lt hc (finset_lt hc hk) (finset_lt hc ha))
      (fun st i => (i, st.1) ∈ p ∧ ∀ a ∈ st.2, i ∈ hist a)
      (fun st => freq_force.mp (h st.1) st.2)
    let w k := {i | (i, g i) ∈ p ∧ k ∈ g i}
    refine ⟨w, fun _ => ⟨?_, fun f hf _ _ => ⟨g, ?_, ?_⟩⟩⟩
    · have hne : ∃ᶠ _ in d ⊓ force w, True := by
        refine freq_force.mpr fun s => freq_force.mpr fun t => ?_
        exact (hg (s, t) s).mono fun i ⟨⟨hp, ht⟩, hi⟩ =>
          ⟨⟨trivial, fun k hk => ⟨hi.symm ▸ hp, hi.symm ▸ hk⟩⟩, ht⟩
      simpa using frequently_iff_neBot.mp hne
    · exact (force_mem (hf.trans inf_le_right) (Classical.arbitrary K)).mono fun _ hi => hi.1
    · exact fun k => (force_mem (hf.trans inf_le_right) k).mono fun _ hi => hi.2
  · use fun _ => Set.univ
    have htop : force (fun _ : K => Set.univ (α := I)) = ⊤ := by simp [force]
    rw [htop, inf_top_eq]
    exact fun hn => ⟨hn, fun f hf hn' hp =>
      (h fun s => (hp s).frequently.filter_mono hf).elim⟩

private theorem Pool.extend [Infinite K] {D : Filter I} (hu : Pool D K)
    (hn : D.NeBot) (hi : #I ≤ #K) : ∃ V : UFrame I, V.f ≤ D ∧ V.Strong K := by
  let T := (2 ^ #K : Cardinal).ord.ToType
  have ht : #T = 2 ^ #K := mk_ord_toType _
  have hb : #(Set (I × Finset K)) ≤ #T := by
    rw [ht, mk_set]
    apply Cardinal.power_le_power_left two_ne_zero
    rw [mk_prod, lift_id, lift_id, mk_finset_of_infinite]
    exact mul_le_of_le (aleph0_le_mk K) hi le_rfl
  obtain ⟨e⟩ := (le_def _ _).mp hb
  obtain ⟨f, hf, hne, hall⟩ := thread D hn (fun t => Task (Function.invFun e t))
    (force (K := K)) (by
      intro t old
      have hsize : #(Iio t) < 2 ^ #K := by
        refine lt_of_lt_of_eq ?_ ht
        exact mk_Iio_lt t (by rw [ht]; exact (Ordinal.type_toType _).symm)
      have hk := cantor (#K)
      have hprod := prod_lt ((aleph0_le_mk K).trans hk.le) hsize hk
      have heq : (⨅ s, force (old s)) = force (fun p : Iio t × K => old p.1 p.2) :=
        iInf_prod' (fun s k => 𝓟 (old s k))
      rw [heq]
      exact hu.step hprod _ _)
  refine ⟨⟨Ultrafilter.of f⟩, (Ultrafilter.of_le f).trans hf, fun P hp => ?_⟩
  let p := {b : I × Finset K | P b.1 b.2}
  have hw := hall _ (Ultrafilter.of_le f) inferInstance (e p)
  rw [Function.leftInverse_invFun e.injective] at hw
  exact hw hp

/-! ## Maximal filter for independent cylinders -/

private def Independent (g : A → I → Finset K) (D : Filter I) : Prop :=
  ∀ (s : Finset A) (r : A → Finset K),
    ∃ᶠ i in D, ∀ a ∈ s, g a i = r a

private theorem Independent.neBot {g : A → I → Finset K} {D : Filter I}
    (h : Independent g D) : D.NeBot := by
  simpa using frequently_iff_neBot.mp (h ∅ (fun _ => ∅))

private theorem Independent.maximize {g : A → I → Finset K} {B : Filter I}
    (h : Independent g B) : ∃ D ≤ B, Minimal (Independent g) D := by
  refine zorn_le_nonempty₀ (α := (Filter I)ᵒᵈ) {D | Independent g D} ?_ B h
  change ∀ c : Set (Filter I), c ⊆ _ → IsChain (· ≥ ·) c →
    ∀ y ∈ c, ∃ d, Independent g d ∧ ∀ z ∈ c, d ≤ z
  intro c hc chain y hy
  have : Nonempty c := ⟨⟨y, hy⟩⟩
  refine ⟨⨅ z : c, z.val, fun s r hn => ?_, fun z hz => iInf_le Subtype.val ⟨z, hz⟩⟩
  obtain ⟨z, hz⟩ := (mem_iInf_of_directed chain.directedOn.directed_val _).mp hn
  exact hc z.2 s r hz

private theorem free_coord {g : A → I → Finset K} {D : Filter I}
    (h : Minimal (Independent g) D) {p : I → Prop} (hp : ∃ᶠ i in D, p i) :
    ∃ s : Finset A, ∀ a ∉ s, ∀ k, ∃ᶠ i in D, p i ∧ g a i = k := by
  classical
  have hfail : ¬ Independent g (D ⊓ 𝓟 {i | ¬p i}) := by
    intro hi
    exact hp (le_principal_iff.mp ((h.2 hi inf_le_left).trans inf_le_right))
  unfold Independent at hfail
  obtain ⟨s, hfail⟩ := not_forall.mp hfail
  obtain ⟨r, hfail⟩ := not_forall.mp hfail
  rw [frequently_inf_principal, not_frequently] at hfail
  refine ⟨s, fun a ha k => ?_⟩
  apply ((h.1 (insert a s) (Function.update r a k)).and_eventually hfail).mono
  rintro i ⟨hv, hf⟩
  constructor
  · by_contra hi
    refine hf ⟨hi, fun b hb => ?_⟩
    have ne : b ≠ a := by rintro rfl; exact ha hb
    simpa only [Function.update_of_ne ne] using hv b (Finset.mem_insert_of_mem hb)
  · simpa using hv a (Finset.mem_insert_self ..)

private theorem hasPool [Infinite K] {g : Set K → I → Finset K} {D : Filter I}
    (h : Minimal (Independent g) D) : Pool D K := by
  intro J hJ P hP
  choose s hs using fun j => free_coord h (hP j)
  have hc : ℵ₀ < 2 ^ #K := (aleph0_le_mk K).trans_lt (cantor _)
  have hcard : #(⋃ j, (s j : Set (Set K))) < 2 ^ #K :=
    mk_iUnion_le_sum_mk.trans_lt <|
      (sum_le_sum _ (fun _ => ℵ₀) fun _ => mk_lt_aleph0.le).trans_lt <|
        by rw [sum_const, lift_id, lift_id]; exact mul_lt_of_lt hc.le hJ hc
  have hne : (⋃ j, (s j : Set (Set K))) ≠ Set.univ := fun e => by
    rw [e, mk_univ, mk_set] at hcard
    exact lt_irrefl _ hcard
  obtain ⟨a, ha⟩ := not_forall.mp (show ¬ ∀ a, a ∈ ⋃ j, (s j : Set (Set K)) from
    fun he => hne (eq_univ_of_forall he))
  exact ⟨g a, fun j => hs j a (fun haj => ha <| mem_iUnion.mpr ⟨j, haj⟩)⟩

/-! ## Independent coordinates -/

open Classical in
private def key (a : Set K) (t : Finset K) := t.filter (· ∈ a)

private theorem separate (s : Finset (Set K)) :
    ∃ t : Finset K, ∀ a ∈ s, ∀ b ∈ s, key a t = key b t → a = b := by
  classical
  apply Eventually.exists (f := atTop)
  refine (eventually_all_finset _).mpr fun a _ => (eventually_all_finset _).mpr fun b _ => ?_
  by_cases h : a = b
  · exact Eventually.of_forall fun _ _ => h
  obtain ⟨x, hx⟩ := not_forall.mp (mt Set.ext h)
  filter_upwards [eventually_ge_atTop ({x} : Finset K)] with t ht e
  have hm : x ∈ key a t ↔ x ∈ key b t := by rw [e]
  have hxmem : x ∈ t := ht (Finset.mem_singleton_self _)
  simp only [key, Finset.mem_filter, hxmem, true_and] at hm
  exact (hx hm).elim

private abbrev Table (K : Type u) := Finset K × Finset (Finset K × Finset K)

open Classical in
private def coord (a : Set K) (v : Table K) : Finset K :=
  (v.2.filter (fun p => p.1 = key a v.1)).biUnion Prod.snd

-- A finite table over K can encode arbitrary data for finitely many subsets:
-- use a finite key domain distinguishing the subsets.
private theorem coords (U : UFrame I) :
    Independent (fun a (i : I × Table K) => coord a i.2) (comap Prod.fst U.f) := by
  classical
  intro s r
  obtain ⟨t, ht⟩ := separate s
  let u := s.image fun a => (key a t, r a)
  refine frequently_comap.mpr (Frequently.of_forall fun i =>
    ⟨(i, t, u), rfl, fun a ha => ?_⟩)
  change (u.filter (fun p => p.1 = key a t)).biUnion Prod.snd = _
  ext x
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hx⟩
    obtain ⟨hp, e⟩ := Finset.mem_filter.mp hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
    cases ht b hb a ha e
    exact hx
  · exact fun hx => ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩, rfl⟩, hx⟩

private theorem exists_strong_of_le [Infinite K] (U : UFrame I) (hi : #I ≤ #K) :
    ∃ J : Type u, ∃ V : UFrame J, Nonempty (V.Reindex U) ∧ V.Strong K := by
  have hsize : #(I × Table K) ≤ #K := by
    rw [Table, mk_prod, mk_prod, mk_finset_of_infinite,
      mk_finset_of_infinite, mk_prod, mk_finset_of_infinite]
    simp only [lift_id, mul_eq_self (aleph0_le_mk K)]
    exact mul_le_of_le (aleph0_le_mk K) hi le_rfl
  obtain ⟨D, hD, h⟩ := (coords (K := K) U).maximize
  obtain ⟨V, hV, hk⟩ := (hasPool h).extend h.1.neBot hsize
  exact ⟨_, V, ⟨⟨Prod.fst, tendsto_iff_comap.mpr (hV.trans hD)⟩⟩, hk⟩

/-- Refining an ultrafilter by reindexing, with arbitrary slow diagonalization
for the requested index type. -/
public theorem exists_reindex_strong (U : UFrame I) (K : Type u) :
    ∃ J : Type u, ∃ V : UFrame J, Nonempty (V.Reindex U) ∧ V.Strong K := by
  obtain ⟨J, V, hr, hs⟩ := exists_strong_of_le (K := I ⊕ K ⊕ ℕ)
    U (mk_le_of_injective Sum.inl_injective)
  exact ⟨J, V, hr, hs.mono ⟨_, Sum.inr_injective.comp Sum.inl_injective⟩⟩

end OAI.NumberTheory.Langlands.UFrame
