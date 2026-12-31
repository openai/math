module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drift.Ceiling
public import OAI.NumberTheory.Langlands.LatticeModifications.Drift.Clear
import OAI.NumberTheory.Langlands.Plaque.MarkFinite

/-! # A palette with an optional marked footprint -/

noncomputable section

open Set Topology Filter MeasureTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Drift
open FieldSetup Wall Plaque MGL

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {B : Shape (l.roster Unit)}

variable [HaveLocale] (y : B.Coast)

lemma sticky_closure (a : l.geometry.Foot) : Sticky y (closure (tube y a)) := by
  let := l.action; have ok := l.geometry_OK
  let m : Jordan l.geometry.ν := ⟨closure a.mask, ⟨⟨isClosed_closure.measurableSet,
    measure_mono_null frontier_closure_subset a.mask.isJordan.null⟩,
    by simpa using a.mask.isJordan.compact⟩⟩
  unfold tube
  rw [ok.closure_tube (stab_isCO y)]
  exact ok.stable_tube (stab_isCO y) ⟨a.base,m⟩

lemma closed_eq (a : l.geometry.Foot) (h : IsCompact (a.mask : Set (Offset S.n F))) :
    closure (tube y a) = tube y a := by
  let := l.action; have ok := l.geometry_OK
  unfold tube
  rw [ok.closure_tube (stab_isCO y), h.isClosed.closure_eq]
  rfl

public structure Stack {N : ℕ} (K) (δ H : ℝ)
    (sheet : Option (Fin N) → l.geometry.Foot) : Prop where
  read (i) : Reads y (sheet i)
  disj : Pairwise (fun i j =>
    Disjoint (closure (tube y (sheet i))) (closure (tube y (sheet j))))
  sub (i) : tube y (sheet i) ⊆ S.roof K H
  loss : l.geometry.μ.real (⋃ i, tube y (sheet i))ᶜ ≤ H ^ (-δ)

lemma stack_loss {N : ℕ} {p : ℝ} {T}
    (sheet : Option (Fin N) → l.geometry.Foot)
    (h : l.geometry.μ.real Tᶜ ≤ p / 2)
    (b : l.geometry.μ.real ((T \ closure (tube y (sheet none))) \
        ⋃ i, tube y (sheet (some i))) < p / 2) :
    l.geometry.μ.real (⋃ i, tube y (sheet i))ᶜ ≤ p := by
  let := l.action; have ok := l.geometry_OK; let := ok.prob
  let W := tube y (sheet none)
  have z : l.geometry.μ.real (frontier W) = 0 :=
    (congrArg ENNReal.toReal (ok.small_tube (stab_isCO y) (sheet none)).null).trans
      ENNReal.toReal_zero
  have sub : (⋃ i, tube y (sheet i))ᶜ ⊆ Tᶜ ∪ frontier W ∪
      ((T \ closure W) \ ⋃ i, tube y (sheet (some i))) := by
    intro x hx
    have n i (e : x ∈ tube y (sheet i)) : False := hx (mem_iUnion.mpr ⟨i,e⟩)
    by_cases t : x ∈ T
    · by_cases w : x ∈ closure W
      · exact .inl (.inr ⟨w,fun e => n none (interior_subset e)⟩)
      · exact .inr ⟨⟨t,w⟩, fun e => by obtain ⟨i,ei⟩ := mem_iUnion.mp e; exact n _ ei⟩
    · exact .inl (.inl t)
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    ((add_le_add ((measureReal_union_le _ _).trans (add_le_add h z.le)) b.le).trans ?_))
  linarith

omit [HaveLocale] in
lemma force_mark (mark : Option l.geometry.Foot) (hr : ∀ a ∈ mark, Reads y a) :
    ∃ a, Reads y a ∧ ∀ b ∈ mark, a = b := by
  cases mark with
  | none =>
    let := l.action
    obtain ⟨d⟩ := (inferInstance : Nonempty (AutoSpace S.n F))
    refine ⟨⟨d,⊥⟩,?_,by simp⟩
    rintro z ⟨hz,_⟩
    change z.1 ∈ closure ∅ at hz
    simp at hz
  | some a => exact ⟨a,hr _ rfl,by simp⟩

public lemma patchwork [ReductionTheory] {δ} (laws : S.RoofLaws) (c : Canopy l δ) :
    ∃ N, ∀ (mark : Option l.geometry.Foot), (∀ a ∈ mark, Reads y a) →
      ∃ K, IsCompact K ∧ ∀ᶠ H in atTop, ∃ sheet : Option (Fin N) → _,
        Stack y K δ H sheet ∧ ∀ a ∈ mark, sheet none = a := by
  let := l.action; have ok := l.geometry_OK
  obtain ⟨N,pal⟩ := ok.palette (ok.finiteClasses (fun _ _ => rfl)) (stab_isCO y)
  refine ⟨N,fun mark hr => ?_⟩
  obtain ⟨a,read,marked⟩ := force_mark y mark hr
  obtain ⟨K,k,c⟩ := c _ y
  obtain ⟨L,m,H₀,h₀,home⟩ := laws.covers (ok.small_tube (stab_isCO y) a).compact
  refine ⟨_,k.union m,?_⟩
  filter_upwards [c,eventually_ge_atTop H₀] with H canopy hH
  obtain ⟨T,t,roof,h⟩ := canopy
  have pos : 0 < H := lt_of_lt_of_le zero_lt_one (h₀.trans hH)
  obtain ⟨u,w,d,b⟩ := pal (Geo.Stable.sdiff t (sticky_closure y a))
    (show 0 < H ^ (-δ) / 2 by positivity)
  have r i := closed_eq y (u i) (w i).1
  have dis i : Disjoint (closure (tube y (u i))) (closure (tube y a)) := by
    rw [r]; exact disjoint_left.mpr fun _ hx => ((w i).2.2 hx).2
  let sheet : Option (Fin N) → l.geometry.Foot := fun i => i.elim a u
  refine ⟨sheet,⟨?_,?_,?_,stack_loss y sheet h b⟩,marked⟩
  · rintro (_|i)
    · exact read
    · exact (w i).2.1
  · rintro (_|i) (_|j) n
    · exact (n rfl).elim
    · exact (dis j).symm
    · exact dis i
    · change Disjoint (closure (tube y (u i))) (closure (tube y (u j)))
      rw [r,r]
      exact d (ne_of_apply_ne _ n)
  · rintro (_|i)
    · exact subset_closure.trans (home.trans (S.roof_mono subset_union_right hH))
    · exact (w i).2.2.trans (sdiff_subset.trans (roof.trans (S.roof_mono subset_union_left le_rfl)))

end OAI.NumberTheory.Langlands.LatticeModifications.Drift
