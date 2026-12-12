module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CommonPeriods.Affine
import OAI.NumberTheory.Transcendence.Groups.Affine.Descent
import OAI.NumberTheory.Transcendence.Groups.Affine.Dimension

/-! # Stable closed sets; density and dimension

General ConstructibleMaps lemmas, independent of systems:

* In GL, affine space etc., closed sets defined over ℚ are stable.
* Stability of testing density of sets in stable families, by using
  the finite rational polynomial tests and characterizing density by
  testing membership on simultaneous nonvanishing points.
* Thus stability of dimension, by testing density under projections.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.BlockSystems

open ConstructibleMaps Groups Matrix Set

variable {ι κ : Type} [Rel ι] [Discrete ι] [Finite ι]
variable {n : Type} [Rel n] [Discrete n] [DecidableEq n] [Fintype n]

variable {X : Type} [Preaffine X]

omit [Finite ι] in
lemma stable_closed [Rel X] [ZFiniteType X] [HasSigma X] [RationalFrame X]
    {f : X → ι → ℂ} (hf : ZInducing f) (he : EquivariantOver ℚ f) (hs : Stable f)
    {S : Set X} (hc : ZClosed S) (hd : DefinedOver ℚ S) :
    Stable S := by
  obtain ⟨p,hp⟩ := hf.finite_equations_zClosureOver he S
  rw [subset_antisymm subset_zClosureOver (zClosureOver_minimal (Subset.refl _) hc hd), hp]
  constructor
  intro L x hx
  let := plain p
  have h : Sync L (fun k => ∀ i : p, MvPolynomial.aeval (f (x k)) i.val = 0) := by
    refine sync_forall (sync_pi ?_)
    intro i
    ac_sync
  exact h.equiv fun _ => Subtype.forall

lemma stable_closed_pi {S : Set (ι → ℂ)} (hc : ZClosed S) (hd : DefinedOver ℚ S) :
    Stable S :=
  stable_closed zInducing_id equivariantOver_id (stable _) hc hd

lemma stable_closed_gl {S : Set (GL n ℂ)} (hc : ZClosed S) (hd : DefinedOver ℚ S) :
    Stable S :=
  stable_closed zInducing_glEntries equivariantOver_glEntries (stable _) hc hd

lemma dense_iff_of_tests [Finite κ] (hi : ZIrreducible (univ : Set X))
    {tests : κ → X → Prop} (hc : ∀ k, ZClosed {x | tests k x})
    {S : Set X} (h : ∀ x y, (∀ k, tests k x ↔ tests k y) → x ∈ S → y ∈ S) :
    zClosure S = univ ↔ ∃ x ∈ S, ∀ k, tests k x → ∀ y, tests k y := by
  let Bad := {k | ¬∀ x, tests k x}
  let Z := ⋃ k : Bad, {x | tests k.val x}
  have cz : ZClosed Z := zClosed_iUnion fun _ => hc _
  have proper : ¬univ ⊆ Z := by
    intro h
    obtain ⟨k, hk⟩ := hi.subset_iUnion (fun k : Bad => hc _) h
    exact k.property fun x => hk (mem_univ x)
  have pass {x} (hx : x ∉ Z) (k : κ) (h : tests k x) : ∀ y, tests k y := by
    by_contra hk
    exact hx (mem_iUnion.mpr ⟨⟨k,hk⟩,h⟩)
  constructor
  · intro hd
    have : ¬S ⊆ Z := fun h => proper (hd ▸ zClosure_minimal h cz)
    obtain ⟨x,hx,hz⟩ := not_subset.mp this
    exact ⟨x,hx,pass hz⟩
  · rintro ⟨x,hx,hp⟩
    refine eq_univ_of_univ_subset ((hi.subset_union zClosed_zClosure cz ?_).resolve_right proper)
    intro y _
    by_cases hy : y ∈ Z
    · exact .inr hy
    · exact .inl (subset_zClosure (h x y (fun k => ⟨fun t => hp k t y, fun t => pass hy k t x⟩) hx))

variable [Rel κ] [Discrete κ] [Finite κ]

lemma stable_dense {S : (κ → ℂ) → Set (ι → ℂ)} (hs : Stable S) :
    Stable (fun t => zClosure (S t) = univ) := by
  let C (a : κ ⊕ ι → ℂ) := (fun i => a (.inr i)) ∈ S (fun k => a (.inl k))
  obtain ⟨p,hp⟩ := Stable.finite_tests (f := C) (by unfold C; ac_sync)
  let test (t : κ → ℂ) (k : p) (x : ι → ℂ) :=
    MvPolynomial.aeval (Sum.elim t x) k.val = 0
  have he (t) : zClosure (S t) = univ ↔
      ∃ x ∈ S t, ∀ k, test t k x → ∀ y, test t k y := by
    apply dense_iff_of_tests zIrreducible_univ_pi_complex
    · intro k
      exact ((regular_const.sumElim regular_id).mv_aeval _).zClosed_eq_zero
    · intro x y e
      exact (hp (Sum.elim t x) (Sum.elim t y) (fun k hk => e ⟨k,hk⟩)).mp
  let := plain p
  have : Stable test := by
    constructor
    intro L t ht
    apply sync_pi
    intro k
    unfold test
    ac_sync
  simp_rw [he]
  ac_sync

variable [Rel X] [Full X] [ZFiniteType X]

lemma stable_dim {f : X → ι → ℂ} (hf : ZInducing f) (hsf : Stable f)
    {S : (κ → ℂ) → Set X} (hs : Stable S) :
    Stable (fun t => zdim (S t)) := by
  have cut (d : ℕ) : Stable (fun t => d ≤ zdim (S t)) := by
    have hd (e : Fin d → ι) :
        Stable (fun t => zClosure ((fun x j => f x (e j)) '' S t) = univ) :=
      stable_dense (by ac_sync)
    by_cases h0 : d = 0
    · simp only [h0, Nat.zero_le]
      ac_sync
    have he (t) : d ≤ zdim (S t) ↔
        ∃ e : Fin d → ι, zClosure ((fun x j => f x (e j)) '' S t) = univ := by
      refine Iff.trans ?_ hf.exists_projection_iff.symm
      rcases (S t).eq_empty_or_nonempty with h|h
      · simp [h, h0]
      · exact (and_iff_right h).symm
    simp_rw [he]
    exact ⟨fun L _ ht => sync_exists (sync_pi (fun e => ((hd e).sync L).ap ht))⟩
  constructor
  intro L t ht
  apply discrete_iff.mpr
  let d := zdim (S (t none))
  apply Filter.Eventually.mono ((((cut d).sync L).ap ht).flat.and
    ((((cut (d+1)).sync L).ap ht).flat))
  rintro i ⟨ha,hb⟩
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun h => Nat.lt_irrefl d (hb.mp h)))
    (ha.mpr le_rfl)

end OAI.NumberTheory.Transcendence.PeriodRelations.BlockSystems
