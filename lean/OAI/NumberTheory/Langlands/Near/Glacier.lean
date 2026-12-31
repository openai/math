module

public import OAI.NumberTheory.Langlands.Near.Summit
public import OAI.NumberTheory.Langlands.Near.Ice

/-!
# FF-valued samples and finite levels
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open ArithmeticGeometry.Langlands

open FF

variable [Theory] {p : ℕ} [Fact p.Prime] (I : Region) [I.IsBounded]

abbrev FieldRow (p : ℕ) [Fact p.Prime] (I : Region) [I.IsBounded] (H : Type) :=
  Column (Snow p) H (Glass p I)

variable {H : Type}

/-- A Teich column. -/
def block : (Snow p × H → Snow p) →*₀ FieldRow p I H where
  toFun x := Row.of (fun t => ice I (x t)) fun _ => ice_le _ _
  map_one' := Row.ext fun _ => map_one (ice I)
  map_zero' := Row.ext fun _ => map_zero (ice I)
  map_mul' x y := Row.ext fun t => map_mul (ice I) (x t) (y t)

@[simp]
lemma block_apply (x : Snow p × H → Snow p) (t : Snow p × H) :
    block I x t = ice I (x t) := rfl

lemma block_le (x : Snow p × H → Snow p) : ‖block I x‖ ≤ 1 :=
  Row.bound zero_le_one fun _ => ice_le _ _

variable (p H)

/-- The FF variable (root index n). -/
def ridge (n : ℕ) : FieldRow p I H := block I (fun t => chill n t.1)

@[simp]
lemma ridge_apply (n : ℕ) (t : Snow p × H) :
    ridge p I H n t = ice I (chill n t.1) := rfl

lemma ridge_le (n : ℕ) : ‖ridge p I H n‖ ≤ 1 := block_le _ _

/-- Fractional algebra. -/
def shelf : Subalgebra (Glass p I) (FieldRow p I H) :=
  (Algebra.adjoin _ (Set.range (ridge p I H))).topologicalClosure

lemma closed_shelf : IsClosed (shelf p I H : Set (FieldRow p I H)) :=
  Subalgebra.isClosed_topologicalClosure _

lemma ridge_shelf (n : ℕ) : ridge p I H n ∈ shelf p I H :=
  Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin ⟨n,rfl⟩)

variable {p I H}

lemma shelf_le {A : Subalgebra (Glass p I) (FieldRow p I H)}
    (c : IsClosed (A : Set (FieldRow p I H))) (h : ∀ n, ridge p I H n ∈ A) :
    shelf p I H ≤ A :=
  closure_minimal (Algebra.adjoin_le (by rintro _ ⟨n,rfl⟩; exact h n)) c

variable (I) [Group H] [TopologicalSpace H] (S : Samples (summitBase p) H)

def glacier : Subalgebra (Glass p I) (FieldRow p I H) :=
  (Algebra.adjoin _ (block I '' {x | ∃ U, Wintry S U x})).topologicalClosure

def slab (U : Levels H) : Subalgebra (Glass p I) (FieldRow p I H) :=
  (Algebra.adjoin _ (block I '' {x | Wintry S U x})).topologicalClosure

lemma closed_glacier : IsClosed (glacier I S : Set (FieldRow p I H)) :=
  Subalgebra.isClosed_topologicalClosure _

lemma closed_slab (U : Levels H) : IsClosed (slab I S U : Set (FieldRow p I H)) :=
  Subalgebra.isClosed_topologicalClosure _

variable {S} {U : Levels H}

lemma block_glacier {x} (h : Wintry S U x) : block I x ∈ glacier I S :=
  Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin ⟨_,⟨U,h⟩,rfl⟩)

lemma block_slab {x} (h : Wintry S U x) : block I x ∈ slab I S U :=
  Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin ⟨_,h,rfl⟩)

variable {I}

lemma glacier_le {A : Subalgebra (Glass p I) (FieldRow p I H)}
    (c : IsClosed (A : Set (FieldRow p I H)))
    (h : ∀ U x, Wintry S U x → block I x ∈ A) :
    glacier I S ≤ A :=
  closure_minimal (Algebra.adjoin_le (by rintro _ ⟨x,⟨U,hx⟩,rfl⟩; exact h U x hx)) c

lemma slab_le {A : Subalgebra (Glass p I) (FieldRow p I H)}
    (c : IsClosed (A : Set (FieldRow p I H))) (h : ∀ x, Wintry S U x → block I x ∈ A) :
    slab I S U ≤ A :=
  closure_minimal (Algebra.adjoin_le (by rintro _ ⟨x,hx,rfl⟩; exact h x hx)) c

lemma slab_linear {Z : Submodule (Glass p I) (FieldRow p I H)}
    (c : IsClosed (Z : Set (FieldRow p I H))) (h : ∀ x, Wintry S U x → block I x ∈ Z) :
    (slab I S U).toSubmodule ≤ Z := by
  refine closure_minimal ?_ c
  change (Algebra.adjoin _ _).toSubmodule ≤ Z
  rw [Algebra.adjoin_eq_span]
  let s := block I '' {x | Wintry S U x}
  have ht {f} (hf : f ∈ Submonoid.closure s) : f ∈ s := by
    induction hf using Submonoid.closure_induction with
    | mem _ h => exact h
    | one => exact ⟨1,flurry_const 1,map_one _⟩
    | mul _ _ _ _ h k =>
      obtain ⟨x,hx,rfl⟩ := h
      obtain ⟨y,hy,rfl⟩ := k
      exact ⟨_,Flurry.mul hx hy,map_mul ..⟩
  refine Submodule.span_le.mpr fun f hf => ?_
  obtain ⟨x,hx,rfl⟩ := ht hf
  exact h _ hx

variable (I S)

lemma slab_anti : Antitone (slab I S) := fun _ _ e =>
  slab_le (closed_slab ..) fun _ h => block_slab _ (wintry_anti _ e h)

lemma slab_glacier (U : Levels H) : slab I S U ≤ glacier I S :=
  slab_le (closed_glacier ..) fun _ => block_glacier _

lemma shelf_slab (U : Levels H) : shelf p I H ≤ slab I S U :=
  shelf_le (closed_slab ..) fun n => block_slab I ((wintry_var S U).shift n)

lemma shelf_glacier : shelf p I H ≤ glacier I S :=
  (shelf_slab I S Classical.ofNonempty).trans (slab_glacier ..)

variable {I S}

lemma glacier_deck {f} (hf : f ∈ glacier I S) (k : H) :
    deck k f ∈ glacier I S :=
  glacier_le (A := (glacier I S).comap (deck k))
    ((closed_glacier ..).preimage (continuous_deck k))
    (fun _ _ h => block_glacier _ (wintry_deck _ h k)) hf

lemma slab_deck {f} (hf : f ∈ slab I S U) (k : H) :
    deck k f ∈ slab I S U :=
  slab_le (A := (slab I S U).comap (deck k))
    ((closed_slab ..).preimage (continuous_deck k))
    (fun _ h => block_slab _ (wintry_deck _ h k)) hf

lemma level_slab {f} (hf : f ∈ slab I S U) : Level U f := fun k hk =>
  slab_le (A := (deck k).equalizer (.id _ _))
    (isClosed_eq (continuous_deck k) continuous_id)
    (fun _ h => Row.ext fun t => congrArg (ice I) (wintry_level _ h k hk t.1 t.2)) hf

omit [TopologicalSpace H] in
lemma deck_shelf {f} (hf : f ∈ shelf p I H) (k : H) : deck k f = f :=
  shelf_le (A := (deck k).equalizer (.id _ _))
    (isClosed_eq (continuous_deck k) continuous_id)
    (fun _ => show deck k _ = _ from rfl) hf

lemma approximate_slab {f} (hf : f ∈ glacier I S) {ε : ℝ} (e : 0 < ε) :
    ∃ U, ∃ g ∈ slab I S U, ‖f-g‖ < ε := by
  let A := iSup (slab I S)
  have m : f ∈ closure (A : Set (FieldRow p I H)) :=
    glacier_le A.isClosed_topologicalClosure
      (fun U _ h => A.le_topologicalClosure (le_iSup (slab I S) U (block_slab I h))) hf
  unfold A at m
  rw [Subalgebra.coe_iSup_of_directed (slab_anti ..).directed_le] at m
  obtain ⟨g,mg,d⟩ := Metric.mem_closure_iff.mp m ε e
  obtain ⟨U,h⟩ := Set.mem_iUnion.mp mg
  exact ⟨U,g,h,by rwa [← dist_eq_norm]⟩

lemma tiny_deck {f} (hf : f ∈ glacier I S) {ε : ℝ} (e : 0 < ε) :
    ∃ U : Levels H, ∀ k ∈ U, ‖deck k f - f‖ ≤ ε := by
  obtain ⟨U,g,mg,d⟩ := approximate_slab hf e
  refine ⟨U,fun k hk => NA.sub_trans_le ?_ ((norm_sub_rev ..).trans_le d.le)⟩
  simpa only [map_sub,level_slab mg k hk] using (norm_deck k (f-g)).trans_le d.le

variable (I) [IsTopologicalGroup H] [CompactSpace H]

/-- Glacier descent: invariant scalar samples and trace-one at all levels. -/
structure Safe (S : Samples (summitBase p) H) : Prop where
  fixed {f} : f ∈ glacier I S → (∀ k, deck k f = f) → f ∈ shelf p I H
  trace (U : Levels H) :
    ∃ f ∈ glacier I S, ‖f‖ ≤ 2 ∧ Level U f ∧ ∑ i, deck (rep U i) f = 1

end OAI.NumberTheory.Langlands.Near
