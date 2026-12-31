module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wand.Vessel
import OAI.NumberTheory.Langlands.LatticeModifications.SplitGate

/-!
# Single tensor identification

As `SplitGate`: flatten a product in the monoid of classes, so
one gate works uniformly. In `Vessel`, this gate will give a
bundle isomorphism from the tensor of the bundle using the worker pair
and the bundle using all other leaves, to the bundle for all leaves.
The **same** isomorphism will work (yield the full cut)
for all poses of both arrays.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wand.Bowl

variable {A : Badges} {b : Badge} (k : ℕ) (hb : b ∈ A)

lemma leaves_other {b' : Badge} (h : b' ≠ b) :
    (retain b k).bits b' = (⊤ : Reserve).bits b' := by
  ext i <;> simp [retain, Ne.symm h]

set_option backward.isDefEq.respectTransparency.types false in
lemma leaves_split (m : Micro) :
    Disjoint ((pair k).leaves m) (((retain b k).bits b).leaves m) ∧
    (pair k).leaves m ∪ ((retain b k).bits b).leaves m = ((⊤ : Reserve).bits b).leaves m := by
  constructor
  · rw [Finset.disjoint_left]; rintro (_ | j) <;>
      simp [TrimBits.leaves, retain, TrimBits.has]
    exact Eq.symm
  · ext (_ | j) <;> simp [TrimBits.leaves, retain, TrimBits.has]
    rw [eq_comm]; exact em _

include hb in
lemma prod_split {M : Type*} [CommMonoid M] (t : Badge → Micro)
    (f : (b' : Badge) → (t b').Leaf → M) :
    (∏ i ∈ (pair k).leaves (t b), f b i) *
    (∏ b' ∈ A, ∏ i ∈ ((retain b k).bits b').leaves (t b'), f b' i) =
    (∏ b' ∈ A, ∏ i ∈ ((⊤ : Reserve).bits b').leaves (t b'), f b' i) := by
  rw [← Finset.insert_erase hb, Finset.prod_insert (Finset.notMem_erase _ _),
    Finset.prod_insert (Finset.notMem_erase _ _), ← mul_assoc]
  obtain ⟨hd, he⟩ := leaves_split (b := b) k (t b)
  rw [← Finset.prod_union hd, he]
  congr 1
  refine Finset.prod_congr rfl fun b' h => ?_
  rw [leaves_other k (Finset.mem_erase.mp h).1]

open Take Lab

variable {K : LabelKit}

section static
variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
variable (R : RateAtlas K) (h : Chassis c)
variable (x : Badge → Chip) (r : MicroLens)

def pairing (d : Stream R h x) (b : Badge) :=
  d.W.tuck (d.piece b (r.micro b)) ((pair k).leaves (r.micro b))

include hb in
theorem install :
    ∃ e, ∀ d : Stream R h x,
      d.W.act e (d.W.mul (pairing k R h x r d b)
        (d.report A r (retain b k))) = d.report A r ⊤ := by
  apply (Weaver.pack_eq Stream.W (fun d => d.W.mul _ _) _).mp
  rw [Weaver.pack_mul]
  simp only [pairing, Stream.report, Weaver.pack_tuck]
  have inj : Set.InjOn (fun b => (b, r.zoom b)) (A : Set Badge) :=
    fun _ _ _ _ e => congrArg Prod.fst e
  simp only [Badges.withZoom, Finset.prod_image inj]
  exact prod_split k hb r.micro (fun b j =>
    Weaver.pack Stream.W (fun d : Stream R h x => d.piece b (r.micro b) j))

end static

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes} {S : FieldSetup F}
    {R : RateAtlas K}
variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable (D : Vox R p C) (x : Badge → Chip) (r : MicroLens)

/-- One gate works for both venues. -/
public theorem route :
    ∃ e,
      ∀ {l : S.Scope p} {y : ℕ → S.QuakeShape} {v : Venue l y}
        (s : Schedule S.clock) (X : v.Pose A.slots),
      D.weave.act e (D.weave.mul
        (D.chip (x b) (pair k)
          (X.songs s b (Finset.mem_image_of_mem _ hb) (r.micro b)) (s.score b))
        (D.panelCut x r.layer (retain b k) s X (A.withZoom r.zoom))) =
        D.panelCut x r.layer ⊤ s X (A.withZoom r.zoom) := by
  obtain ⟨e, he⟩ := install k hb R S.chassis x r
  refine ⟨e, ?_⟩
  intro l y v s X
  have slots : ∀ a ∈ A, a.slot ∈ A.slots := fun _ h => Finset.mem_image_of_mem _ h
  have hp : pairing k R S.chassis x r (audible D x s X) b =
      D.chip (x b) (pair k) (X.songs s b (slots _ hb) (r.micro b)) (s.score b) :=
    D.weave.tuck_congr _ _ _ (fun _ _ => dite_eq_left (slots _ hb))
  rw [← audible_report _ _ _ _ _ slots, ← audible_report _ _ _ _ _ slots, ← hp]
  exact he (audible D x s X)

end OAI.NumberTheory.Langlands.LatticeModifications.Wand.Bowl
