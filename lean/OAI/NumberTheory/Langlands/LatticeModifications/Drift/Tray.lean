module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drift
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Height

/-! # Collections of footprints -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Drift

open FieldSetup Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

structure Tray (l : S.Scope p) (B : Shape (l.roster Unit)) where
  ι : Type
  [fin : Fintype ι]
  root : ι → B.Coast
  foot : ι → l.geometry.Foot

attribute [instance] Tray.fin

variable {B : Shape (l.roster Unit)}

namespace Tray

variable (r : Tray l B)

def labels (y : B.Coast) : Set (l.setting Unit).D :=
  ⋃ i, ⋃ (_ : r.root i = y), print y (r.foot i)

def addr (i : r.ι) (g : Offset S.n F) :=
  l.geometry.shift (r.foot i).base g

structure Spaced (A : Finset B.Coast) (V : Set (Offset S.n F)) : Prop where
  mem (i) : r.root i ∈ A
  nhd : V ∈ nhds 1
  reads (i) : Reads (r.root i) (r.foot i)
  spaced :
    ∀ i, ∀ g ∈ (r.foot i).mask,
    ∀ j, ∀ h ∈ (r.foot j).mask, r.root i = r.root j →
    ∀ w : l.Window, w.1 ∈ V → w.2.1 ∈ stab (r.root i) →
      l.view (r.addr i g) w = r.addr j h → i = j ∧ g * w.1 = h
  disj {i j} : i ≠ j → r.root i = r.root j →
    Disjoint (print (r.root i) (r.foot i)) (print (r.root j) (r.foot j))

open MGL


def Roof (K : Set (FinGL S.n F)) (H : ℝ) : Prop :=
  ∀ y, ∀ lab ∈ r.labels y, lab () ∈ S.roof K H

def Has (y : B.Coast) (f : l.geometry.Foot) : Prop :=
  ∃ i, r.root i = y ∧ r.foot i = f

def loss (y : B.Coast) : ℝ :=
  letI := (l.setting Unit).action
  (l.setting Unit).plaques.μ (r.labels y)ᶜ

end Tray

open Filter MGL

/-- Boundedly many patches, optionally retaining a given marked
patch at each center. The width of the archimedean spacing
is not claimed quantitative. -/
def Covers (l : S.Scope p) : Prop :=
  ∃ δ > (0 : ℝ), ∀ (B : Shape (l.roster Unit)) (A : Finset B.Coast),
  ∃ N > (0 : ℕ), ∀ (mark : B.Coast → Option l.geometry.Foot),
  (∀ y ∈ A, ∀ f ∈ mark y, Reads y f) →
  ∃ K : Set (FinGL S.n F), IsCompact K ∧
  ∀ᶠ H in atTop, ∃ (r : Tray l B), ∃ V, r.Spaced A V ∧ Fintype.card r.ι ≤ N ∧
    r.Roof K H ∧
    ∀ y ∈ A, (∀ f ∈ mark y, r.Has y f) ∧ r.loss y ≤ H ^ (-δ)


private lemma plaques_sum {J D ι : Type} [Group J] [TopologicalSpace J]
    [MulAction Jᵐᵒᵖ D] (P : Plaques J D) {f : ι → Set D}
    (hf : ∀ i, f i ∈ P.large)
    (s : Finset ι) (hd : (s : Set ι).PairwiseDisjoint f) :
    P.μ (⋃ i ∈ s, f i) = ∑ i ∈ s, P.μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (P.add P.alg.empty_mem P.alg.empty_mem (by simp))
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi,
      P.add (hf i) (P.alg.biUnion_mem s (fun j _ => hf j)),
      ih (hd.subset (Finset.subset_insert ..))]
    rw [Set.disjoint_iUnion_right]
    intro j
    rw [Set.disjoint_iUnion_right]
    intro hj
    exact hd (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj hi).symm

namespace Tray

variable (r : Tray l B)

open Classical in
def fiber (y : B.Coast) : Finset r.ι := Finset.univ.filter (r.root · = y)

lemma mem_fiber (y : B.Coast) (i : r.ι) : i ∈ r.fiber y ↔ r.root i = y := by simp [fiber]

lemma labels_eq (y : B.Coast) :
    r.labels y = ⋃ i ∈ r.fiber y, print y (r.foot i) := by simp [labels,mem_fiber]

lemma print_subset (i : r.ι) : print (r.root i) (r.foot i) ⊆ r.labels (r.root i) :=
  fun _ hx => Set.mem_iUnion₂.mpr ⟨i,rfl,hx⟩


variable [HaveLocale]

lemma labels_small (y) :
    letI := (l.setting Unit).action
    r.labels y ∈ (l.setting Unit).plaques.small := by
  let := (l.setting Unit).action
  rw [labels_eq]
  exact (l.setting Unit).plaques.ring.biUnion_mem _ (fun _ _ => print_small ..)

lemma labels_large (y) :
    letI := (l.setting Unit).action
    r.labels y ∈ (l.setting Unit).plaques.large :=
  letI := (l.setting Unit).action
  (l.setting Unit).plaques.sub (r.labels_small y)

lemma fixed (y : B.Coast) :
    letI := (l.setting Unit).action
    Plaques.Fixed y.stab (r.labels y) := by
  let := (l.setting Unit).action
  intro k hk
  simp_rw [labels, Set.preimage_iUnion, print_fixed y _ k hk]

variable {r} {A : Finset B.Coast} {V : Set (Offset S.n F)}

lemma Spaced.area (h : r.Spaced A V) (y) :
    letI := (l.setting Unit).action
    (∑ i ∈ r.fiber y, (r.foot i).area) =
      (l.setting Unit).plaques.μ (r.labels y) / (l.roster Unit).Haar.real y.stab := by
  let := (l.setting Unit).action
  rw [eq_div_iff (stab_vol_pos y).ne', Finset.sum_mul, labels_eq,
    plaques_sum _ (fun _ => print_large ..)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    cases (r.mem_fiber ..).mp hi
    exact (print_mass _ (h.reads i)).symm
  · rintro i hi j hj n
    replace hi := (r.mem_fiber ..).mp hi
    replace hj := (r.mem_fiber ..).mp hj
    simpa [hi,hj] using h.disj n (hi.trans hj.symm)


lemma Spaced.area_sum (h : r.Spaced A V) :
    letI := (l.setting Unit).action
    (∑ i, (r.foot i).area) =
      ∑ y ∈ A, (l.setting Unit).plaques.μ (r.labels y) / (l.roster Unit).Haar.real y.stab := by
  let := (l.setting Unit).action
  classical
  calc
    _ = ∑ y ∈ A, ∑ i ∈ r.fiber y, (r.foot i).area :=
      (Finset.sum_fiberwise_of_maps_to (g := r.root) (fun i _ => h.mem i) _).symm
    _ = _ := Finset.sum_congr rfl (fun _ _ => h.area _)

variable (r)

lemma thaw_hit {C : Scene B l.field} (b : Basin (l.setting Unit) B)
    (hf : b.U ⊆ r.labels b.y)
    {x : C.Strings} {z s} (h : b.Hit x z s) :
    ∃ i, r.root i = b.y ∧
    ∃ w : l.Window, w.1 = 1 ∧ l.view (z ()) w ∈ (r.foot i).trace ∧
      Tags.String.LinkBox ((s • b.w) ())
        (l.field.shift _ w.2.1⁻¹ (x ())) (radio b.y) := by
  obtain ⟨j,e,near⟩ := h
  obtain ⟨i,eq,h⟩ := Set.mem_iUnion₂.mp (hf e)
  exact ⟨i,eq,thaw _ _ _ j h ⟨near.lat (),near.aux ()⟩⟩

end Tray
end Drift
end OAI.NumberTheory.Langlands.LatticeModifications

