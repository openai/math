module

public import OAI.NumberTheory.Langlands.LatticeModifications.BrocadeInvoice
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Tar
public import OAI.NumberTheory.Langlands.LatticeModifications.Pigment

/-!
# Aperture reserves along an ink palette
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Moray

open Wall
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {g : Rise l Unit} {κ : ℝ} {K : Set S.clock.Color}

open Supply

structure Room (g : Rise l Unit) (κ : ℝ) (K : Set S.clock.Color) (a : ℝ) : Prop where
  pos : 0 < κ
  ink (d) {c} : c ∈ K → ∀ y ∈ Set.Icc 0 a, g.Region κ (S.clock.ink d c) y

private lemma combine {x y : S.clock.Pigment → ℝ} {z w}
    (hx : g.Region κ x z) (hy : g.Region κ y w) :
    g.Region κ (x+y) (z+w) := by
  refine ⟨hx.1.add hy.1, add_nonneg hx.2.1 hy.2.1, ?_⟩
  rw [map_add, add_div, add_smul, add_sub_add_comm]
  exact hx.2.2.partialWidth.add_full hy.2.2

private lemma combine_many {ι : Type*} {x : ι → S.clock.Pigment → ℝ}
    {z : ι → ℝ} {s : Finset ι} (ne : s.Nonempty)
    (h : ∀ i ∈ s, g.Region κ (x i) (z i)) :
    g.Region κ (∑ i ∈ s, x i) (∑ i ∈ s, z i) := by
  classical
  induction ne using Finset.Nonempty.cons_induction with
  | singleton i => simpa using h i (by simp)
  | cons i t hi hn ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact combine (h i (by simp)) (ih fun j hj => h j (by simp [hj]))


lemma Room.of_le {a b : ℝ} (h : Room g κ K a) (l : b ≤ a) :
    Room g κ K b :=
  ⟨h.pos, fun d _ m y hy => h.ink d m y ⟨hy.1, hy.2.trans l⟩⟩

lemma Room.paint (s : Schedule S.clock) {f : Face} {a z : ℝ}
    (h : Room g κ K a) (c : ∀ i ∈ f, s.color i ∈ K)
    {x : f → ℝ} (hw : 0 < x) (hz : z ∈ Set.Icc 0 (a * ∑ i, x i)) :
    g.Region κ (s.paint f x) z := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, 0 < x j := by
    by_contra! hall
    exact hw.not_ge hall
  have ha : 0 ≤ a := by
    have hsum : 0 < ∑ i, x i := Finset.sum_pos' (fun i _ => hw.le i)
      ⟨j, Finset.mem_univ _, hj⟩
    exact nonneg_of_mul_nonneg_left (hz.1.trans hz.2) hsum
  let t : Finset f := Finset.univ.filter fun i => 0 < x i
  have vanish (i) (_ : i ∈ Finset.univ) (ni : i ∉ t) : x i = 0 :=
    le_antisymm (by simpa [t] using ni) (hw.le i)
  have region : g.Region κ (s.paint f x) (a * ∑ i, x i) := by
    unfold Schedule.paint
    rw [S.clock.tint_apply, mul_comm, ← Finset.sum_subset (Finset.subset_univ t) vanish,
      Finset.sum_mul, ← Finset.sum_subset (Finset.subset_univ t)]
    · refine combine_many ⟨j, by simpa [t]⟩ fun i hi => ?_
      have p : 0 < x i := (Finset.mem_filter.mp hi).2
      have hx := h.ink (s.side i) (c i i.property) a ⟨ha,le_rfl⟩
      refine ⟨hx.1.smul p, ?_⟩
      rw [map_smul]
      exact hx.2.smul p
    · intro i hi ni
      rw [vanish i hi ni, zero_smul]
  exact ⟨region.1, region.2.of_le h.pos hz.1 hz.2⟩


lemma Room.live (s : Schedule S.clock) {f : Face} {a z : ℚ}
    (h : Room g κ K a) (c : ∀ i ∈ f, s.color i ∈ K) (ne : f.Nonempty)
    {x} (live : XP.Live f a x z) :
    g.Region κ (s.paint f fun i => x i) z := by
  refine h.paint s c ⟨fun i => ?_, ?_⟩ ⟨by exact_mod_cast live.nonneg, ?_⟩
  · exact Rat.cast_nonneg.mpr (live.white.nonneg i)
  · obtain ⟨r,m⟩ : f.slots.Nonempty := ne.image _
    obtain ⟨k,p⟩ := live.white.positive _ m
    have hi : (r,k) ∈ f := by
      by_contra ni
      exact p.ne' (live.white.supports _ ni)
    intro hall
    exact (Rat.cast_pos (K := ℝ)).mpr p |>.not_ge (hall ⟨(r,k),hi⟩)
  · have le := live.le
    unfold XP.cap at le
    rw [← Finset.sum_attach] at le
    exact_mod_cast le


end OAI.NumberTheory.Langlands.LatticeModifications.Moray
