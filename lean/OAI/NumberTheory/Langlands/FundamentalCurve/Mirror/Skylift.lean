module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Pivot.PivotOps
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Grade
public import OAI.NumberTheory.Langlands.GradeRank
public import OAI.NumberTheory.Langlands.Split.SplitLength

/-! A grading-and-pivot transit calculus. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Spindle Filter Topology
open scoped Ac

set_option autoImplicit false

variable {I : Type} {U : UFrame I}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
variable {D : Ac.{0}} [Abel D] [Tensor D] [Measured D]
variable {h : Hub U C D}
variable {κ : I → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)]

variable (h κ) in
structure Skylift (X : I → C) (A : D) where
  via : I → C
  gr i : Grading (X i) (via i) (κ i)
  p : Pivot h via A

namespace Skylift

variable {X Y Z : I → C} {A B E : D}
variable (s : Skylift h κ X A) (t : Skylift h κ Y B)

def land (u : ∀ i, Sb (X i)) : Sb A := s.p.cut fun i => (s.gr i).grSub (u i)

lemma land_top : s.land (fun _ => ⊤) = ⊤ := by simp [land,Pivot.cut_top]
lemma land_bot : s.land (fun _ => ⊥) = ⊥ := by simp [land,Pivot.cut_bot]

lemma cost (u) : Tendsto (fun i => rk (u i)) U.f (𝓝 (rk (s.land u))) :=
  (s.p.rk_cut (fun i => (s.gr i).grSub (u i))).congr (fun i => (s.gr i).len_grSub (len C) _)

include s in
lemma cost_top : Tendsto (fun i => len C (X i)) U.f (𝓝 (len D A)) := by
  simpa only [land_top, Sb.rk_top] using s.cost (fun _ => ⊤)

/-- Compatible family before and after. -/
def Goes (f : ∀ i, Mor (X i) (Y i)) (g : Mor A B) :=
  ∃ m, (∀ i, (s.gr i).Maps (t.gr i) (f i) (m i)) ∧ s.p.map t.p m = g

lemma goes_aid : s.Goes s (fun _ => aid _) (aid _) :=
  ⟨_, fun i => (s.gr i).maps_aid, s.p.map_aid⟩

lemma goes_zero : s.Goes t (fun _ => 0) 0 :=
  ⟨_, fun i => (s.gr i).maps_zero _, s.p.map_zero _⟩

lemma pivot_mono (p : Pivot h X A) {u v} (h : ∀ i, u i ≤ v i) : p.cut u ≤ p.cut v := by
  rw [← inf_eq_left, ←Pivot.cut_inf]
  simp [h]

lemma pivot_sends (p : Pivot h X A) (q : Pivot h Y B) {m : ∀ i, Mor (X i) (Y i)} {u v}
    (h : ∀ i, (m i).Sends (u i) (v i)) :
    (p.map q m).Sends (p.cut u) (q.cut v) := by
  change p.cut u ≤ (p.map q m).pull (q.cut v)
  rw [← Pivot.cut_pull]
  exact pivot_mono p h


section
variable {s t} {f : ∀ i, Mor (X i) (Y i)} {g : Mor A B}

lemma Goes.unique (h : s.Goes t f g) {g'} (j : s.Goes t f g') : g = g' := by
  rcases h with ⟨m,h,rfl⟩; rcases j with ⟨m',j,rfl⟩
  rw [show m = m' from funext (fun i => (h i).unique (j i))]

lemma Goes.seq {w : Skylift h κ Z E} {f' : ∀ i, Mor (Y i) (Z i)} {g' : Mor B E}
    (a : s.Goes t f g) (b : t.Goes w f' g') :
    s.Goes w (fun i => f i ≫ₐ f' i) (g ≫ₐ g') := by
  rcases a with ⟨m,a,rfl⟩; rcases b with ⟨n,b,rfl⟩
  exact ⟨_, fun i => (a i).seq (b i), (s.p.map_seq ..).symm⟩

lemma Goes.add {f' : ∀ i, Mor (X i) (Y i)} {g'}
    (a : s.Goes t f g) (b : s.Goes t f' g') :
    s.Goes t (fun i => f i + f' i) (g + g') := by
  rcases a with ⟨m,a,rfl⟩; rcases b with ⟨n,b,rfl⟩
  exact ⟨_, fun i => (a i).add (b i), s.p.map_add ..⟩

lemma Goes.sends (a : s.Goes t f g) {u v} (h : ∀ i, (f i).Sends (u i) (v i)) :
    g.Sends (s.land u) (t.land v) := by
  rcases a with ⟨_,a,rfl⟩
  exact pivot_sends _ _ fun i => (a i).sends (h i)

end


variable {Λ : Type} (r : ∀ i, κ i → Λ)

/-- Label projections. -/
def split : Split A Λ where
  proj j := s.p.map s.p fun i => (s.gr i).split.proj (r i ⁻¹' j)
  proj_univ := by simp only [Set.preimage_univ, Split.proj_univ, Pivot.map_aid]
  proj_empty := by simp only [Set.preimage_empty, Split.proj_empty, Pivot.map_zero]
  proj_seq _ _ := by simp only [Pivot.map_seq,Split.proj_seq,Set.preimage_inter]
  proj_add_compl _ := by
    simp only [← Pivot.map_add, Set.preimage_compl, Split.proj_add_compl, Pivot.map_aid]

lemma part (j) : (s.split r).part j = s.p.cut fun i => (s.gr i).split.part (r i ⁻¹' j) :=
  (s.p.cut_range s.p _).symm

lemma stable (u) : (s.split r).Stable (s.land u) :=
  fun _ => pivot_sends _ _ fun i => (s.gr i).stable_grSub _ _

lemma Goes.blockwise {s : Skylift h κ X A} {t : Skylift h κ Y B} {f : ∀ i, Mor (X i) (Y i)} {g}
    (a : s.Goes t f g) :
    g.Blockwise (s.split r) (t.split r) := by
  rcases a with ⟨_,a,rfl⟩
  intro j
  change s.p.map _ _ ≫ₐ s.p.map _ _ = s.p.map _ _ ≫ₐ t.p.map _ _
  rw [Pivot.map_seq,Pivot.map_seq]
  congr 1
  exact funext fun i => (a i).blockwise _

abbrev col (c : Col) : Skylift h κ (fun i => c.eval (X i)) (c.eval A) :=
  ⟨_,fun i => c.grade (s.gr i),s.p.col c⟩



lemma proj_maps (c : Col) (i) (j) :
    ((s.col c).gr i).Maps (s.gr i) ((c.pack _).proj j) ((c.pack _).proj j) :=
  fun k _ _ h => (c.cut_grade _ k _ _).mp h j

lemma goes_proj (c : Col) (j) :
    (s.col c).Goes s (fun _ => (c.pack _).proj j) ((c.pack _).proj j) :=
  ⟨_,fun i => s.proj_maps c i j,s.p.map_col_proj ..⟩

lemma goes_col (c : Col) {f} {g}
    (h : ∀ j, s.Goes t (fun i => f i ≫ₐ (c.pack _).proj j) (g ≫ₐ (c.pack _).proj j)) :
    s.Goes (t.col c) f g := by
  choose m hm eq using h
  refine ⟨fun i => (c.pack _).lift (fun j => m j i), ?_,?_⟩
  · intro i k x y hxy
    apply (c.cut_grade _ k _ _).mpr
    intro j
    rw [← Mor.seq_apply, ← Mor.seq_apply, Pack.lift_proj]
    exact hm j i k hxy
  · apply (c.pack _).ext_in
    intro j
    rw [← eq j]
    change s.p.map (t.p.col c) _ ≫ₐ _ = _
    rw [← t.p.map_col_proj, Pivot.map_seq]
    simp only [Pack.lift_proj]

variable {J : Type} [Fintype J]

abbrev list (J : Type) [Fintype J] := s.col (Col.num J)

lemma goes_row (j : J) :
    (s.list J).Goes s (fun _ => (Col.copies _ _).proj j) ((Col.copies _ _).proj j) :=
  s.goes_proj _ _


lemma goes_rows {f} {g}
    (h : ∀ j : J, s.Goes t (fun i => f i ≫ₐ (Col.copies _ _).proj j) (g ≫ₐ (Col.copies _ _).proj j)) :
    s.Goes (t.list J) f g := by
  refine s.goes_col _ _ ?_
  rintro j; obtain ⟨k,rfl⟩ := (Col.positions J).surjective j
  exact h k

lemma goes_lift {f : ∀ i, J → Mor (X i) (Y i)} {g} (h : ∀ j, s.Goes t (fun i => f i j) (g j)) :
    s.Goes (t.list J) (fun i => (Col.copies _ _).lift (f i)) ((Col.copies _ _).lift g) :=
  s.goes_rows t (by simp only [Pack.lift_proj]; exact h)

end Skylift

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
