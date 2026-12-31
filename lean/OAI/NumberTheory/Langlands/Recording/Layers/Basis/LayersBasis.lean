module

public import OAI.NumberTheory.Langlands.Recording.Layers
public import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.Recording.Layers.LayersBasic
import OAI.NumberTheory.Langlands.BiproConcrete

/-!
# Witnessing a grading by split coordinates

Validity follows by triangularity, and graded cuts in these coordinates
are just leading terms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Layers

open scoped Ac

variable {C : Ac} [Abel C] {X : C} {L : Type} [Finite L] [LinearOrder L]

/-- Split coordinates compatible with the grading. -/
structure Basis (P : Layers X L) where
  iso : IsoA X (bipro P.obj)
  diag (l : L) : P.inc l ≫ₐ iso.hom ≫ₐ bipro.proj _ l = P.read l
  tri {l k : L} : l < k → P.inc l ≫ₐ iso.hom ≫ₐ bipro.proj _ k = 0
  epic (l : L) : (P.read l).Epic

namespace Basis

variable {P : Layers X L} (e : P.Basis)

def row (l : L) : Mor X (P.obj l) :=
  e.iso.hom ≫ₐ bipro.proj _ l

lemma row_self (l : L) (x : El (P.source l)) :
    e.row l (P.inc l x) = P.read l x := by
  simpa [row] using congrArg (fun f : Mor _ _ => f.act x) (e.diag l)

lemma row_of_lt {l k : L} (h : l < k) (x : El (P.source l)) :
    e.row k (P.inc l x) = 0 := by
  simpa [row] using congrArg (fun f : Mor _ _ => f.act x) (e.tri h)

lemma mem_span {s : Set L} (hs : IsLowerSet s) (x : El X) :
    x ∈ P.span s ↔ ∀ l ∉ s, e.row l x = 0 := by
  constructor
  · intro hx k hk
    have : P.span s ≤ (e.row k).ker := (P.span_le ..).mpr fun i hi => by
      rintro _ ⟨y, rfl⟩
      exact e.row_of_lt (lt_of_not_ge fun h => hk (hs h hi)) y
    exact this hx
  · -- Induction over an upper bound on support
    have zero (y : El X) (hy : ∀ l, e.row l y = 0) : y ∈ P.span s := by
      have : y = 0 := e.iso.hom_monic (bipro.el_ext fun l => by simpa [row] using hy l)
      exact this ▸ (P.span s).zero_mem
    suffices ∀ k ∈ s, ∀ y : El X, (∀ l, k < l → e.row l y = 0) → y ∈ P.span s by
      intro hx
      rcases s.eq_empty_or_nonempty with rfl | h
      · exact zero x (fun _ => hx _ (by simp))
      · exact this _ (wellFounded_gt.min_mem _ h) x fun l hl =>
          hx l fun hl' => wellFounded_gt.not_lt_min _ hl' hl
    intro k
    induction k using WellFoundedLT.induction with
    | ind k ih =>
      intro hk y hy
      obtain ⟨z, hz⟩ := e.epic k (e.row k y)
      have hz' := (e.row_self k z).trans hz
      have zero_ge (l) (h : k ≤ l) : e.row l (y - P.inc k z) = 0 := by
        rcases h.eq_or_lt with rfl | h
        · simp [hz']
        · simp [hy l h, e.row_of_lt h]
      have hx : y - P.inc k z ∈ P.span s := by
        by_cases h : (Set.Iio k).Nonempty
        · have hj := wellFounded_gt.min_mem _ h
          exact ih _ hj (hs (le_of_lt hj) hk) _ fun l hl =>
            zero_ge l (le_of_not_gt fun h' => wellFounded_gt.not_lt_min (Set.Iio k) h' hl)
        · exact zero _ fun l => zero_ge l (le_of_not_gt fun h' => h ⟨l, h'⟩)
      exact sub_add_cancel y (P.inc k z) ▸ (P.span s).add_mem hx
        ((P.span_le ..).mp le_rfl k hk ⟨z, rfl⟩)

lemma mem_earlier (l) (x : El X) :
    x ∈ P.span (Set.Iio l) ↔ ∀ k, l ≤ k → e.row k x = 0 := by
  simp [e.mem_span (show IsLowerSet (Set.Iio l) from fun _ _ h h' => lt_of_le_of_lt h h')]

include e in
lemma valid : P.Valid where
  top := by
    ext x
    simp [e.mem_span (show IsLowerSet (Set.univ : Set L) from fun _ _ _ _ => trivial)]
  epic := e.epic
  kernel l := by
    ext x
    change P.inc l x ∈ P.span (Set.Iio l) ↔ _
    rw [e.mem_earlier]
    constructor
    · intro h; rw [Mor.mem_ker, ← e.row_self]; exact h l le_rfl
    · intro h k hk
      rcases hk.eq_or_lt with rfl | h'
      · exact (e.row_self ..).trans h
      · exact e.row_of_lt h' x

lemma mem_cut (l : L) (S : Sb X) (y : El (P.obj l)) :
    y ∈ P.cut l S ↔ ∃ x ∈ S, e.row l x = y ∧ ∀ k, l < k → e.row k x = 0 := by
  constructor
  · rintro ⟨z, ⟨x, hx, w, hw, eq⟩, rfl⟩
    replace hw := (e.mem_earlier ..).mp hw
    refine ⟨x, hx, ?_, fun k hk => ?_⟩
    · rw [← e.row_self, ← eq, Mor.map_add, hw _ le_rfl, add_zero]
    · have := e.row_of_lt hk z
      rwa [← eq, Mor.map_add, hw _ hk.le, add_zero] at this
  · rintro ⟨x, hx, rfl, hx'⟩
    obtain ⟨z, hz⟩ := e.epic l (e.row l x)
    refine ⟨z, ⟨x, hx, P.inc l z - x, (e.mem_earlier ..).mpr (fun k hk => ?_), add_sub_cancel ..⟩, hz⟩
    rcases hk.eq_or_lt with rfl | hk
    · rw [Mor.map_sub, e.row_self, hz, sub_self]
    · rw [Mor.map_sub, e.row_of_lt hk, hx' _ hk, sub_self]

end Basis

end OAI.NumberTheory.Langlands.Recording.Layers
