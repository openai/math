module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Surface
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Rank
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
Trim to fewer tracked sites.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

namespace Trim

variable {C : Ac} {V W A Y : Type} (i : V ↪ W)

def floor (a : V → ℝ) : W → ℝ := Function.extend i a 0

@[simp] theorem on_image (a) (v) : floor i a (i v) = a v :=
  i.injective.extend_apply _ _ _

theorem outside {w} (h : w ∉ Set.range i) (a) : floor i a w = 0 :=
  Function.extend_apply' _ _ _ h

theorem mono {a b} (le : a ≤ b) : floor i a ≤ floor i b := by
  intro w
  by_cases h : w ∈ Set.range i
  · obtain ⟨v,rfl⟩ := h; simpa using le v
  · rw [outside i h, outside i h]

theorem nonneg {a} (ha : 0 ≤ a) : 0 ≤ floor i a := by
  intro w
  by_cases h : w ∈ Set.range i
  · obtain ⟨v,rfl⟩ := h; simpa using ha v
  · simp [outside i h]

abbrev cut (F : Surface C W A Y) : Surface C V A Y where
  sl v := F.sl (i v)
  box H a := F.box H (floor i a)
  raise H a b := F.raise H (floor i a) (floor i b)
  shift a := F.shift (floor i a)
  read v H a := F.read (i v) H (floor i a)
  jets v := F.jets (i v)

variable [Abel C] [Measured C] (F : Surface C W A Y)

theorem rank (H a) {ι : Type} [Fintype ι] (v : ι → V) (w J t) :
    (cut i F).rank H a v w J t = F.rank H (floor i a) (i ∘ v) w J t := by
  rw [Surface.rank_eq, Surface.rank_eq]
  simp only [Surface.test, Function.comp_apply, cut]
  refine congrArg _ (Finset.sup_congr rfl fun j _ => ?_)
  rw [on_image]

variable [Fintype W] [Fintype V]

theorem rank_le (H a w J t) :
    (cut i F).rank H a id (fun _ => w) (fun _ => J) t ≤
      F.rank H (floor i a) id (fun _ => w) (fun _ => J) (floor i t) := by
  rw [rank, Surface.rank_eq, Surface.rank_eq]
  refine (len C).sb_mono (Finset.sup_le fun v _ => ?_)
  rw [← on_image i t v]
  exact (Finset.le_sup
    (f := fun z => (F.test H (floor i a) z w J (floor i t z)).range)
    (Finset.mem_univ (i v)))

variable (s : W → Site A Y)

theorem total_floor (a) : total s (floor i a) = total (s ∘ i) a := by
  unfold total
  refine (Fintype.sum_of_injective _ i.injective _ _ ?_ ?_).symm
  · intro w h; rw [outside i h, mul_zero]
  · simp

theorem degree_floor (a) : degree s (floor i a) = degree (s ∘ i) a := by
  rw [degree, degree, total_floor]

variable [Fintype A] {F s}

private theorem sections (h : F.toSections.Law s) :
    (cut i F).toSections.Law (s ∘ i) := by
  refine ⟨fun v => h.sl (i v), ?_, fun _ => h.action _, fun _ => h.crt _,
    fun hH _ => h.raise_self hH _,
    fun hH _ _ _ ab bc => h.raise_trans hH (mono i ab) (mono i bc),
    fun hx _ _ ab => h.raise_shift hx (mono i ab),
    fun hH _ _ ab => h.raise_epic hH (mono i ab), ?_, ?_, ?_, ?_⟩
  · intro H hH a
    rw [← degree_floor]
    exact h.box hH _
  · intro H hH a b ab
    dsimp only [cut]
    rw [h.vertical hH (mono i ab)]
    apply le_antisymm
    · refine Finset.sup_le fun w _ => ?_
      by_cases hw : w ∈ Set.range i
      · obtain ⟨v,rfl⟩ := hw
        rw [on_image, on_image]
        exact Finset.le_sup
          (f := fun u => (F.read (i u) H (floor i a) (a u) (b u)).range) (Finset.mem_univ v)
      · rw [outside i hw, outside i hw]
        have z : aid ((F.sl w).slab H 0 0) = 0 := ((h.sl w).slab hH).zero le_rfl
        rw [← Mor.aid_seq (F.read ..), z, Mor.zero_seq, Mor.range_zero]
        exact bot_le
    · refine Finset.sup_le fun v _ => ?_
      rw [← on_image i a v, ← on_image i b v]
      exact Finset.le_sup
        (f := fun w => (F.read w H (floor i a) (floor i a w) (floor i b w)).range)
        (Finset.mem_univ (i v))
  · intro v H hH a l t l' t' hl ht ha
    exact h.ch_read (i v) hH hl ht (by rwa [on_image])
  · intro v H hH a b ab l hl t
    exact h.read_raise (i v) hH (mono i ab) (by rwa [on_image]) t
  · intro v H K x hx a l hl t
    exact h.read_shift (i v) hx (by rwa [on_image]) t

public theorem surface {rd c} (h : F.Law s rd c) :
    ∃ F' : Surface C V A Y, F'.Law (s ∘ i) rd c := by
  refine ⟨cut i F, sections i h.sections, fun v => h.jets (i v), ?_, ?_⟩
  · intro H hH ι _ v w J t hw hj ht
    obtain ⟨r, hr, eq⟩ := h.rank_degree hH (i ∘ v) w J t hw hj ht
    exact ⟨r, hr, fun a => by rw [rank, eq, degree_floor]⟩
  · intro H hH a hd t ht w hw J S M hj
    have e := h.rank_bound hH (a := floor i a) (by rwa [degree_floor]) (nonneg i ht) hw hj
    rw [degree_floor, total_floor] at e
    exact ⟨(rank_le ..).trans e.1, (rank_le ..).trans e.2⟩

end Trim
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
