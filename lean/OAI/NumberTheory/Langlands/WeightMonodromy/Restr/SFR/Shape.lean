module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Grain
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Submod
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
Degree shape via submodularity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

variable {V A Y : Type} {C : Ac} [Abel C] {ι : Type}

theorem push_finset {X Y : C} (f : Mor X Y) (t : Finset ι) (U : ι → Sb X) :
    f.push (t.sup U) = t.sup (fun i => f.push (U i)) := by
  apply eq_of_forall_ge_iff
  intro S
  simp only [Mor.push_le_iff, Finset.sup_le_iff]

namespace Ground

variable [Fintype V] [Fintype ι]
  (B : Ground C V A Y)
  (H : ℝ) (o : V → ℝ)
  (v : ι → V) (w : ι → ℝ) (J : ι → Band Y) (t : ι → ℝ)

/--
Investment in floors a ≥ o, as viewed from o:
full reads to a plus the tests to a+t.
-/
private def invested (a : V → ℝ) : Sb (B.box H o) :=
  (Finset.univ.sup fun p => (B.read p H o (o p) (a p)).range) ⊔
  (Finset.univ.sup fun i =>
    (B.read (v i) H o (o (v i)) (a (v i) + t i)).push
      (B.grain (v i) H (w i) (J i) _ _))

variable [Measured C] [Fintype A]
  {B H v w J t}
  {s : V → Site A Y} {rd c : ℝ}
  (hb : B.Law s rd c) (hH : 0 ≤ H) (hw : 0 ≤ w)
  (hJ : ∀ i, (s (v i)).Fits (J i))

include hb hH hw hJ

omit hb hH hw hJ [Fintype V] [Measured C] in
private theorem by_coord {X : C} (p : ι → V) (R : ι → ℝ → Sb X)
    (m : ∀ i, Monotone (R i)) (a b : V → ℝ) :
    (Finset.univ.sup fun i => R i ((a ⊔ b) (p i))) =
      (Finset.univ.sup fun i => R i (a (p i))) ⊔ (Finset.univ.sup fun i => R i (b (p i))) := by
  simp only [Pi.sup_apply]
  have h i := (m i).map_sup (a (p i)) (b (p i))
  simp_rw [h]
  exact Finset.sup_sup

private theorem invested_sup (a b) :
    B.invested H o v w J t (a ⊔ b) =
      B.invested H o v w J t a ⊔ B.invested H o v w J t b := by
  let R p r := (B.read p H o (o p) r).range
  let T i r := (B.read (v i) H o (o (v i)) (r + t i)).push
      (B.grain (v i) H (w i) (J i) _ _)
  have hr p : Monotone (R p) := by
    intro x y h
    unfold R
    rw [← hb.sections.ch_read p hH le_rfl h le_rfl]
    exact Mor.range_seq_le ..
  have ht i : Monotone (T i) := by
    intro x y h
    have ht : x + t i ≤ y + t i := by gcongr
    unfold T
    rw [← hb.sections.ch_read (v i) hH le_rfl ht le_rfl, Mor.seq_push]
    exact Mor.push_mono _ ((hb.grain _ hH).isSub (hw i) (hJ i) le_rfl ht)

  exact (congrArg₂ (· ⊔ ·) (by_coord id R hr a b) (by_coord v T ht a b)).trans
    (sup_sup_sup_comm ..)

private theorem invested_len (ht : 0 ≤ t)
    {a} (ha : o ≤ a) (hd : 0 ≤ degree s a) :
    (len C).sb (B.invested H o v w J t a) =
      B.rank H a v w J t + H*(degree s o - degree s a) := by
  let f := B.raise H o a
  let S := B.invested H o v w J t a
  have hk : f.ker ≤ S := (hb.sections.vertical hH ha).le.trans le_sup_left
  have hp : f.push S = B.joint H a v w J t := by
    unfold f S invested joint
    rw [Mor.push_sup, ← hb.sections.vertical hH ha, Mor.push_ker, bot_sup_eq, push_finset]
    apply congrArg
    funext i
    rw [← Mor.seq_push, hb.sections.read_raise (v i) hH ha le_rfl,
      ← hb.sections.ch_read (v i) hH (ha (v i)) le_rfl le_rfl, Mor.seq_push,
      (hb.grain _ hH).upper (hw i) (hJ i) (ha _) (le_add_of_nonneg_right (ht i))]
  have ho := hd.trans (degree_anti (fun p => (hb.reg p).n_pos) ha)
  have hl := (len C).ker_add_rk f
  rw [Length.rk_epic _ (hb.sections.raise_epic hH ha), hb.sections.box hH, hb.sections.box hH,
    max_eq_left hd, max_eq_left ho] at hl
  rw [← (len C).sb_push_add f S, hp, inf_eq_right.mpr hk]
  unfold rank
  rw [mul_sub, ← hl, add_sub_cancel_right]


private theorem submod (ht : 0 ≤ t) (a b) (hd : 0 ≤ degree s (a ⊔ b)) :
    B.rank H (a ⊔ b) v w J t + B.rank H (a ⊓ b) v w J t ≤
      B.rank H a v w J t + B.rank H b v w J t := by
  let m := a ⊓ b
  let S := B.invested H m v w J t
  have join r s : S (r ⊔ s) = S r ⊔ S s := invested_sup m hb hH hw hJ r s
  have mono : Monotone S := fun r s h =>
    sup_eq_right.mp (by rw [← join, sup_eq_right.mpr h])
  have hlen {z} (hl : m ≤ z) (hu : z ≤ a ⊔ b) :
      (len C).sb (S z) = B.rank H z v w J t + H * (degree s m - degree s z) :=
    invested_len m hb hH hw hJ ht hl (hd.trans (degree_anti (fun p => (hb.reg p).n_pos) hu))
  have hm : m ≤ a ⊔ b := inf_le_left.trans le_sup_left
  have hs : S m ≤ S a ⊓ S b := le_inf (mono inf_le_left) (mono inf_le_right)
  have h := (len C).modular (S a) (S b)
  rw [← join, hlen hm le_rfl, hlen inf_le_left le_sup_left, hlen inf_le_right le_sup_right] at h
  have hi := (len C).sb_mono hs
  rw [hlen le_rfl hm] at hi
  linarith only [h, hi, congrArg (H * ·) (degree_sup_add_inf s a b)]


theorem Law.shape [Nontrivial V] (ht : 0 ≤ t) :
    ∃ R, Shape H R ∧ ∀ a, B.rank H a v w J t = R (degree s a) := by
  refine shape_of_submod (fun p => (hb.reg p).n_pos) H (fun a => B.rank H a v w J t)
    (fun a hd => ?_) (fun _ _ h => hb.translate hH h _ _ _ _ hw hJ ht)
    (submod hb hH hw hJ ht)
  exact ⟨(len C).sb_nonneg _, ((len C).sb_le _).trans (by rw [hb.sections.box hH, max_eq_left hd])⟩

end Ground
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
