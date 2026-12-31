module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Frame.Cost
import OAI.NumberTheory.Langlands.RankedMoments
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Clipping flags; essential ranges modulo negligible error
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

section

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Clip to [-r,r]. -/
def clip (r : ℝ) (F : Score2 L) : Score2 L :=
  (F ⊓ Score2.constant r) ⊔ Score2.constant (-r)

lemma clip_range {r : ℝ} (hr : 0 ≤ r) (F : Score2 L) : (clip r F).InRange (-r) r :=
  ⟨le_sup_right, sup_le inf_le_right (Score.constant_mono (neg_le_self hr))⟩

lemma dist_clip_le (F : Score2 L) {r : ℝ} {G : Score2 L} (hg : G.InRange (-r) r) :
    dist F (clip r F) ≤ dist F G := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  have rc := (rf.inf ((F.pairGrid G).realizes_constant r)).sup
    ((F.pairGrid G).realizes_constant (-r))
  change (F.pairGrid G).Realizes (clip r F).toScore _ at rc
  rw [Score2.dist_eq, rf.d2 rc, Score2.dist_eq, rf.d2 rg]
  apply Real.sqrt_le_sqrt
  apply integral_mono_ae
    ((rf.memLp F.l2).sub (rc.memLp (clip r F).l2)).integrable_sq
    ((rf.memLp F.l2).sub (rg.memLp G.l2)).integrable_sq
  filter_upwards [(rg.inRange_iff (-r) r).mp hg] with x hx
  obtain ⟨h₁, h₂⟩ := hx
  apply sq_le_sq.mpr
  simp only [Pi.sub_apply]
  rw [abs_le]
  have hp := abs_nonneg (x.1 - x.2)
  have hn := neg_abs_le (x.1 - x.2)
  have hl := le_abs_self (x.1 - x.2)
  rcases le_total x.1 r with h|h
  · rw [min_eq_left h]
    rcases le_total (-r) x.1 with h'|h'
    · rw [max_eq_left h', sub_self]; exact ⟨neg_nonpos.mpr hp, hp⟩
    · rw [max_eq_right h']; constructor <;> linarith
  · rw [min_eq_right h, max_eq_left (h₁.trans h₂)]
    constructor <;> linarith

lemma dist_zero_le_abs {F : Score2 L} {r : ℝ} (h : F.InRange (-r) r)
    (hk : rk (⊤ : L) ≤ 1) : dist F 0 ≤ |r| := by
  apply (sq_le_sq₀ dist_nonneg (abs_nonneg r)).mp
  rw [Score2.dist_eq, Score2.toScore_zero, Score.d2_zero_sq, Score.pair_self_eq_integral]
  calc
    _ ≤ ∫ _x, |r|^2 ∂F.law := by
      apply integral_mono_ae F.l2 (integrable_const _)
      filter_upwards [Score.ae_mem_iff.mpr h] with x hx
      rw [sq_le_sq, abs_abs]
      exact (abs_le.mpr hx).trans (le_abs_self r)
    _ = rk (⊤ : L) * |r|^2 := by simp
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) hk

lemma inRange_add {F G : Score2 L} {a b c d : ℝ}
    (hf : F.InRange a b) (hg : G.InRange c d) : (F + G).InRange (a + c) (b + d) := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  apply ((rf.add rg).inRange_iff _ _).mpr
  filter_upwards [(rf.inRange_iff _ _).mp hf, (rg.inRange_iff _ _).mp hg]
    with _ h₁ h₂
  exact ⟨add_le_add h₁.1 h₂.1, add_le_add h₁.2 h₂.2⟩

lemma inRange_scale {F : Score2 L} {a b t : ℝ} (hf : F.InRange a b) (ht : 0 ≤ t) :
    (F.scale t).InRange (t*a) (t*b) := by
  apply ((F.realizes.scale ht).inRange_iff _ _).mpr
  filter_upwards [(F.realizes.inRange_iff _ _).mp hf] with _ h
  exact ⟨mul_le_mul_of_nonneg_left h.1 ht, mul_le_mul_of_nonneg_left h.2 ht⟩

end

lemma Scale.Admissible.active {K : Sky} {s : Scale} {X : Shape K}
    (h : s.Admissible X) : X.Active :=
  ⟨h.2.1, (half_pos s.c_pos).trans_le h.2.2.1⟩

lemma Scale.Activated.range {s : Scale} {g : Geo} {r : ℝ} {A : Alphabet}
    {y : g.F.board.Flag A} (h : s.Activated g r y) (hf : g.F.Sound) : y.InRange (-r) r := by
  obtain ⟨hr, X, u, ha, rfl, _⟩ := h
  have h₁ := hf.range_resp ha.active u
  have h₂ : (Score2.constant (-r) : g.F.board.Flag A).InRange (-r) (-r) := ⟨le_rfl, le_rfl⟩
  simpa [Surface.out, two_mul] using inRange_add (inRange_scale h₁
    (show 0 ≤ 2*r by positivity)) h₂

namespace Frame

open Analysis.Langlands

variable {I : Type} {U : UFrame I} {s : Frame U}
variable {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  {F G : ∀ i, Score2 (L i)} {r t : I → ℝ}

namespace Soft

lemma tame (h : s.Soft r F) (hr : Moderate s.M (U.cls r)) : s.Tame F :=
  ⟨_, hr, h⟩

lemma mono (h : s.Soft r F) (le : U.cls r ≤ U.cls t) : s.Soft t F := by
  obtain ⟨G, hg, h'⟩ := h
  refine ⟨G, ?_, h'⟩
  ultra [le, hg] with i h₁ h₂
  exact ⟨(Score.constant_mono (neg_le_neg h₁)).trans h₂.1, h₂.2.trans (Score.constant_mono h₁)⟩

lemma close (h : s.Soft r F) (hg : s.Close F G) : s.Soft r G := by
  obtain ⟨F', hf, h⟩ := h
  exact ⟨F', hf, hg.symm.trans h⟩

lemma of_inRange (h : ∀ᶠ i in U.f, (F i).InRange (-(r i)) (r i)) : s.Soft r F :=
  ⟨F, h, Close.rfl⟩

lemma close_clip (h : s.Soft r F) : s.Close F (fun i => clip (r i) (F i)) := by
  obtain ⟨G, hg, h⟩ := h
  exact Close.of_dist_le (show s.Close F G from h) (hg.mono fun _ hi => dist_clip_le _ hi)

end Soft

lemma enlarge_pos (hr : Moderate s.M (U.cls r)) :
    ∃ t, (∀ i, 0 < t i) ∧ Moderate s.M (U.cls t) ∧ U.cls r ≤ U.cls t := by
  refine ⟨fun i => |r i| + 1, fun _ => by positivity, ?_, ?_⟩
  · rw [show U.cls (fun i => |r i| + 1) = |U.cls r| + 1 by ultra with i; rfl]
    exact hr.abs.add moderate_one
  · ultra with i
    exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)

namespace Tame

lemma sized_of_rank (h : s.Tame F) (hk : ∀ i, rk (⊤ : L i) ≤ 1) : s.Sized F := by
  obtain ⟨r, hr, G, hg, h⟩ := h
  suffices hs : s.Sized G from hs.close (show s.Close F G from h).symm
  apply Sized.of_le hr.abs
  ultra [hg] with i hi
  exact dist_zero_le_abs hi (hk i)

lemma close (h : s.Tame F) (hg : s.Close F G) : s.Tame G := by
  obtain ⟨_, hr, h⟩ := h
  exact (h.close hg).tame hr

lemma sized {R : I → Rack} {A : I → Alphabet} {x : ∀ i, (R i).Flag (A i)}
    (h : s.Tame x) : s.Sized x :=
  h.sized_of_rank fun i => (R i).rk_le_one _

lemma obtain_pos (h : s.Tame F) : ∃ r, (∀ i, 0 < r i) ∧ Moderate s.M (U.cls r) ∧ s.Soft r F := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨_, hp, ht, ht'⟩ := enlarge_pos hr
  exact ⟨_, hp, ht, h.mono ht'⟩

end Tame

variable {g : I → Geo} {A : I → Alphabet} {y : ∀ i, (g i).F.board.Flag (A i)}
  {F : ∀ i, (g i).Addr → (g i).S.Flag (A i)}

lemma Activated.pos (h : s.Activated g r y) : 0 < U.cls r := by
  unfold Activated at h
  ultra [h] with i hi
  exact hi.1

lemma Activated.soft (h : s.Activated g r y) (hf : ∀ᶠ i in U.f, (g i).F.Sound) : s.Soft r y :=
  Soft.of_inRange ((h.and hf).mono fun _ h => h.1.range h.2)

lemma Activated.grounded (h : s.Activated g r y) (hr : Moderate s.M (U.cls r)) :
    s.Grounded g y := ⟨_, hr, h⟩

lemma Uniform.obtain_pos (h : s.Uniform F) :
    ∃ r, (∀ i, 0 < r i) ∧ Moderate s.M (U.cls r) ∧ ∀ a : (∀ i, (g i).Addr),
        s.Soft r (fun i => F i (a i)) := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨_, hp, ht, ht'⟩ := enlarge_pos hr
  exact ⟨_, hp, ht, fun a => (h a).mono ht'⟩

lemma Uniform.tame (h : s.Uniform F) (a : ∀ i, (g i).Addr) :
    s.Tame (fun i => F i (a i)) := by
  obtain ⟨_, hr, h⟩ := h
  exact (h a).tame hr

end Frame

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
