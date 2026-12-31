module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Notebook
import OAI.CategoryTheory.Langlands.ReductionTail

/-!
# Absorbing a smaller occupancy
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open CategoryTheory.Langlands

open Filter Topology
open scoped Ac

section

private lemma gap_eq_rank {C : Ac} [Abel C] [Measured C] {X Y Z : C}
    (f : Mor X Y) (g : Mor Y Z) :
    gap f.range g.ker = (len C).rk (f ≫ₐ g) := by
  rw [← g.pull_bot, ← Mor.gap_gc, ← f.push_top, ← Mor.seq_push,
    Mor.push_top, gap_eq, sup_bot_eq, Sb.rk_bot, sub_zero]
  rfl

universe u

lemma gap_limit [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C]
    [Measured C] [LengthComplete C] {A : FB C} (S T : Sb (gen C A)) :
    Tendsto (fun d => gap (genRed d S) (genRed d T) / d) atTop (𝓝 (gap S T)) := by
  obtain ⟨Z, g, e, epi, hg⟩ := gen_lift_epic T.proj_epic
  have h : ((gen C).map g).ker = T := by
    rw [← e.hom_monic.ker_seq, hg, Sb.ker_proj]
  obtain ⟨B, f, mono, hf⟩ := Classical.ofNonempty (α := CutLift S)
  rw [← h, ← hf]
  simpa [genRed_range mono, genRed_ker epi, gap_eq_rank] using tendsto_gen_rank (f ≫ₐ g)
end

namespace Notebook
variable {I : Type} {X : I → Type} {E : Type*} {U : UFrame I}
variable [GenericKit.{0}] {C : E → Ac.{0}}
  [∀ e, Abel (C e)] [∀ e, TauDepth (C e)] [∀ e, Measured (C e)] [∀ e, LengthComplete (C e)]
variable {N : Notebook C X}
variable {s t : Gauge U → Ticket X} {K L : N.Pages} {r p : ℝ}

lemma arrays_mono {s t : Ticket X} (h : s ≤ t) :
    N.arrays U s ≤ N.arrays U t := by
  rintro a ⟨n,k,hk⟩
  exact ⟨n,k,hk.mono fun _ hi => ⟨fun x hx => h n (hi.1 x hx),hi.2⟩⟩

lemma Covers.mono (k : N.Covers t K) (le : K ≤ L) : N.Covers t L :=
  fun g a ha ε he => (k g a ha ε he).mono fun i hi e => le_trans
    (div_le_div_of_nonneg_right (gap_anti_right (genRed_mono _ (le i e)) _) (N.scale_pos g i).le)
    (hi e)

def clip (N : Notebook C X) (g h : Gauge U) (a : Picks X) (i e) :=
  if le : g.w i ≤ h.w i then (up _ le).pull (N.bid a i e (h.w i))
  else (up _ (le_of_not_ge le)).push (N.bid a i e (h.w i))

lemma clip_long {g : Gauge U} {a : Picks X} {c : ℝ} (hc : 1 ≤ c) (i e) :
    N.clip g (g.long hc) a i e = N.stub a g hc i e :=
  dite_eq_left (show g.w i ≤ (g.long hc).w i from le_mul_of_one_le_right (g.pos i).le hc)

lemma Covers.clip (k : N.Covers t K) (g h : Gauge U) {a : Picks X}
    (ha : a ∈ N.arrays U (t h)) {c : ℝ} (hc : 0 < c)
    (bound : ∀ᶠ i in U.f, h.w i ≤ g.w i * c) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in U.f, ∀ e,
      gap (N.clip g h a i e) (genRed _ (K i e)) ≤ ε * N.scale g i := by
  filter_upwards [k _ _ ha _ (div_pos he hc), bound] with i ok hi e
  refine le_trans (le_trans ?_ ((div_le_iff₀ (N.scale_pos _ _)).mp (ok e))) ?_
  · unfold Notebook.clip
    split
    · next le => rw [← genRed_up _ le]; exact Mor.gap_pull ..
    · rw [Mor.gap_gc, genRed_up]
  · unfold scale
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hi (N.unit_pos i).le) (div_pos he hc).le)
    field_simp
    exact le_rfl

lemma Occupied.gap_small (k : N.Occupied s K r) (l : N.Covers t L)
    (h : s ≤ t) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in U.f, ∀ e, gap (K i e) (L i e) / N.unit i ≤ ε := by
  have win (g : Gauge U) : ∀ᶠ i in U.f, ∀ e,
      gap (genRed (g.w i) (K i e)) (genRed (g.w i) (L i e)) / N.scale g i ≤ ε := by
    obtain ⟨c, hc, a, ha, ok⟩ := k.attains g _ (half_pos he)
    have cp := zero_lt_one.trans_le hc
    filter_upwards [ok, l.clip g (g.long hc) (arrays_mono (h _) ha) cp
      (Eventually.of_forall fun _ => le_rfl) _ (half_pos he)] with i hk hl e
    rw [div_le_iff₀ (N.scale_pos g i)]
    refine (gap_triangle _ (N.stub a g hc i e) _).trans ?_
    rw [← add_halves ε, add_mul]
    refine add_le_add ((gap_le_rdist ..).trans ?_) ?_
    · rw [rdist_comm]
      exact (div_le_iff₀ (N.scale_pos g i)).mp (hk e)
    · rw [← clip_long]; exact hl e
  have all : ∀ᶠ i in U.f, ∀ d ≥ (1:ℝ), ∀ e,
      gap (genRed d (K i e)) (genRed d (L i e)) / (d * N.unit i) ≤ ε := by
    rw [U.eventually_forall]
    intro d
    let g : Gauge U := {
      w i := max (d i) 1
      pos i := zero_lt_one.trans_le (le_max_right ..)
      thick := ⟨1, zero_lt_one, Eventually.of_forall fun _ => le_max_right ..⟩
    }
    exact (win g).mono fun i ok hd => by rw [← max_eq_left hd]; exact ok
  filter_upwards [all] with i ok e
  refine le_of_tendsto ((gap_limit _ _).div_const _) ?_
  exact (eventually_ge_atTop 1).mono fun d hd => by simpa [div_div] using ok d hd e

lemma Occupied.absorb (k : N.Occupied s K r) (l : N.Occupied t L p) (h : s ≤ t) :
    N.Occupied t (K ⊔ L) p where
  covers := l.covers.mono le_sup_right
  size ε he := by
    filter_upwards [k.gap_small l.covers h _ (half_pos he), l.size _ (half_pos he)] with i hk hl e
    have nn := div_nonneg (gap_nonneg (K i e) (L i e)) (N.unit_pos i).le
    specialize hk e
    rw [gap_eq, sub_div] at hk nn
    change |rk (K i e ⊔ L i e) / N.unit i - p| ≤ ε
    rw [abs_le]
    have := abs_le.mp (hl e)
    constructor <;> linarith
  attains g ε he := by
    obtain ⟨c,hc,a,ha,ok⟩ := l.attains g _ (half_pos he)
    refine ⟨c,hc,a,ha,?_⟩
    filter_upwards [ok, k.gap_small l.covers h _ (half_pos he)] with i ok hk e
    rw [div_le_iff₀ (N.scale_pos g i)]
    refine (rdist_triangle _ (genRed (g.w i) (L i e)) _).trans ?_
    rw [← add_halves ε, add_mul]
    refine add_le_add ((div_le_iff₀ (N.scale_pos g i)).mp (ok e)) ?_
    have mon : L i e ≤ (K ⊔ L : N.Pages) i e := le_sup_right
    rw [rdist_of_le (genRed_mono _ mon), rk_genRed, rk_genRed, max_eq_left (g.pos i).le, ← mul_sub]
    specialize hk e
    rw [gap_eq, div_le_iff₀ (N.unit_pos i)] at hk
    unfold scale
    rw [mul_left_comm (ε/2)]
    exact mul_le_mul_of_nonneg_left hk (g.pos i).le

end Notebook
end OAI.NumberTheory.Langlands.LatticeModifications.Stack
