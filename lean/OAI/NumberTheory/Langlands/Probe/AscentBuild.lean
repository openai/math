module

public import OAI.NumberTheory.Langlands.Probe.AscentAPI
public import OAI.NumberTheory.Langlands.IsCharge
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.Price.CompareBasic
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Monotone limits of splinters via summit completeness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

open Filter Topology TriCat

/-- A sequence differs from X by errors tending to zero in mass. -/
def Approaches {C : TriCat.{0}} (P : Price C) (Y : ℕ → C) (X : C) : Prop :=
  ∃ E : ℕ → C, Tendsto (fun n => P.mass (E n)) atTop (𝓝 0) ∧
    ∀ n, C.ext (Y n) X (E n) ∨ C.ext (E n) X (Y n)

namespace Approaches

variable {C : TriCat.{0}} {P : Price C} {Y : ℕ → C} {X : C} {p : ℝ}

lemma zero (h : Approaches P Y X) (z : ∀ n, P.r p (Y n) = 0) : P.r p X = 0 := by
  obtain ⟨E, c, t⟩ := h
  refine le_antisymm (ge_of_tendsto' c (fun n => ?_)) (P.r_nonneg _ _)
  rcases t n with l | r
  · refine (P.r_triangle p l).trans ?_
    rw [z, zero_add]
    exact P.r_le_mass _ _
  · refine (P.r_triangle p r).trans ?_
    rw [z, add_zero]
    exact P.r_le_mass _ _

lemma low (h : Approaches P Y X) (l : ∀ n, P.Low p (Y n)) : P.Low p X :=
  P.low_iff_r.mpr fun q le => h.zero (fun n => P.low_iff_r.mp (l n) q le)

lemma ge (h : Approaches P Y X) (l : ∀ n, P.High p (Y n)) : P.Ge p X :=
  P.ge_iff_r.mpr fun q le => h.zero (fun n => P.ge_iff_r.mp (P.high_ge (l n)) q le)

lemma charge (h : Approaches P Y X)
    {G : Type*} [NormedAddCommGroup G]
    {S : C → G} (s : IsCharge S) (b : ∃ K : ℝ, ∀ A, ‖S A‖ ≤ K * P.mass A) :
    Tendsto (fun n => S (Y n)) atTop (𝓝 (S X)) := by
  obtain ⟨E, c, t⟩ := h
  obtain ⟨K, b⟩ := b
  have cheap := c.const_mul K
  rw [mul_zero] at cheap
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) cheap
  rw [norm_sub_rev]
  rcases t n with l | r
  · rw [s l, add_sub_cancel_left]
    exact b _
  · rw [s r, add_sub_cancel_right]
    exact b _

lemma Z (h : Approaches P Y X) : Tendsto (fun n => P.Z (Y n)) atTop (𝓝 (P.Z X)) :=
  h.charge P.isCharge ⟨1, fun _ => by rw [one_mul]; exact P.norm_Z_le_mass _⟩

end Approaches
end OAI.NumberTheory.Langlands.Probe

namespace OAI.NumberTheory.Langlands.Probe.Splinter

open CategoryTheory Limits TriCat Filter Topology

variable {C : TriCat.{0}} {X : C} {P : Price C} {a b : ℝ}

private lemma fiber_cost {K U V : C} {i : K ⟶ U} {f : U ⟶ V} (t : C.tri i f) :
    P.cost f = P.mass K := by
  obtain ⟨_, d⟩ := C.coneObj_tri f
  exact P.mass_susp (t.susp d)

/-- A bounded height whose increments control the costs. -/
private lemma height (P : Price C) (X : C) (ab : a ≤ b) (w : b < a+1) :
    ∃ (v : Splinter X → ℝ) (l r : ℝ),
      (∀ s : Splinter X, s.Band P a b → l ≤ v s ∧ v s ≤ r) ∧
      ∀ s t : Splinter X, s.Band P a b → t.Band P a b → s ≤ t →
      (∃ f : s.A ⟶ t.A, f ≫ t.i = s.i ∧ P.cost f ≤ v t - v s) ∧
      (∃ g : s.B ⟶ t.B, s.q ≫ g = t.q ∧ P.cost g ≤ v t - v s) := by
  let c := (a+b-1)/2
  let d := a-c
  have ca : c < a := by unfold c; linarith
  have bw : b ≤ c + 1 := by unfold c; linarith
  have hd : 0 < d := sub_pos.mpr ca
  have mw : d ≤ 1/2 := by unfold d c; linarith
  have pos := Real.sin_pos_of_pos_of_lt_pi
    (show 0 < Real.pi*d by positivity)
    (mul_lt_of_lt_one_right Real.pi_pos (by linarith))
  let v (s : Splinter X) := s.deg P c / Real.sin (Real.pi*d)
  obtain ⟨z, hz⟩ := has_cut P X b
  refine ⟨v, v z, v (cut P X c), ?_, ?_⟩
  · intro s hs
    have cb := ca.le.trans ab
    have hs' := hs.mono ca.le le_rfl
    exact ⟨(div_le_div_iff_of_pos_right pos).mpr
        ((hz.mono cb le_rfl).deg_le hs' bw (le_of_phase hz.1 hs.2)),
      (div_le_div_iff_of_pos_right pos).mpr (hs'.deg_bound cb bw)⟩
  · rintro s t hs ht ⟨f, hf⟩
    obtain ⟨_, tr⟩ := C.coneObj_tri f
    obtain ⟨_, g, tg, _, eq⟩ := tr.oct t.tri (by rw [hf]; exact s.tri)
    have le : P.mass (C.coneObj f) ≤ v t - v s := by
      unfold v deg
      rw [← sub_div, le_div_iff₀' pos, P.add tr.ext, turnIm_add, add_sub_cancel_left]
      have e := (hs.cone ht hf tr).mono
        (show c+d ≤ a by unfold d; linarith) (show b ≤ c+1-d by unfold d c; linarith)
      exact P.sin_mass_le hd mw ⟨P.high_ge e.1, e.2⟩
    exact ⟨⟨f, hf, le⟩, g, eq, (fiber_cost tg).le.trans le⟩

private lemma sum {f : ℕ → ℝ} (nn : ∀ n, 0 ≤ f n) (v : ℕ → ℝ) (r : ℝ)
    (bd : ∀ n, v n ≤ r) (step : ∀ n, f n ≤ v (n+1) - v n) : Summable f := by
  refine summable_of_sum_range_le nn (c := r - v 0) (fun n => ?_)
  calc
    _ ≤ ∑ i ∈ Finset.range n, (v (i+1) - v i) := Finset.sum_le_sum fun i _ => step i
    _ = _ := Finset.sum_range_sub v n
    _ ≤ _ := sub_le_sub (bd _) le_rfl

lemma ascend (comp : P.Complete) (ab : a ≤ b) (w : b < a+1)
    {s : ℕ → Splinter X} (hs : ∀ n, (s n).Band P a b) (le : ∀ n, s n ≤ s (n+1)) :
    ∃ t, (∀ n, s n ≤ t) ∧
      Approaches P (fun n => (s n).A) t.A ∧ Approaches P (fun n => (s n).B) t.B := by
  obtain ⟨v, _, r, bd, move⟩ := height P X ab w
  choose f eq step using fun n => (move _ _ (hs n) (hs _) (le n)).2
  have summit : P.DirectSummit _ f := by
    obtain ⟨p, _, hp, _⟩ := P.bounded X
    refine ⟨⟨min p a, b, fun n => ⟨?_, (hs n).2⟩⟩, ?_⟩
    · exact P.high_right (s n).tri.ext (P.high_mono hp (min_le_left _ _)) (hs n).1
        ((min_le_right _ _).trans (by linarith))
    · exact sum (fun _ => P.mass_nonneg _) (v ∘ s) r (fun n => (bd _ (hs n)).2) step
  obtain ⟨Y, g, hg, cheap⟩ := comp.direct summit
  let p := (s 0).q ≫ g 0
  have gp (n : ℕ) : (s n).q ≫ g n = p := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← eq n, Category.assoc, hg, ih]
  obtain ⟨_, _, ui⟩ := C.fiber p
  refine ⟨⟨_, _, _, _, ui⟩, fun n => le_iff_q.mpr ⟨g n, gp n⟩, ?_, ?_⟩
  · choose E j ej using fun n => C.fiber (g n)
    have e (n : ℕ) : P.cost (g n) = P.mass (E n) := fiber_cost (ej n)
    simp_rw [e] at cheap
    refine ⟨E, cheap, fun n => .inl ?_⟩
    exact (s n).tri.coct_ext (ej n) (by rw [gp]; exact ui)
  · exact ⟨_, cheap, fun n => .inl ⟨_, C.coneObj_tri _⟩⟩

lemma descend (comp : P.Complete) (ab : a ≤ b) (w : b < a+1)
    {s : ℕ → Splinter X} (hs : ∀ n, (s n).Band P a b) (le : ∀ n, s (n+1) ≤ s n) :
    ∃ t, (∀ n, t ≤ s n) ∧
      Approaches P (fun n => (s n).A) t.A ∧ Approaches P (fun n => (s n).B) t.B := by
  obtain ⟨v, l, _, bd, move⟩ := height P X ab w
  choose f eq step using fun n => (move _ _ (hs _) (hs n) (le n)).1
  have summit : P.InverseSummit (fun n => (s n).A) f := by
    obtain ⟨_, p, _, hp⟩ := P.bounded X
    refine ⟨⟨a, max p b, fun n => ⟨(hs n).1, ?_⟩⟩, ?_⟩
    · exact P.low_left (s n).tri.ext (P.low_mono hp (le_max_left _ _)) (hs n).2
        ((le_max_right _ _).trans (by linarith))
    · refine sum (fun _ => P.mass_nonneg _) (fun n => -v (s n)) (-l)
        (fun n => neg_le_neg (bd _ (hs n)).1) (fun n => ?_)
      rw [neg_sub_neg]
      exact step n
  obtain ⟨Y, g, hg, cheap⟩ := comp.inverse summit
  let i := g 0 ≫ (s 0).i
  have gi (n : ℕ) : g n ≫ (s n).i = i := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← eq n, ← Category.assoc, hg, ih]
  obtain ⟨_, _, ti⟩ := C.cone i
  refine ⟨⟨_, _, _, _, ti⟩, fun n => ⟨g n, gi n⟩, ?_, ?_⟩
  · choose E j ej using fun n => C.fiber (g n)
    have e (n : ℕ) : P.cost (g n) = P.mass (E n) := fiber_cost (ej n)
    simp_rw [e] at cheap
    exact ⟨E, cheap, fun n => .inr (ej n).ext⟩
  · refine ⟨_, cheap, fun n => .inr ?_⟩
    obtain ⟨_, tr⟩ := C.coneObj_tri (g n)
    exact tr.oct_ext (s n).tri (by rw [gi]; exact ti)

end OAI.NumberTheory.Langlands.Probe.Splinter

namespace OAI.NumberTheory.Langlands.Probe.Splinter

open CategoryTheory Limits TriCat Filter Topology

variable {C : TriCat.{0}} {X : C} {P : Price C} {a b : ℝ}

lemma build (comp : P.Complete) (ab : a ≤ b) (w : b < a+1)
    {s : ℕ → Splinter X} (hs : ∀ n, (s n).Band P a b) (le : ∀ n, s n ≤ s (n+1)) :
    ∃ t, Ascent P a b s t ∧ Approaches P (fun n => (s n).A) t.A := by
  obtain ⟨t, ub, ap, bp⟩ := ascend comp ab w hs le
  have low := bp.low (fun n => (hs n).2)
  refine ⟨t, ⟨hs, ⟨?_, low⟩, ub, ap.Z⟩, ap⟩
  obtain ⟨c, lo, hi⟩ := exists_between (show b - 1 < a by linarith)
  have asc : Ascent P c b s t := ⟨fun n => (hs n).mono hi.le le_rfl,
    ⟨ap.ge (fun n => (hs n).1) hi, low⟩, ub, ap.Z⟩
  apply P.high_of_orth
  intro Y y f
  refine asc.vanish (by linarith) (by linarith) f (P.low_mono y ab) (fun n => ?_)
  obtain ⟨g, hg⟩ := ub n
  exact ⟨g, hg, P.orth (hs n).1 y _⟩

end OAI.NumberTheory.Langlands.Probe.Splinter

namespace OAI.NumberTheory.Langlands.Probe

theorem ascent : AscentAPI := by
  intro C P comp X c a b ca ab w s hs le
  obtain ⟨t, h, _⟩ := Splinter.build comp ab (by linarith) hs le
  exact ⟨t, h.mono ca.le le_rfl⟩

end OAI.NumberTheory.Langlands.Probe
