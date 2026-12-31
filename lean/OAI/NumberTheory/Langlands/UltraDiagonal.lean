module

public import OAI.NumberTheory.Langlands.BUP.Setup.UltraDescend
public import OAI.NumberTheory.Langlands.CompleteDef
import OAI.NumberTheory.Langlands.PriceCost
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Diagonalizing uniformly bounded towers

For either direction, a diagonal argument gives legs of a cone,
componentwise, with compatibility for each standard n on an eventual
set, and costs eventually bounded by a summable tail. Descend to actual
compatible legs in the quotient.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory Filter Topology

namespace DelayedPrice

variable {C : TriCat.{0}} (d : DelayedPrice C) {X Y Z : C}

def cost (f : X ⟶ Y) : ℝ := d.mass (C.coneObj f)

lemma tendsto_cost (f : X ⟶ Y) :
    Tendsto (fun P => P.cost f) d.near (𝓝 (d.cost f)) := d.tendsto_mass _

lemma cost_comp_le (f : X ⟶ Y) (g : Y ⟶ Z) :
    d.cost (f ≫ g) ≤ d.cost f + d.cost g :=
  d.mass_triangle (C.coneObj_oct f g)

lemma cost_comp_le' (g : Y ⟶ Z) (f : X ⟶ Y) :
    d.cost (f ≫ g) ≤ d.cost g + d.cost f :=
  (d.cost_comp_le ..).trans_eq (add_comm ..)

lemma cost_id (X : C) : d.cost (𝟙 X) = 0 := by
  simpa using tendsto_nhds_unique_of_eventuallyEq (d.tendsto_cost (𝟙 X)) tendsto_const_nhds
    (Eventually.of_forall fun P => P.cost_id X)

lemma mass_cost (f : X ⟶ Y) :
    d.mass Y ≤ d.mass X + d.cost f ∧ d.mass X ≤ d.mass Y + d.cost f := by
  have a := le_of_tendsto_of_tendsto ((d.tendsto_mass Y).sub (d.tendsto_mass X)).abs
    (d.tendsto_cost f) (Eventually.of_forall fun P => P.abs_mass_sub_le_cost f)
  rw [abs_le] at a
  constructor <;> linarith

end DelayedPrice

namespace BUP.Setup

-- Finite backward recursion, with cost budget decreasing along the tower.
private lemma finite_legs {L : ℕ → Type} [∀ n, Nonempty (L n)]
    (cost : ∀ n, L n → ℝ) (step : ∀ n, L (n+1) → L n)
    (t : ℕ → ℝ) (k : ℕ) (base : L k) (cheap : cost _ base ≤ t k)
    (ok : ∀ n < k, ∀ x, cost (n+1) x ≤ t (n+1) → cost n (step n x) ≤ t n) :
    ∃ g : ∀ n, L n, ∀ n < k, step n (g (n+1)) = g n ∧ cost n (g n) ≤ t n := by
  suffices r : ∀ m ≤ k, ∃ g : ∀ n, L n, cost m (g m) ≤ t m ∧
      ∀ n, m ≤ n → n < k → step n (g (n+1)) = g n ∧ cost n (g n) ≤ t n by
    obtain ⟨g, _, h⟩ := r 0 (Nat.zero_le _)
    exact ⟨g, fun n => h n (Nat.zero_le n)⟩
  intro m h
  induction h using Nat.decreasingInduction with
  | self =>
    exact ⟨Function.update (fun n => Classical.ofNonempty) k base,
      by simpa, fun _ _ _ => by omega⟩
  | @of_succ m h ih =>
    obtain ⟨g, b, f⟩ := ih
    have c := ok m h _ b
    refine ⟨Function.update g m (step m (g (m+1))), by simpa, ?_⟩
    intro n mn nk
    rw [Function.update_of_ne (by omega : n+1 ≠ m)]
    rcases mn.eq_or_lt with rfl|lt
    · rw [Function.update_self]; exact ⟨rfl, c⟩
    · rw [Function.update_of_ne lt.ne']
      exact f n lt nk

private lemma budget {c : ℕ → ℝ} (pos : ∀ n, 0 ≤ c n) (summ : Summable c) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧ (∀ n, 0 ≤ t n) ∧ ∀ n, c n < t n - t (n+1) := by
  obtain ⟨u, hu, pu, zu⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  refine ⟨fun n => (∑' i, c i) - (∑ i ∈ Finset.range n, c i) + u n, ?_, fun n =>
    add_nonneg (sub_nonneg.mpr (summ.sum_le_tsum _ (fun i _ => pos i))) (pu n).le, ?_⟩
  · simpa using ((summ.hasSum.tendsto_sum_nat).const_sub (∑' i, c i)).add zu
  · intro n; dsimp; rw [Finset.sum_range_succ]; linarith [hu (Nat.lt_succ_self n)]

open CategoryTheory Limits DG Filter

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C} [Stable K.pre] {D : TriCat.{0}}
  [U.CI] {s : Series U C} {F : K.pre.triCat ⥤ D} (h : Setup s F)

@[expose] def Uniform (s : Series U C) (x : ℕ → K.pre.Obj) : Prop :=
  ∃ a b, ∀ n, ∀ᶠ i in U.f, (s.d i).base.Ioc a b ((x n).1 i)

include h

lemma cost_limit {x y : K.pre.Obj} (f : x ⟶ y) :
    Tendsto (fun i => (s.d i).cost ((K.eval i).h.map f)) U.f (𝓝 (h.price.cost (F.map f))) := by
  rw [Price.cost, h.price.mass_iso (h.exact.coneObj f).some, h.mass]
  exact (h.bulk _).tendsto_mass.congr fun i =>
    (s.d i).mass_iso ((K.eval i).exact.coneObj f).some.symm

variable {x : ℕ → K.pre.Obj}

private lemma diagonal (b : Uniform s x)
    (Leg : ∀ i, (C i).Obj → ℕ → Type) [∀ i y n, Nonempty (Leg i y n)]
    (fee : ∀ i y n, Leg i y n → ℝ)
    (step : ∀ i y n, Leg i y (n+1) → Leg i y n)
    (base : ∀ i n, Leg i ((x n).1 i) n)
    (free : ∀ i n, fee i _ n (base i n) = 0)
    (mass : ∀ i y n l, (s.d i).mass y ≤ (s.d i).mass ((x n).1 i) + fee i y n l)
    {c : ℕ → ℝ} (pos : ∀ n, 0 ≤ c n) (summ : Summable c)
    (ok : ∀ n d, c n < d →
      ∀ᶠ i in U.f, ∀ y l, fee i y n (step i y n l) ≤ d + fee i y (n+1) l) :
    ∃ (y : K.pre.Obj) (l : ∀ i n, Leg i (y.1 i) n) (t : ℕ → ℝ), Tendsto t atTop (𝓝 0) ∧
      ∀ n, ∀ᶠ i in U.f, step i _ n (l i (n+1)) = l i n ∧ fee i _ n (l i n) ≤ t n := by
  obtain ⟨t, z, p, d⟩ := budget pos summ
  obtain ⟨a, b, band⟩ := b
  obtain ⟨f, top, ev⟩ := U.diagonal fun n => (band n).and (ok n _ (d n))
  let y := fun i => (x (f i)).1 i
  have seek : ∀ᶠ i in U.f, ∃ l : ∀ n, Leg i (y i) n, ∀ n < f i,
      step i _ n (l (n+1)) = l n ∧ fee i _ n (l n) ≤ t n := by
    filter_upwards [ev] with i h
    refine finite_legs (fee i (y i)) (step i (y i)) t (f i) (base i (f i))
      ((free i _).le.trans (p _)) ?_
    intro n hn l cheap
    exact ((h n hn.le).2 (y i) l).trans (by linarith)
  obtain ⟨l, hl⟩ := assemble_family seek
  have good (n) : ∀ᶠ i in U.f,
      step i _ n (l i (n+1)) = l i n ∧ fee i _ n (l i n) ≤ t n := by
    filter_upwards [hl, top.eventually (eventually_gt_atTop n)] with i hi hn
    exact hi n hn
  refine ⟨⟨y, h.mat.bulk.mpr ?_⟩, l, t, z, good⟩
  obtain ⟨m, hm⟩ := (h.bulk (x 0)).mass
  refine ⟨⟨a, b, ev.mono fun i hi => (hi _ le_rfl).1⟩, m + t 0, ?_⟩
  filter_upwards [hm, good 0] with i mi gi
  exact (mass i _ 0 (l i 0)).trans (add_le_add mi gi.2)

lemma direct (b : Uniform s x) (f : ∀ n, x n ⟶ x (n+1))
    (summ : Summable fun n => h.price.cost (F.map (f n))) :
    ∃ (Y : D) (g : ∀ n, F.obj (x n) ⟶ Y),
      (∀ n, F.map (f n) ≫ g (n+1) = g n) ∧ Tendsto (fun n => h.price.cost (g n)) atTop (𝓝 0) := by
  obtain ⟨y, l, t, z, w⟩ := h.diagonal b (fun i a n => (x n).1 i ⟶ a)
    (fun i _ _ => (s.d i).cost)
    (fun i _ n r => (K.eval i).h.map (f n) ≫ r) (fun _ _ => 𝟙 _)
    (fun i _ => (s.d i).cost_id _) (fun i _ _ r => ((s.d i).mass_cost r).1)
    (fun _ => h.price.cost_nonneg _) summ (fun n _ lt =>
      ((h.cost_limit (f n)).eventually_le_const lt).mono fun i hi _ _ =>
        ((s.d i).cost_comp_le ..).trans (add_le_add hi (le_refl _)))
  let g (n) : x n ⟶ y := K.hom fun i => l i n
  refine ⟨_, fun n => F.map (g n), fun n => ?_, ?_⟩
  · rw [← F.map_comp]
    apply h.event.map_eq
    filter_upwards [w n] with i hi
    rw [Functor.map_comp, eval_hom, eval_hom]
    exact hi.1
  · refine squeeze_zero (fun _ => h.price.cost_nonneg _) (fun n =>
      le_of_tendsto (h.cost_limit (g n)) ?_) z
    filter_upwards [w n] with i hi
    rw [eval_hom]; exact hi.2

lemma inverse (b : Uniform s x) (f : ∀ n, x (n+1) ⟶ x n)
    (summ : Summable fun n => h.price.cost (F.map (f n))) :
    ∃ (Y : D) (g : ∀ n, Y ⟶ F.obj (x n)),
      (∀ n, g (n+1) ≫ F.map (f n) = g n) ∧ Tendsto (fun n => h.price.cost (g n)) atTop (𝓝 0) := by
  obtain ⟨y, l, t, z, w⟩ := h.diagonal b (fun i a n => a ⟶ (x n).1 i)
    (fun i _ _ => (s.d i).cost)
    (fun i _ n r => r ≫ (K.eval i).h.map (f n)) (fun _ _ => 𝟙 _)
    (fun i _ => (s.d i).cost_id _) (fun i _ _ r => ((s.d i).mass_cost r).2)
    (fun _ => h.price.cost_nonneg _) summ (fun n _ lt =>
      ((h.cost_limit (f n)).eventually_le_const lt).mono fun i hi _ _ =>
        ((s.d i).cost_comp_le' ..).trans (add_le_add hi (le_refl _)))
  let g (n) : y ⟶ x n := K.hom fun i => l i n
  refine ⟨_, fun n => F.map (g n), fun n => ?_, ?_⟩
  · rw [← F.map_comp]
    apply h.event.map_eq
    filter_upwards [w n] with i hi
    rw [Functor.map_comp, eval_hom, eval_hom]
    exact hi.1
  · refine squeeze_zero (fun _ => h.price.cost_nonneg _) (fun n =>
      le_of_tendsto (h.cost_limit (g n)) ?_) z
    filter_upwards [w n] with i hi
    rw [eval_hom]; exact hi.2

end BUP.Setup
end OAI.NumberTheory.Langlands
