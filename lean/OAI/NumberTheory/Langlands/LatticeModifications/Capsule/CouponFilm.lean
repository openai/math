module

public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Coupon
public import OAI.NumberTheory.Langlands.LatticeModifications.Aerial.FilmTube

/-!
# Film lifts of coupon covers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Capsule

open scoped Ac
open Filter

universe u

variable {I : Type u} {U : UFrame I} [Serre.Available.{u}] [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] {sites : I → Type*}
  {c : Capsule C sites} {hc : c.Valid U} {v : Viewport U}
  {s : Set (Σ i, sites i)} {h : ℝ} {a : c.aerial.Pic v}

def Snug (c : Capsule C sites) (v : Viewport U) (s : Set (Σ i, sites i)) (h : ℝ)
    (x : c.aerial.Frames v) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, ∀ ξ, (⟨i, ξ⟩ : Σ i, sites i) ∈ s →
    gap (c.item v i ξ h) (x i) ≤ ε * (v.width i * c.mass i)

omit [Serre.Available.{u}] in
lemma Valid.ticket (hc : c.Valid U) (v : Viewport U) (hh : 0 ≤ h) :
    ∃ k, 0 < k ∧ ∀ᶠ i in U.f, ∀ ξ, ∀ p ≤ h,
      AtRate (v.width i * h) (k * c.mass i) (c.item v i ξ p) := by
  obtain ⟨k, hk⟩ := hc.cut_le
  refine ⟨max k 1, lt_of_lt_of_le zero_lt_one (le_max_right ..), ?_⟩
  filter_upwards [hk, v.wide h] with i hi hw ξ p hp
  have hv := (v.width_pos i).le
  exact (tail_atRate (mul_nonneg hv hh) hw (mul_le_mul_of_nonneg_left hp hv) _).mono le_rfl
    ((hi ξ).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (c.mass_pos i).le))

variable {l : ∀ i, Finset (sites i)}

omit [Serre.Available.{u}] in
lemma ListOK.rated (ok : c.ListOK U s l) (hc : c.Valid U) (v : Viewport U) (hh : 0 ≤ h) :
    ∃ r, c.aerial.Rated v h r (c.trays v l h) := by
  obtain ⟨K, hK⟩ := ok.card
  obtain ⟨k, hk, b⟩ := hc.ticket v hh
  refine ⟨k * K, ?_⟩
  filter_upwards [hK, b] with i hi bi
  refine (AtRate.sum (l i) _ (fun _ => k * c.mass i) (fun ξ _ => bi ξ _ le_rfl)).mono le_rfl ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hi hk.le).trans_eq ?_
  change _ = c.unit i * (k * K)
  ring

omit [Serre.Available.{u}] in
lemma basket_rated {p : (Σ i, sites i) → ℝ} (w : (c.book hc v).Writes {x | 0 < p x})
    (hh : 0 ≤ h) (hp : ∀ x, p x ≤ h) :
    ∃ r, c.aerial.Rated v h r ((c.book hc v).basket p) := by
  obtain ⟨l, ok, hl⟩ := (lists_iff hc v).mp w
  obtain ⟨r, hr⟩ := ok.rated hc v hh
  refine ⟨r, ?_⟩
  filter_upwards [hr, hl, (c.book hc v).item_mono h] with i hi e m
  rw [(c.book hc v).basket_eq _ (l i) (fun ξ h => (e ξ).mpr h)]
  apply hi.sub
  change _ ≤ (l i).sup (fun ξ => (c.book hc v).item i ξ h)
  exact Finset.sup_mono_fun (fun ξ _ => m ξ _ _ (hp _) le_rfl)

lemma Supplied.snug [U.CI] (hh : 0 ≤ h) (ha : c.aerial.Film v h a) (pa : c.Supplied hc v s h a) :
    ∃ x r, c.aerial.Rated v h r x ∧ (c.sound v).Shows x a ∧ c.Snug v s h x := by
  obtain ⟨_, y, e, hy⟩ := ha
  have hb : ∀ z, s.indicator (fun _ => h) z ≤ h := by
    intro z
    by_cases hz : z ∈ s <;> simp [hz, hh]
  obtain ⟨p, le, f, g, t⟩ :=
    (SaleBook.covers_sees.mp pa).tighten e (Eventually.of_forall hb)
  obtain ⟨_, hr⟩ := basket_rated (c := c) (hc := hc) (v := v) f.pos hh
    (fun x => (le x).trans (hb x))
  refine ⟨_, _, hy.sup hr, g, fun ε he => ?_⟩
  filter_upwards [t ε he] with i hi ξ hξ
  specialize hi ξ
  rw [Set.indicator_of_mem hξ] at hi
  exact hi

omit [∀ i, LocalCore (C i)] in
lemma Snug.paid {x} (t : c.Snug v s h x) (hc : c.Valid U)
    (e : (c.sound v).Shows x a) : c.Supplied hc v s h a := by
  refine SaleBook.Tight.covers ?_ e
  intro ε he
  filter_upwards [t ε he] with i hi ξ
  by_cases hξ : (⟨i, ξ⟩ : Σ i, sites i) ∈ s
  · rw [Set.indicator_of_mem hξ]
    exact hi ξ hξ
  · erw [Set.indicator_of_notMem hξ, (c.book hc v).item_free _ _ le_rfl,
      gap_eq_zero.mpr bot_le]
    exact mul_nonneg he.le (mul_nonneg (v.width_pos i).le (c.mass_pos i).le)

end OAI.NumberTheory.Langlands.LatticeModifications.Capsule
