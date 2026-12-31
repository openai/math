module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Concert
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Far

/-! Thin-slot calibration transfers. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open ProbabilityTheory Response Probability.Langlands.Cov
open scoped Topology

open scoped InnerProductSpace

open Filter ArithmeticIntersections Delivery

variable {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

namespace Engine

open Probability.Langlands

variable (s : Engine n M)

def signed (e : VecN n) : Ori → Herm (Fin n)
  | .low => Herm.square e
  | .high => -Herm.square e

lemma line_zero (c : Ori) {e : VecN n} (he : ‖e‖ = 1) :
    (s.graph c).line 0 e = (s.bath .low).plus (signed e c) := by
  rw [Graph.line, (s.graph c).aux he]
  cases c with
  | low => rfl
  | high => exact s.dual.opp.plus _

lemma by_tests {v : M} (r : ℕ → Engine n M)
    (hc : ∀ j, Rigidity.Common (s.graph .low) ((r j).graph .low))
    (opp : ∀ x : VecN n, x ≠ 0 →
      Tendsto (fun j => (r j).tangent .low v x .high v x) atTop (𝓝 (-1)))
    (pure : ∀ x : VecN n, x ≠ 0 → ∀ e : VecN n, ‖e‖ = 1 → ∀ c,
      Tendsto (fun j => (r j).tangent .low v x c 0 e) atTop
        (𝓝 (⟪Herm.square x, signed e c⟫_ℝ / (1 + ‖x‖ ^ 2)))) :
    Rigidity.Transfers (s.graph .low) v := by
  let S (j) : Rigidity.Comparison (s.graph .low) := {
    Y := (r j).X
    q := (r j).p
    bath := (r j).bath .low
    bath' := (r j).bath .high
    lo := (r j).graph .low
    hi := (r j).graph .high
    dual := (r j).dual
    common := hc j }
  refine ⟨S, fun x hx => ⟨opp x hx, ?_⟩⟩
  intros e he H hH
  obtain ⟨c, rfl⟩ : ∃ c, H = signed e c :=
    hH.elim (fun h => ⟨.low, h⟩) fun h => ⟨.high, h⟩
  have := pure x hx e he c
  simp only [tangent, line_zero _ _ he] at this
  exact this

lemma Wake.pure {s : Engine n M} {v} (h : s.Wake v)
    {x : VecN n} (hx : x ≠ 0) {e : VecN n} (he : ‖e‖ = 1) (c : Ori) :
    s.tangent .low v x c 0 e = ⟪Herm.square x, signed e c⟫_ℝ / (1 + ‖x‖ ^ 2) := by
  rw [tangent, s.line_zero c he, h.calib hx]

end Engine

namespace Keyboard

variable {R : Arith} [R.Full] {P : PrimePlaces R} {L : ℝ} {t : ETape P L}
  {g : Keyboard t}

lemma Plays.pair {s : Engine n M} {A : Type} [CompleteLattice A] [Ranked A]
    {h : s.Panel A} {ev v} (p : g.Plays h ev v)
    {x : VecN n} (hx : x ≠ 0) (c k) {y : VecN n} (hy : y ≠ 0) :
    (ev (g.pad n .low true x)).pair (ev (g.pad n c k y)) =
      s.tangent .low v x c (key k v) y := by
  rw [p.pad _ _ hx, p.pad _ _ hy, h.pair _ _ hx _ _ hy]
  rfl

lemma Concert.transfer [WashPair] {K : Packet} (h : g.Concert K)
    (ht : t.Valid) (hm : t.mult = 1) (hn : Enough K n)
    {s : Engine n M} {v} {p a d} (hp : p ∈ K.sig.good) (hd : a < d)
    (th : g.Thin s v p a d) :
    Rigidity.Transfers (s.graph .low) v := by
  rcases th with ⟨w, B, fit, band, slim, data⟩
  choose r _ common play using data
  choose d₀ _ wake play₀ using fun j => h.dry hn _ _ (fit j)
  have test (x : VecN n) (hx : x ≠ 0) (c k) (y : VecN n) (hy : y ≠ 0) (z : ℝ)
      (hz : ∀ j, (d₀ j).tangent .low 1 x c (key k 1) y = z) :
      Tendsto (fun j => (r j).tangent .low v x c (key k v) y) atTop (𝓝 z) := by
    have lim := WashPair.thin ht hm (h.pad hn .low true hx).twin (h.pad hn c k hy).twin
      hp hd w B fit band slim
    apply tendsto_sub_nhds_zero_iff.mp
    refine lim.congr' (.of_forall fun j => ?_)
    dsimp
    exact congrArg₂ (· - ·) ((play j).pair hx c k hy) (((play₀ j).pair hx c k hy).trans (hz j))
  refine s.by_tests r common
    (fun x hx => test x hx .high true x hx _ fun j => (wake j).oppose hx) ?_
  exact fun x hx e he c =>
    test x hx c false e (norm_pos_iff.mp (by rw [he]; norm_num)) _ fun j => (wake j).pure hx he c

end Keyboard

lemma norm_unit (i : Fin n) : ‖unit i‖ = 1 := by simp [unit]

namespace Engine

/-- Full low calibration. -/
def Ready (s : Engine n M) : Prop := ∀ v, ‖v‖ = 1 → (s.graph .low).Calibrated v

variable [Rigidity.Peel]

lemma ready_of_basis [FiniteDimensional ℂ M] (s : Engine n M) (hn : Module.finrank ℂ M ≤ n)
    {ι : Type} (b : Module.Basis ι ℂ M)
    (h : ∀ i, ‖b i‖ = 1 ∧ Rigidity.Transfers (s.graph .low) (b i)) :
    s.Ready := by
  refine Rigidity.Peel.calibrated _ (by simpa only [Fintype.card_fin]) (top_unique ?_)
  nth_rw 1 [← b.span_eq]
  exact Submodule.span_mono (Set.range_subset_iff.mpr h)

lemma Wake.ready {s : Engine n ℂ} (h : s.Wake 1) (hn : 1 ≤ n) :
    s.Ready := by
  refine ready_of_basis _ (by simpa) (Module.Basis.singleton (Fin 1) ℂ) ?_
  intro i
  rw [Module.Basis.singleton_apply]
  refine ⟨norm_one, s.by_tests (fun _ => s) (fun _ => ?_) ?_ ?_⟩
  · refine ⟨1, Module.Basis.singleton _ ℂ, fun _ => unit ⟨0, hn⟩,
      linearIndependent_unique_iff.mpr (norm_pos_iff.mp ?_), fun _ => rfl⟩
    rw [norm_unit]; norm_num
  · intro x hx
    rw [h.oppose hx]
    exact tendsto_const_nhds
  · intro x hx e he c
    rw [h.pure hx he]
    exact tendsto_const_nhds

end Engine

lemma Keyboard.Concert.ready [WashPair] [Rigidity.Peel]
    {R : Arith} [R.Full] {P : PrimePlaces R} {L : ℝ} {t : ETape P L}
    {g : Keyboard t} {K : Packet} (h : g.Concert K) (hK : K.Valid)
    (ht : t.Valid) (hm : t.mult = 1) (hn : Enough K n)
    {p} {s : Engine n (K.V p)} {a d} (hp : p ∈ K.sig.good) (hd : a < d)
    (th : ∀ j, g.Thin s (K.v p j) p a d) :
    s.Ready := by
  refine s.ready_of_basis ?_ (K.basis p 0) ?_
  · simpa only [Packet.V, Packet.Idx, finrank_euclideanSpace, Fintype.card_fin] using
      (hK.rank hp).trans hn.1.le
  · intro i
    rw [hK.basis hp]
    exact ⟨norm_v hK hp _, h.transfer ht hm hn hp hd (th _)⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
