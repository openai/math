module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductSecants

/-!
# Escaping and generic rank

A few scalar arguments for generic rank via escaping.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Roof

open Langlands

open Langlands.ArithmeticIntersections Langlands.FundamentalCurve Tower Filter Topology

variable {n : ℕ} {G : Type}

def Separating {I J : Type} (z : I → J → TimeGroup G) (l : Filter I) : Prop :=
  ∀ j k, j ≠ k → Tendsto (fun i => |(z i j).1.toAdd - (z i k).1.toAdd|) l atTop

theorem Separating.avoid [Group G] [TopologicalSpace G] {I J : Type}
    {z : I → J → TimeGroup G} {l : Filter I}
    (h : Separating z l) {s : Set (TimeGroup G)} (hs : IsCompact s)
    {j k} (ne : j ≠ k) :
    ∀ᶠ i in l, z i j / z i k ∉ s := by
  obtain ⟨b,hb⟩ := (hs.image (f := fun z => |z.1.toAdd|)
    continuous_fst.toAdd.abs).bddAbove
  filter_upwards [(h j k ne).eventually (eventually_gt_atTop b)] with i hi
  exact fun hmem => hi.not_ge (hb ⟨_, hmem, rfl⟩)

/-- Left translation preserves escape. -/
theorem Separating.mul [Group G] {J I : Type} {l : Filter I} {z : I → J → TimeGroup G}
    (h : Separating z l) (b : J → TimeGroup G) :
    Separating (fun i => b * z i) l := by
  intro j k ne
  rw [tendsto_atTop]
  intro c
  let d := (b j).1.toAdd - (b k).1.toAdd
  filter_upwards [(h j k ne).eventually (eventually_ge_atTop (c + |d|))] with i hi
  let x := (z i j).1.toAdd - (z i k).1.toAdd
  change c + |d| ≤ |x| at hi
  change c ≤ |((b j).1.toAdd + _) - ((b k).1.toAdd + _)|
  rw [add_sub_add_comm]
  change c ≤ |d + x|
  rw [← add_le_add_iff_right |d|]
  exact hi.trans (by simpa using abs_sub (d + x) d)

/-- Powers with distinct exponents escape. -/
theorem pow_separating [Group G] {I : Type} {l : Filter I} {d : I → TimeGroup G}
    (h : Tendsto (fun i => (d i).1.toAdd) l atTop) :
    Separating (fun i (j : Fin n) => d i ^ j.val) l := by
  intro j k ne
  have c : 0 < |(j.val : ℝ) - (k.val : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (fun h => ne (Fin.ext (by exact_mod_cast h))))
  refine (h.const_mul_atTop c).congr' ?_
  filter_upwards [h.eventually (eventually_ge_atTop 0)] with i hi
  simp only [Prod.pow_fst, toAdd_pow, nsmul_eq_mul, ← sub_mul, abs_mul, abs_of_nonneg hi]

/-- Convergence of a real reading (we use rank) along any separating
sequence is enough also on general filters. -/
theorem tendsto_of_sequences {u : Filter ℕ} [u.NeBot] {J : Type} [Finite J]
    {f : (J → TimeGroup G) → ℝ} {x : ℝ}
    (h : ∀ z : ℕ → J → TimeGroup G, Separating z atTop → Tendsto (fun i => f (z i)) u (𝓝 x))
    {I : Type} {z : I → J → TimeGroup G} {l : Filter I} (hz : Separating z l) :
    Tendsto (fun i => f (z i)) l (𝓝 x) := by
  intro s hs
  change ∀ᶠ i in l, f (z i) ∈ s
  let P (c : ℕ) (a : J → TimeGroup G) := ∀ j k, j ≠ k → (c : ℝ) ≤ |(a j).1.toAdd - (a k).1.toAdd|
  have main : ∃ c, ∀ a, P c a → f a ∈ s := by
    by_contra! bad
    choose y py hy using bad
    have esc : Separating y atTop :=
      fun j k ne => tendsto_atTop_mono (fun i => py i j k ne) tendsto_natCast_atTop_atTop
    obtain ⟨i, hi⟩ := ((h y esc).eventually_mem hs).exists
    exact hy i hi
  obtain ⟨c,hc⟩ := main
  have bound : ∀ᶠ i in l, P c (z i) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k =>
      eventually_all.mpr fun ne => ?_
    exact (hz j k ne).eventually (eventually_ge_atTop _)
  exact bound.mono fun _ => hc _

variable {B : Base} {T : Tower B}

/-- At the translated poses, secant by translating all cuts first. -/
theorem secant_shift [B.R.NeutralTensor] [T.product.Valid]
    {I J : Type} [Finite J] {z : I → J → T.Z} {U : UFrame I} {S : WireSys B.R.N}
    {Q : WireSys.UL U (fun _ => T.unary) S}
    {e : (T.prod J).Emb S} (h : T.IsSecant z Q e) (b : J → T.Z) :
    T.IsSecant (fun i => b * z i) Q (e.comp (T.act b)) := by
  intro j X p
  change e ((T.product.action J).act b (T.product.axis j p)) = _
  rw [T.product.act_axis]
  change e (T.axis j _) = _
  rw [h]
  exact congrArg Q.cls (funext fun i => (T.D.action.act_mul_app (b j) (z i j) p).symm)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Roof
