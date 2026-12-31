module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Campaign

/-!
# Refinement across effective waves

Given annual raw receipt coverage, extend to annual votes approximated
by votes below the raw intersections along arbitrarily fine mask partitions,
as soon as gifts split at that width.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crest


open Stereo Almanac Anchor Filter
open scoped _root_.Topology

section

variable {I : Type} {U : UFrame I} {L : I → Type}
  [∀ i, Lattice (L i)] [∀ i, OrderBot (L i)] [∀ i, Ranked (L i)]
  {c : Cameras L} {p : ∀ i, L i} {k l : c.Target} {T : Tariff U L} {m r a : ℝ}

omit [∀ i, Lattice (L i)] [∀ i, OrderBot (L i)] [∀ i, Ranked (L i)] in
lemma miss_cost (h : c.Miss U l p a) (b : Cost U.f (fun i => gap (k i) (l i)) r) :
    c.Miss U k p (r + a) :=
  (b.add h).smaller (.of_forall fun _ => Camera.regret ..)

/-- Like the coverage step in `Well.bill`, here for any item below the store. -/
lemma miss_store [U.CI] (h : c.Well T m) {D : Type} (v : D → ∀ i, L i) {V : D → T.Space}
    (x : ∀ d, c.Miss U k (v d) 0) (z : ∀ d, T.Tracks (v d) (V d)) (b : Stores V r)
    {Q} (px : T.Tracks p Q) (le : Q ≤ store V) :
    c.Miss U k p 0 := by
  have cg : Continuous (gap Q) := continuous_gap.comp (continuous_const.prodMk continuous_id)
  have t := (tendsto_const_nhds (x := (0 : ℝ))).add
    (((cg.tendsto _).comp b.tends).mul_const m)
  rw [gap_eq_zero.mpr le, zero_mul, add_zero] at t

  exact Cost.of_limit t (.of_forall fun s =>
    h.via (h.span v x s) (Tariff.Tracks.finset_sup fun d _ => z d) px)

lemma miss_span_mem (h : c.Well T m) {D : Type} (v : D → ∀ i, L i) {n : Finset D}
    (x : ∀ d ∈ n, c.Miss U k (v d) 0) :
    c.Miss U k (fun i => n.sup fun d => v d i) 0 := by
  classical
  rw [← n.attach_image_val]
  simp only [Finset.sup_image]
  exact h.span _ (fun d => x _ d.property) _

end

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
variable [GenericKit.{0}] {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {b : Banner l a} {I : Type}
variable {T : I → Terrain l (fun _ => a)} {s : I → Shipment}
variable {W : I → ℝ} {P : Placard o b T s} {U : UFrame I} [U.CI] {μ m : ℝ}
  {c : Scene o S s W}

lemma miss_partition
    (w : c.Well (widthTariff o T s U W) m) (h : P.Deploys U μ W)
    (split : Mask.Split (P.giftW U W) (budget μ))
    {Ω : Plaque S} {k : c.Target}
    (p : Finpartition Ω)
    (raw : ∀ B ∈ p.parts, ∀ d, Banner.Plaint.Good d U B →
      c.Miss U k (P.saleW W d) 0)
    {d : b.Plaint (venues T)} (g : d.Good U Ω) :
    c.Miss U k (P.saleW W d) 0 := by
  choose v e using P.exists_earnsW U W
  have a (B) (hB : B ∈ p.parts) : c.Miss U k (v B) 0 :=
    miss_store w _ (fun d => raw B hB _ d.property) (fun d => h.tracks d.property)
      (h B).stores (e B) le_rfl
  have hh := w.via (miss_span_mem w v a)
    (Tariff.Tracks.finset_sup fun B _ => e B) (h.tracks g)
  rwa [split.split _ p, gap_eq_zero.mpr (h.upper g), zero_mul, add_zero] at hh

/-- Pass coverage to votes made effective by common refinement.
`vote` emits a single header with a ranked gap ("merit"), e.g. a table vote.
Raw coverage is assumed on votes below a raw header. -/
lemma miss_effective
    (w : c.Well (widthTariff o T s U W) m) (h : P.Deploys U μ W)
    (split : Mask.Split (P.giftW U W) (budget μ))
    {R : Type*} [Lattice R] [OrderTop R] [Ranked R]
    (vote : c.Target → R) (surj : Function.Surjective vote)
    (merit : ∀ k l, Tendsto (fun i => gap (k i) (l i)) U.f (𝓝 (gap (vote k) (vote l))))
    (r : Plaque S → R)
    (raw : ∀ C k, vote k ≤ r C → ∀ d, Banner.Plaint.Good d U C →
      c.Miss U k (P.saleW W d) 0)
    {Ω : Plaque S} {k : c.Target}
    (lim : Tendsto (fun p : Finpartition Ω => gap (vote k) (p.parts.inf r)) atBot (𝓝 0))
    {d : b.Plaint (venues T)} (g : d.Good U Ω) :
    c.Miss U k (P.saleW W d) 0 := by
  refine Cost.of_limit lim (.of_forall fun p => ?_)
  obtain ⟨l,q⟩ := surj (p.parts.inf r)
  have m := miss_partition w h split p (k := l)
    (fun C mem => raw C l (q.le.trans (Finset.inf_le mem))) g
  simpa only [q, add_zero, Cameras.Miss] using miss_cost m (Cost.of_tendsto (merit k l))

end OAI.NumberTheory.Langlands.LatticeModifications.Crest
