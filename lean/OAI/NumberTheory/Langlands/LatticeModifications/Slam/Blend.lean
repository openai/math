module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slam.Tablet
public import OAI.NumberTheory.Langlands.LatticeModifications.Slam.Cluster

/-!
# Palette stations using local workers

For Trace and Pair.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slam

set_option autoImplicit false

open Filter
open scoped _root_.Topology

open Supply

private lemma onto_more {Leg : Type} (C : ClockData Leg)
    {X Y : Type} [Fintype X] [Fintype Y] (e : X → Y) (v : X → C.Color)
    (u : Y → C.Color) (incl : ∀ i, u (e i) = v i)
    (onto : Function.Surjective (C.polar v)) :
    Function.Surjective (C.polar u) := by
  classical
  rintro z
  obtain ⟨w, rfl⟩ := onto z
  refine ⟨fun j ↦ ∑ i, if j=e i then w i else 0, ?_⟩
  ext k
  simp only [ClockData.polar, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, incl]

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F}
  {ι : Type} [Fintype ι]

/-- Subcolor clusters as the exact slot geometry used throughout the slate. -/
structure Blend (s : Slate S) (cols : ι → S.clock.Color)
    (U : ι → Set S.clock.Color) (δ : ℝ) extends Cluster S.clock cols U δ where
  e (j : ℕ) : ι × Fin (2^k) ≃ s.G j
  receipt (j c) : s.X (e j c) = x c
  hub : ι × Fin (2^k)
  hub_eq (j) : e j hub = s.hub j

/-- Construct a stationary palette using local worker bouquets.
`U` controls locality within each parent; `z` specifies a hub belonging to
one of them. `δ` controls the expense of extra workers in the dense reading. -/
theorem bouquet_at {a : S.QuakeShape} {q : ℕ}
    (hq : 1 < q) (cols : ι → S.clock.Color) (U : ι → Set S.clock.Color)
    (op : ∀ i, IsOpen (U i)) (sub : ∀ i, U i ⊆ dyes a q)
    (hc : ∀ i, cols i ∈ U i) (z : S.clock.Color) (o : ι) (hz : z ∈ U o)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s, Polished s a q ∧ Records s cols ∧ (∀ c, ∃ i, s.X c ∈ U i) ∧
      s.z = z ∧ ∃ B : Blend s cols U δ, B.hub.1 = o := by
  classical
  obtain ⟨m, hm, old, -, onto⟩ := S.clock.pad_span (op o)
    (fun _ : Unit ↦ z) (fun _ ↦ hz) ()
  obtain ⟨B, base, seed, funds⟩ := cluster cols op hc
    (fun i w ↦ if i=o then m w else cols i)
    (by intro i w; split; subst i; exact hm w; exact hc i) hδ
  have hub (j) : B.x (o, base j) = m j := (seed o j).trans (ite_eq_left rfl)
  let h := (o, base (.inl (.inl ())))
  have paid : S.clock.Pitch B.x (B.x h) := by
    obtain ⟨w, -, eq, pos, -⟩ := funds o (.inl (.inl ()))
    exact ⟨w, pos, eq⟩
  have more : {c | ∃ i, c ∈ U i} ⊆ dyes a q := by
    rintro c ⟨i, hi⟩
    exact sub i hi
  let emb : ι ↪ ι × Fin (2^B.k) :=
    ⟨fun i ↦ (i, B.unit i), fun _ _ eq ↦ congrArg Prod.fst eq⟩
  obtain ⟨s, pol, recd, he, all_local, receipt⟩ := of_inventory hq B.x more
    (fun c ↦ ⟨c.1, B.close c⟩) emb B.stock
    (fun i ↦ ⟨_, B.pos i, B.price i⟩)
    (onto_more _ (fun j ↦ (o, base j)) m _ hub onto) h paid
  choose e hh he' using receipt
  exact ⟨s, pol, recd, all_local, he.trans ((hub _).trans (old ())), ⟨B, e, he', h, hh⟩, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Slam
