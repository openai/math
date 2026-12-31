module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.DetectorAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.MLBasic

/-!
# Period overlap and cell packing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

variable {ι B : Type} [Fintype ι] [AddCommGroup B]
  {J K : ML ι B} {r R σ A : ℝ}

/-- Within radius, modulo a period. -/
def Reach (K : ML ι B) (r : ℝ) (x y : G ι B) : Prop :=
  ∃ z ∈ K, ‖x.1 - y.1 - z.1‖ ≤ r

lemma Reach.symm {x y : G ι B} : Reach K r x y → Reach K r y x := by
  rintro ⟨z, hz, hn⟩
  refine ⟨-z, K.neg_mem hz, ?_⟩
  rwa [Prod.fst_neg, ← norm_neg, show -(y.1 - x.1 - -z.1) = x.1 - y.1 - z.1 by abel]

lemma Reach.chain {s} {x y z : G ι B} (h : Reach K r x y) (k : Reach K s y z) :
    Reach K (r + s) x z := by
  obtain ⟨v, a, b⟩ := h
  obtain ⟨w, c, d⟩ := k
  refine ⟨v + w, K.add_mem a c, ?_⟩
  rw [Prod.fst_add, show x.1 - z.1 - (v.1 + w.1) =
    x.1 - y.1 - v.1 + (y.1 - z.1 - w.1) by abel]
  exact (norm_add_le ..).trans (add_le_add b d)

/-- Random shift pool. -/
def cloud (J : ML ι B) (R : ℝ) : Set (G ι B) :=
  {x | x ∈ J ∧ ‖x.1‖ ≤ R / 4}

lemma cloud_nonempty (h : 0 ≤ R) : Nonempty (cloud J R) := by
  exact 
    ⟨⟨0, J.zero_mem, by change ‖(0 : V ι)‖ ≤ _; rw [norm_zero]; positivity⟩⟩

lemma cloud_finite [IsML J] : Finite (cloud J R) := by
  let L := J.proj.toAddSubgroup
  let S := Metric.closedBall (0 : V ι) (R / 4) ∩ (L : Set (V ι))
  have : DiscreteTopology L := (inferInstance : DiscreteTopology J.proj)
  have : Finite S := (show S.Finite from
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete Metric.isBounded_closedBall
      inferInstance).to_subtype
  let f (x : cloud J R) : S :=
    ⟨x.val.1, by rw [Metric.mem_closedBall, dist_zero_right]; exact x.property.2,
      ML.fst_mem_proj x.property.1⟩
  exact Finite.of_injective f fun x y h =>
    Subtype.ext (IsML.fst_inj x.property.1 y.property.1 (congrArg Subtype.val h))

private lemma tile {X : Type} (f : X → V ι) {u : ℝ} (pos : 0 < u)
    (size : ∀ x, ‖f x‖ ≤ 63 * u) :
    ∃ t : X → ι → Fin 128, ∀ x y, t x = t y → ‖f x - f y‖ ≤ u := by
  let g x i := f x i / u + 63
  have le x i : 0 ≤ g x i ∧ g x i < 128 := by
    have b : |f x i / u| ≤ 63 := by
      rw [abs_div, abs_of_pos pos, div_le_iff₀ pos]
      exact (norm_le_pi_norm (f x) i).trans (size x)
    unfold g
    constructor <;> linarith [abs_le.mp b]
  refine ⟨fun x i => ⟨⌊g x i⌋₊, (Nat.floor_lt (le x i).1).mpr (le x i).2⟩, ?_⟩
  intro x y e
  rw [pi_norm_le_iff_of_nonneg pos.le]
  intro i
  have h : ⌊g x i⌋₊ = ⌊g y i⌋₊ := congrArg Fin.val (congrFun e i)
  have : |g x i - g y i| ≤ 1 := by
    have a := Nat.floor_le (le x i).1
    have b := Nat.lt_floor_add_one (g x i)
    rw [h] at a b
    rw [abs_le]
    constructor <;> linarith [Nat.floor_le (le y i).1, Nat.lt_floor_add_one (g y i)]
  unfold g at this
  rw [add_sub_add_right_eq_sub, ← sub_div, abs_div, abs_of_pos pos, div_le_iff₀ pos, one_mul] at this
  exact this

lemma packing (pos : 0 < σ) {X : Type} (f : X → G ι B) (z : G ι B)
    (space : ∀ x y, Reach K (σ / 4) (f x) (f y) → x = y) :
    Nat.card {x // Reach K (10 * σ) z (f x)} ≤ 128 ^ Nat.card ι := by
  let S := {x // Reach K (10 * σ) z (f x)}
  let v (x : S) := x.property.choose
  have mem x : v x ∈ K := x.property.choose_spec.1
  let u x := z.1 - (f x.val).1 - (v x).1
  have size (x : S) : ‖u x‖ ≤ 63 * (σ / 4) :=
    x.property.choose_spec.2.trans (by linarith)
  obtain ⟨t, ht⟩ := tile u (by positivity) size
  have inj : Function.Injective t := by
    intro x y e
    refine Subtype.ext (space _ _ ⟨v y - v x, K.sub_mem (mem y) (mem x), ?_⟩)
    rw [Prod.fst_sub, show (f x.val).1 - (f y.val).1 - ((v y).1 - (v x).1) =
      u y - u x by unfold u; abel]
    exact ht y x e.symm
  simpa [Nat.card_fun] using Nat.card_le_card_of_injective t inj

/-- Fraction missing bounded below for the uniform shift pool.

Partition into tiles. A tile of the cloud injects by translation to
the inner half of the cloud. Every point there and its translate by
the separating period are still in the cloud and one of them misses.
-/
lemma overlap [IsML J] (pos : 0 < σ) (h : 0 < R)
    (sep : Separated J K A R σ) (x z : G ι B) :
    Nat.card (cloud J R) ≤ (128 ^ Nat.card ι * 2) *
      Nat.card {l : cloud J R // ¬ Reach K (10 * σ) (x + l.val) z} := by
  let P := cloud J R
  have : Nonempty P := cloud_nonempty h.le
  have : Finite P := cloud_finite
  obtain ⟨a, ha, bound, far⟩ := sep.period
  obtain ⟨t, ht⟩ := tile (fun b : P => b.val.1) (u := R / 8) (by positivity)
    (fun b => b.property.2.trans (by linarith))
  let S := {l : P // ¬ Reach K (10 * σ) (x + l.val) z}
  let r := Function.invFun t
  let d (b : P) := b.val - (r (t b)).val
  have small b : ‖(d b).1‖ ≤ R / 8 := ht _ _ (Function.invFun_eq ⟨b, rfl⟩).symm
  let add (f : Bool) : G ι B := if f then a else 0
  have fit (b : P) : ∃ f, ∃ s : S, s.val.val = d b + add f := by
    have mem : d b ∈ J := J.sub_mem b.property.1 (r (t b)).property.1
    by_cases e : Reach K (10 * σ) (x + d b) z
    · have h' : ‖(d b + a).1‖ ≤ R / 4 := (norm_add_le ..).trans (by linarith [small b])
      refine ⟨true, ⟨⟨d b + a, J.add_mem mem ha, h'⟩, ?_⟩, rfl⟩
      change ¬ Reach K _ (x + (d b + a)) z
      rw [← add_assoc]
      intro g
      obtain ⟨w, hw, k⟩ := g.chain e.symm
      rw [Prod.fst_add, add_sub_cancel_left] at k
      linarith [far w hw]
    · exact ⟨false, ⟨⟨d b, mem, (small b).trans (by linarith)⟩, e⟩, (add_zero _).symm⟩
  choose f s hs using fit
  let j b := ((t b, f b), s b)
  have inj : Function.Injective j := by
    intro u v e
    obtain ⟨e, g⟩ := Prod.mk.inj e
    obtain ⟨e, k⟩ := Prod.mk.inj e
    have h := hs u
    rw [g, hs, k, add_left_inj] at h
    unfold d at h
    rw [e, sub_left_inj] at h
    exact Subtype.ext h.symm
  simpa [Nat.card_prod, Nat.card_fun] using Nat.card_le_card_of_injective j inj

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
