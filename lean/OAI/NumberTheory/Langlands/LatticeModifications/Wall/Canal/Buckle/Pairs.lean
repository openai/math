module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Light

/-!
# Matched pairs separating a finite partition of the labels
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Buckle

open Topology.Langlands

open AG AG.Space

open Plaques Set Filter _root_.Topology Setting
variable {R : Roster} {D : Setting R}

private lemma pair_clear {U : Subgroup R.JAll} {O : Set R.JAll}
    {c : Set D.D} (m : ℤ) (hc : c ∈ D.plaques.large)
    (hf : Fixed U c) (hi : Independent (O \ U) c) :
    (Dye.one m c).Clear U O where
  disjoint e := (e (Subsingleton.elim ..)).elim
  large _ := hc
  fixed _ := hf
  indep := by simpa [Dye.one, iUnion_const]

private lemma pair_reads (U : Subgroup R.JAll) (c : Set D.D) (m δ : ℤ) :
    (Dye.one (m + δ) c).Reads 1 δ some (Dye.one m (flood U c)) U where
  mass := rfl
  cut := by rintro ⟨⟩; simp [Dye.one, iUnion_const]

private lemma flood_large {U : Subgroup R.JAll} {c : Set D.D}
    (h : IsCO U) (hc : c ∈ D.plaques.large) :
    flood U c ∈ D.plaques.large := by
  let P : Plaques R.JAll D.D := { D.plaques with
    small := D.plaques.large
    ring := D.plaques.alg.isSetRing
    sub := le_rfl
    mono := fun hs _ _ => hs
    trans_small := D.plaques.trans }
  exact flood_small (P := P) h.isCompact hc

private lemma keysAnti : Antitone R.keystone :=
  fun _ _ h _ hu i hi => J.congruence_anti h (hu i hi)

-- As in Lamp.patrol; keep the imports light.
private lemma pair_patrol (a t : ℕ) : Patrol (R.keystone t) (R.border a) where
  sub := R.keystone_border a t
  stable {i} hi {j} hj {k} hk := by
    rw [← inv_inv (i * j * k), mul_inv_rev]
    exact R.inv_border a (R.mul_border a ((R.keystone t).inv_mem hk)
      (R.inv_border a (R.mul_border a hi hj)))

variable [R.Valid]

private lemma eventually_fixed {c : Set D.D} (hc : c ∈ D.plaques.large) :
    ∀ᶠ q : Eon in atTop, Fixed (R.keystone q.t) c := by
  suffices h : ∃ t, Fixed (R.keystone t) c by
    obtain ⟨t, h⟩ := h
    filter_upwards [eventually_ge_atTop (⟨t + 1, 1, 1⟩ : Eon)] with q hq
    exact fun j hj => h j (keysAnti ((Nat.le_add_right t 1).trans hq.1) hj)
  by_contra! h
  simp only [Fixed, not_forall] at h
  choose j hj hj' using h
  have ht : Tendsto j atTop (𝓝 1) := by
    refine tendsto_pi_nhds.mpr fun i =>
      (J.hasBasis_congruence ..).tendsto_right_iff.mpr fun n _ => ?_
    filter_upwards [eventually_ge_atTop n] with t h
    exact J.congruence_anti h (hj t i trivial)
  obtain ⟨t, e⟩ := (ht.eventually (D.plaques.smooth hc)).exists
  exact hj' t e

/-- Supply low/high dye pairs. Every sector in the low band times
every label is hit by some low dye whose hit refines the partition. -/
lemma pairs (hp : D.Portrait) {ι : Type} [Finite ι] {f : D.Stone → ι}
    (hf : ∀ i, IsClopen (f ⁻¹' {i})) (a : ℕ) :
    ∀ᶠ q : Eon in atTop, ∀ b t : ℕ, q.t ≤ t → ∀ δ : ℤ,
      ∃ (μ : Type) (_ : Finite μ) (x y : μ → D.Dye Unit),
        (∀ j, (x j).Clear (R.keystone q.t) (R.border a) ∧
          (y j).Clear (R.keystone t) (R.border b) ∧
          (y j).Reads 1 δ some (x j) (R.keystone q.t)) ∧
        ∀ m ∈ R.band a, ∀ d, ∃ j, (x j).mass = m ∧
          d ∈ (x j).hit () ∧ ∀ e ∈ (x j).hit (), f e = f d := by
  let c i := D.plaques.diagram ⁻¹' (f ⁻¹' {i})
  have hc i : c i ∈ D.plaques.large := D.plaques.diagram_preimage_mem (hf i)
  filter_upwards [eventually_all.mpr fun i => eventually_fixed (hc i)] with q fixed b t ht δ
  have le := keysAnti (R := R) ht
  obtain ⟨k, s, hs, -, cov⟩ := hp _ (R.isCO_keystone t) _
    ((R.compact_border a).union (R.compact_border b))
    (by rintro j (h | h) i <;> exact (h i).2)
  refine ⟨↥(R.band a) × ι × Fin k, inferInstance,
    fun (m, i, l) => Dye.one m (flood (R.keystone q.t) (c i ∩ s l)),
    fun (m, i, l) => Dye.one (m + δ) (c i ∩ s l), ?_, ?_⟩
  · rintro ⟨m, i, l⟩
    have hl := D.plaques.alg.inter_mem (hc i) (hs l).1
    have hi : Independent ((R.border a ∪ R.border b) \ R.keystone t) (c i ∩ s l) :=
      fun j h => ((hs l).2.2 j h).mono inter_subset_right (preimage_mono inter_subset_right)
    have fx : Fixed (R.keystone t) (c i ∩ s l) := by
      intro j h
      rw [preimage_inter, fixed i j (le h), (hs l).2.1 j h]
    exact ⟨pair_clear _ (flood_large (R.isCO_keystone _) hl) (fixed_flood _ _)
        ((pair_patrol a q.t).indep_flood le (fun j h => hi j ⟨.inl h.1, h.2⟩)),
      pair_clear _ hl fx (fun j h => hi j ⟨.inr h.1, h.2⟩),
      pair_reads ..⟩
  · intro m hm d
    let i := f d
    have e : D.plaques.extend (c i) = f ⁻¹' {i} :=
      D.plaques.extend_preimage_diagram (hf i)
    have h : d ∈ ⋃ l, D.plaques.extend (c i ∩ s l) := by
      rw [← D.plaques.extend_iUnion, ← inter_iUnion, cov, inter_univ, e]
      exact rfl
    obtain ⟨l, hl⟩ := mem_iUnion.mp h
    refine ⟨(⟨m, hm⟩, i, l), rfl, D.plaques.extend_subset (subset_flood ..) hl, fun _ hu => ?_⟩
    exact Set.ext_iff.mp e _ |>.mp
      (D.plaques.extend_subset ((fixed i).flood_sub inter_subset_left) hu)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Buckle
