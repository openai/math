module

public import OAI.NumberTheory.RankCircuits.Analytic.DES.Merge
public import OAI.NumberTheory.RankCircuits.Analytic.DES.Pairs

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Tally
open scoped BigOperators

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  {S : Scene} {P : Setup F S}

def recolor (σ : Gal(K/ℚ)) (x : Batch P K) : Batch P K :=
  let f := RingOfIntegers.mapRingHom σ.symm.toAlgHom.toRingHom
  have hi : Function.Injective f :=
    fun _ _ h => Subtype.ext (σ.symm.injective (congrArg Subtype.val h))
  { x with
    signal := fun a l => f (x.signal a l)
    inj := fun _ _ h => x.inj (funext fun l => hi (congrFun h l)) }

variable (ι : K →+* F)

lemma recolor_tag {x : Batch P K} {b : Band} {m : ℕ} (h : x.Tagged ι b m)
    (σ : Gal(K/ℚ)) :
    (recolor σ x).Tagged (paint ι σ) b m :=
  fun l => (h l).map σ.symm.toAlgHom.toRingHom _ (RingHom.ext fun _ =>
    congrArg ι (σ.apply_symm_apply _))

lemma recolor_cube {x : Batch P K} {w} (h : x.Cube w) (σ : Gal(K/ℚ)) :
    (recolor σ x).Cube w :=
  fun a l τ => h a l (τ.comp σ.symm.toAlgHom.toRingHom)

def prior (t : Finset ℝ) (j : ℝ) :=
  insert 0 (t.filter fun i => i < j)

/-- Sale conditions and packets throughout the profile. -/
structure Offered (b : ℝ → Band) (m : ℝ → ℕ) (x : ℝ → Batch P K)
    (c : ℝ → Cut) (t : Finset ℝ) (s w : ℝ) : Prop where
  pos : ∀ i ∈ t, 0 < i
  sorted : Ordered b (insert 0 t)
  ready : ∀ j ∈ t, Ready K b m (prior t j) j (c j) s w
  cube : ∀ i ∈ insert 0 t, (x i).Cube (w+i)
  tag : ∀ i ∈ insert 0 t, (x i).Tagged ι (b i) (m i)

variable {b : ℝ → Band} {m : ℝ → ℕ} {x : ℝ → Batch P K}
    {c : ℝ → Cut} {t : Finset ℝ} {s w : ℝ} {ι}

lemma Offered.drop {j} (h : Offered ι b m x c (insert j t) s w)
    (lt : ∀ i ∈ t, i < j) : Offered ι b m x c t s w where
  pos _ hi := h.pos _ (Finset.mem_insert_of_mem hi)
  sorted := h.sorted.subset (by simp)
  ready i hi := by
    simpa [prior,Finset.filter_insert, (lt i hi).not_gt]
      using h.ready i (Finset.mem_insert_of_mem hi)
  cube _ hi := h.cube _ (by rw [Finset.insert_comm]; exact Finset.mem_insert_of_mem hi)
  tag _ hi := h.tag _ (by rw [Finset.insert_comm]; exact Finset.mem_insert_of_mem hi)

variable [IsGalois ℚ K] [Laws P] [Rebates P] [Spectrum.WAPI]

def tray (s w : ℝ) (x : ℝ → Batch P K) (t : Finset ℝ) :=
  point s (x 0) + ∑ i ∈ t, (point s (x i) + s * paid K w i)

lemma Offered.build (h : Offered ι b m x c t s w) (σ : ℝ → Gal(K/ℚ)) :
    ∃ z : Batch P K,
      z.Cube w ∧
      (∀ i ∈ insert 0 t, z.Tagged (paint ι (σ i)) (b i) (m i)) ∧
      point s z ≤ tray s w x t -
        ∑ p ∈ pairs (insert 0 t), m p.1 * (m p.2 : ℝ) *
          saving ι (c p.2) (b p.1) (b p.2) (σ p.1) (σ p.2) := by
  induction t using Finset.induction_on_max with
  | empty =>
    refine ⟨recolor (σ 0) (x 0), recolor_cube ?_ _, ?_, ?_⟩
    · simpa using h.cube 0 (by simp)
    · simp only [Finset.insert_empty, Finset.mem_singleton, forall_eq]
      exact recolor_tag ι (h.tag 0 (by simp)) _
    simp only [tray, Finset.insert_empty, pairs_singleton, Finset.sum_empty, sub_zero, add_zero]
    exact le_rfl
  | insert j t lt ih =>
    obtain ⟨y,cy,ty,hy⟩ := ih (h.drop lt)
    have r := h.ready j (by simp)
    rw [prior, Finset.filter_insert, ite_eq_right (lt_irrefl j),
      Finset.filter_true_of_mem lt] at r
    obtain ⟨z,cz,tz,hz⟩ := merge ι σ r y (recolor (σ j) (x j))
      cy (recolor_cube (h.cube j (by simp)) _) ty
      (recolor_tag ι (h.tag j (by simp)) _)
    rw [Finset.insert_comm (0:ℝ) j]
    refine ⟨z,cz,tz,hz.trans ?_⟩
    rw [show point s (recolor (σ j) (x j)) = point s (x j) from rfl]
    rw [pairs_add r.above, tray, Finset.sum_insert (show j ∉ t from fun e => (lt j e).false)]
    cash unfold [tray]

def south (m : ℕ) (b : Band) := m * b.mu

def spanU (b : ℝ → Band) (m : ℝ → ℕ) (t : Finset ℝ) :=
  ∑ i ∈ insert 0 t, south (m i) (b i)

def rate (K : Type) [Field K] [NumberField K] (b : ℝ → Band) (m : ℝ → ℕ) (t : Finset ℝ) :=
  spanU b m t / finrank ℚ K

variable [Harvest P]

lemma Offered.price (h : Offered ι b m x c t (rate K b m t) w)
    (σ : ℝ → Gal(K/ℚ)) :
    (∑ p ∈ pairs (insert 0 t), m p.1 * (m p.2 : ℝ) *
        saving ι (c p.2) (b p.1) (b p.2) (σ p.1) (σ p.2))
      ≤ tray (rate K b m t) w x t := by
  obtain ⟨z, _, tz, hz⟩ := h.build σ
  let e (i : ↥(insert 0 t : Finset ℝ)) : Entry K := ⟨σ i, b i, m i⟩
  have sep : Separate e := by
    intro i j ne _
    refine Set.disjoint_left.mpr fun a ha hb => ?_
    rcases lt_or_gt_of_ne (Subtype.coe_injective.ne ne) with lt|lt
    · exact (h.sorted.sep _ i.property _ j.property lt).not_gt (hb.1.trans ha.2)
    · exact (h.sorted.sep _ j.property _ i.property lt).not_gt (ha.1.trans hb.2)
  have g := Harvest.highSub z.desk ι e sep z.signal (fun i => tz i i.property)
  have : DeskTheory.mu e = rate K b m t := by
    unfold rate spanU
    rw [div_eq_inv_mul, ← Finset.sum_attach]
    rfl
  rw [this, z.desk.H_inj z.inj] at g
  cash [z.N_pos] unfold [point, Batch.e, Batch.h]

open Leaf

lemma Offered.price_avg (h : Offered ι b m x c t (rate K b m t) w)
    (q : ℝ → Prob (Gal(K/ℚ))) :
    (∑ p ∈ pairs (insert 0 t), m p.1 * (m p.2 : ℝ) *
      (q p.1).avg (fun σ => (q p.2).avg (saving ι (c p.2) (b p.1) (b p.2) σ)))
      ≤ tray (rate K b m t) w x t := by
  have g := mix_pairs (insert 0 t) q (fun i j σ τ =>
    -(m i * (m j : ℝ) * saving ι (c j) (b i) (b j) σ τ))
    (c := -tray _ _ _ _) (fun σ => by
      rw [Finset.sum_neg_distrib]
      exact neg_le_neg (h.price σ))
  simpa only [Prob.avg_neg, ← Prob.mul_avg, Finset.sum_neg_distrib, neg_le_neg_iff] using g

end OAI.NumberTheory.RankCircuits.DES
