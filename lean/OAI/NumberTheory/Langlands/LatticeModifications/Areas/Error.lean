module

public import OAI.NumberTheory.Langlands.LatticeModifications.Areas.Jet
public import OAI.NumberTheory.Langlands.LatticeModifications.Vol.Formula

/-! # Jet rank error -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Areas
open MeasureTheory Filter Topology

section Cube

variable {A : Type} [Fintype A]

def cube (z : A →₀ ℕ) : Set (A → ℝ) :=
  Set.univ.pi fun i => Set.Ico (z i) (z i + 1)

def boxes (S : Set (A →₀ ℕ)) := ⋃ z : S, cube z.val

def corner (x : A → ℝ) : A →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => ⌊x i⌋₊

lemma corner_eq {x : A → ℝ} {z} (hx : x ∈ cube z) : corner x = z := by
  ext i
  simpa [corner] using
    (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans (hx i trivial).1)).mpr (hx i trivial)

lemma boxes_vol (S : Set (A →₀ ℕ)) [Finite S] : volume (boxes S) = Nat.card S := by
  let := Fintype.ofFinite S
  have v (z : A →₀ ℕ) : volume (cube z) = 1 := by
    rw [cube]
    refine (Real.volume_pi_Ico (a:=fun i => z i) (b:=fun i => z i + 1)).trans ?_
    simp
  rw [boxes, measure_iUnion,tsum_fintype]
  · simp [v,Nat.card_eq_fintype_card]
  · exact fun _ _ h => Set.disjoint_left.mpr fun _ hx hy =>
      h (Subtype.ext ((corner_eq hx).symm.trans (corner_eq hy)))
  · exact fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Ico

end Cube

variable {H : Type} [Fintype H] (d : H → ℕ) (w : H → ℝ)

def cost (i : Axis d) := w i.1

/-- eq:jet-simplex. -/
def mainTerm (t : ℝ) :=
  t ^ (∑ h, d h) / ((∑ h, d h).factorial * ∏ h, w h ^ d h)

lemma volume_mainTerm (hw : ∀ h, 0 < w h) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (Vol.region (cost d w) t) = mainTerm d w t := by
  have h := Vol.integral_monomial (w:=cost d w) (fun _ => hw _) ht (fun _ => 0)
  simpa [Vol.dp_real,Fintype.prod_sigma,Fintype.sum_sigma,cost,mainTerm,div_mul_eq_div_mul_one_div] using h

lemma weight_eq (z : JetExp d) :
    weight w (deg d z) = ∑ i, cost d w i * z i := by
  simp [Fintype.sum_sigma,cost,weight,deg,Finset.mul_sum]

lemma lower (hw : ∀ h, 0 < w h) {t u : ℝ} (ht : t < u) :
    Vol.region (cost d w) t ⊆ boxes (region d w u) := by
  intro x hx
  have h : x ∈ cube (corner x) := fun i _ =>
    (Nat.floor_eq_iff (hx.1 i)).mp (by simp [corner])
  have hc : corner x ∈ region d w u := by
    change weight w _ < _
    rw [weight_eq]
    exact lt_of_le_of_lt (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (h i trivial).1 (hw _).le) (lt_of_le_of_lt hx.2 ht)
  exact Set.mem_iUnion.mpr ⟨⟨_,hc⟩,h⟩

lemma upper (hw : ∀ h, 0 < w h) (u : ℝ) :
    boxes (region d w u) ⊆ Vol.region (cost d w) (u + ∑ h, d h * w h) := by
  intro x hx
  obtain ⟨⟨z,hz⟩,h⟩ := Set.mem_iUnion.mp hx
  refine ⟨fun i => (Nat.cast_nonneg _).trans (h i trivial).1, ?_⟩
  calc
    _ ≤ ∑ i, cost d w i * (z i + (1:ℝ)) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (h i trivial).2.le (hw _).le
    _ ≤ _ := by
      simp only [mul_add,mul_one,Finset.sum_add_distrib,← weight_eq]
      apply add_le_add (show weight w (deg d z) < u from hz).le
      simp [Fintype.sum_sigma,cost]

/-- Sandwich (hence requested absolute error) for jet rank. -/
theorem jet_error (k : Type) [Field k] (b : H → ℕ) (u : ℝ)
    (hd : ∀ h, 0 < d h) (hw : ∀ h, 0 < w h)
    (hu : ∀ h, u ≤ w h * (b h + (1 : ℝ))) (hn : 0 ≤ u)
    (hpos : 0 < ∑ h, d h) :
    (Module.finrank k (jet k d b w u).range : ℝ) ∈ Set.Icc
      (mainTerm d w u) (mainTerm d w (u + ∑ h, d h * w h)) := by
  let S := region d w u
  have e : slice d b w u = S := full_slice d b w u hw hu
  rw [rank_slice k d b w u hd hw,e]
  have : Finite S := by rw [← e]; infer_instance
  have v : volume.real (boxes S) = Nat.card S := by
    simp [Measure.real,boxes_vol]
  constructor
  · rcases hn.eq_or_lt with rfl | hu
    · simp [mainTerm,zero_pow hpos.ne']
    have h : Continuous (mainTerm d w) := by unfold mainTerm; fun_prop
    apply le_of_tendsto (h.tendsto u |>.mono_left (nhdsWithin_le_nhds (s:=Set.Iio u)))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hu)] with t ht ht'
    rw [← volume_mainTerm d w hw (show 0 < t from ht').le, ← v]
    exact measureReal_mono (lower d w hw ht) (by rw [boxes_vol S]; simp)
  · rw [← v, ← volume_mainTerm d w hw (add_nonneg hn
      (Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (hw _).le)))]
    exact measureReal_mono (upper d w hw u)
      (Vol.isCompact_region (fun _ => hw _) _).measure_lt_top.ne

end OAI.NumberTheory.Langlands.LatticeModifications.Areas
