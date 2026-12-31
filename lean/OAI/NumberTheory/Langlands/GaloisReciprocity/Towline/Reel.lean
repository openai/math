module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP.Tower
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Towline.Shelf
import OAI.NumberTheory.Langlands.DiscriminantBound
import OAI.NumberTheory.Langlands.GaloisReciprocity.Towline.Dial
import OAI.NumberTheory.Langlands.FrobeniusLabel
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Gain

/-!
# Trials on normalized rows
-/

noncomputable section


namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Towline

open ArithmeticGeometry.Langlands

open Real Filter _root_.NumberField
open Propagation WeightMonodromy
open FinPlace (ratEquiv)

-- As in WeightMonodromy.Incidence.Packets.Harbor
private lemma label (K : GField) (w : FinPlace K)
    (hu : (ratEquiv.symm w.p).Unram K) :
    ∃ σ : AbsGal ℚ,
      K.proj (σ * (ratEquiv.symm w.p).aFrob * σ⁻¹) = w.arFrob ℚ := by
  have h : LField.of (ClosureHom.id ℚ) ≤ K.toLField := by
    apply le_trans _ (LField.of_base _).le
    rw [LField.of_le_of]
    exact fun τ _ => ⟨τ, ClosureHom.id_galMap_apply _⟩
  have hx : (ratEquiv.symm (ratEquiv.symm w.p).p).Unram K := by simpa
  obtain ⟨σ, he⟩ := (FinPlace.frobenius_label_iff (K := K) h _ hx (w.arFrob ℚ)).mp
    ⟨w, FinPlace.p_injective (by simp [FinPlace.p_restrict]), by simp⟩
  rw [ClosureHom.id_galMap_apply] at he
  exact ⟨σ, he⟩

private lemma discr (F : GField) :
    |PNT.logRD F| = log (rootDiscr F) := by
  have h : (0 : ℝ) < |(NumberField.discr F : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero _))
  rw [abs_of_nonneg (PNT.logRD_nonneg _), rootDiscr_def, Int.cast_abs, log_rpow h, mul_comm,
    PNT.logRD, div_eq_mul_inv]

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  (c : Codec E K) (R : Rows (AbsGal ℚ) K)
  (x : FinPlace ℚ → 𝓞 E)

open LT Word

private def trial (t W : ℝ) (n : ℕ) (F : GField)
    (χ : Word K n →+ UnitAddCircle) : Trial where
  t := t+1
  n := W
  m := CP.room t W
  δ := 1/t
  K := F
  Y := R.ι → Word K n
  b g := redVec n (R.col (CP.lift g))
  χ h :=
    { toFun := fun y => χ (redVec n (R.row (CP.lift h)) ⬝ᵥ y)
      map_zero' := by simp
      map_add' := by simp [dotProduct_add] }
  phase p := χ (c.red n (x (ratEquiv.symm p)))

public theorem reel {b : Set (FinPlace ℚ)} (T : CP.Tower R b)
    (finite : b.Finite) {w} (h : CP.House c R b w) :
    Shelf w ((E →+* ℂ) × Bool) := by
  choose! val coeff size using h
  obtain ⟨U,bad⟩ := (finite.image (fun p => log p.q)).bddAbove
  let S := (finite.image FinPlace.p).toFinset
  have good p (h : p ∉ S) : ratEquiv.symm p ∉ b :=
    fun e => h (Set.Finite.mem_toFinset _ |>.mpr ⟨_, e, by simp⟩)
  let A := Nat.card R.ι * (Module.finrank ℚ E * log c.base)
  obtain ⟨D, hD, C, hC, trials⟩ := shell c
  let B := 1 + (|A| + |T.factor|) * (D+1)
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨S,B,hB,C,hC,?_⟩
  obtain ⟨P,dials⟩ := eventually_atTop.mp trials
  filter_upwards [sizes, eventually_gt_atTop U, eventually_ge_atTop 1,
    tendsto_sqrt_atTop.eventually (eventually_ge_atTop P)] with t g high ht bound W wt
  obtain ⟨lo,hi⟩ := g W wt
  obtain ⟨n, nn, χ, test⟩ := dials _ (bound.trans lo) W hi
  let F := T.field n
  have pos : 0 < 1/t := by positivity
  refine ⟨fun i => trial c R val t W n F (χ i), fun i => ?_, by
    intro p hp
    have ok : p ∉ b := fun hb => (high.trans_le hp).not_ge (bad ⟨p,hb,rfl⟩)
    have e : ratEquiv.symm p.p = p := ratEquiv.symm_apply_apply _
    specialize test (val (ratEquiv.symm p.p))
    rw [← size _ ok, ← show val (ratEquiv.symm p.p) = val p from congrArg _ e]
    exact ⟨test.1, fun v => test.2 v.1 v.2⟩⟩
  have cost : (|A| + |T.factor|) * (n+1) ≤ B*W := by
    unfold B
    rw [add_mul 1, mul_assoc]
    apply le_add_of_nonneg_of_le (by linarith)
    gcongr
    linarith
  have rd : |PNT.logRD F| ≤ B*W := by
    rw [discr]
    exact (T.rd n).trans (le_trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg A))) (by positivity)) cost)
  refine ⟨⟨?_,?_,?_,?_,pos⟩, rfl,rfl,rfl,rfl,rd⟩
  · exact fun v hv => T.unram n _ (good v.p hv) v v.restrict_rat
  · intro v hv g
    change FinPlace F at v
    change F.G at g
    change χ i (redVec n (R.row (CP.lift (v.arFrob ℚ * g))) ⬝ᵥ
      redVec n (R.col (CP.lift g))) = χ i (c.red n (val (ratEquiv.symm v.p)))
    have ok := good v.p hv
    obtain ⟨σ,e⟩ := label F v (T.unram n _ ok)
    let q := ratEquiv.symm v.p
    have z : R.coeff q.aFrob = _ := coeff q ok
    have cov : CP.Covers R n F := T.covers n
    have l : R.Congr n (CP.lift (v.arFrob ℚ * g) * (CP.lift g)⁻¹)
        (σ * q.aFrob * σ⁻¹) := by
      apply cov
      rw [map_mul, map_inv, CP.proj, CP.proj, mul_inv_cancel_right]
      exact e.symm
    rw [R.dot_red, l.coeff, R.coeff_comm, inv_mul_cancel_left, z, (global_red ..).eq]
  · change log (Nat.card (R.ι → Word K n)) ≤ B * W
    rw [Nat.card_fun, Nat.cast_pow, c.card, log_pow, log_pow, log_pow]
    calc
      _ = A * n := by unfold A; ring
      _ ≤ _ := le_trans (mul_le_mul
        ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))) (by linarith)
        (by positivity) (by positivity)) cost
  · exact ((div_le_one (by linarith : 0 < W)).mpr hi).trans hB

end OAI.NumberTheory.Langlands.GaloisReciprocity.Towline
