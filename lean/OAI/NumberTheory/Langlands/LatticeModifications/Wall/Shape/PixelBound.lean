module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.CastJet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Osc.JetClose

/-!
# Atlas-distance bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {Q : Osc F} {m : ℕ∞} {ℓ : ℕ} {r δ : ℝ}

namespace Matrices

lemma Pole.eye {x : S.Matrices Q.WB} (hx : x.Pole r) (b i) :
    ‖x.eye b i‖ ≤ Real.exp r := by
  obtain ⟨(⟨i,j⟩|i),e,k,l⟩ := i <;> cases b
  · exact (hx.before i j).1 e k l
  · exact (hx.before i j).2 e k l
  · exact (hx.last i).1 e k l
  · exact (hx.last i).2 e k l

lemma Agrees.eye {x y : S.Matrices Q.WB} (h : x.Agrees y δ) (b i) :
    ‖x.eye b i - y.eye b i‖ ≤ Real.exp (-δ) := by
  obtain ⟨(⟨i,j⟩|i),e,k,l⟩ := i <;> cases b
  · exact (h.before i j).1 e k l
  · exact (h.before i j).2 e k l
  · exact (h.last i).1 e k l
  · exact (h.last i).2 e k l

lemma Pole.jetDeep {x : S.Matrices Q.WB} (hx : x.Pole r) (m b i) :
    Q.JetDeep ((x.merJet m).eye b i) (-r) := by
  rw [merJet,eye_map]
  exact Osc.jetDeep_pole (hx.eye b i)

lemma Agrees.jetDeep {x y : S.Matrices Q.WB} (h : x.Agrees y δ) (m b i) :
    Q.JetDeep ((x.merJet m).eye b i - (y.merJet m).eye b i) δ := by
  rw [merJet,merJet,eye_map,eye_map,← map_sub]
  exact Osc.jetDeep_mer (h.eye b i)

end Matrices

lemma pixel_bound (hr : 0 ≤ r) {x : S.Matrices Q.WB} (hx : x.Pole r) (i : S.camera ℓ) :
    Q.pn (S.pixel i (S.pod ℓ x)) ≤ Real.exp (r * R.p^ℓ) := by
  rw [pixel_castJet,castJet_pod]
  refine (hx.jetDeep ℓ _ _ _ _).trans (Real.exp_le_exp.mpr ?_)
  rw [neg_neg]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (Nat.one_le_cast.mpr (Nat.Prime.one_lt Fact.out).le) i.2.2.2.le) hr

lemma pixel_close (hr : 0 ≤ r) (hδ : 0 ≤ δ) {x y : S.Matrices Q.WB}
    (hx : x.Pole r) (h : x.Agrees y δ) (i : S.camera ℓ) :
    Q.pn (S.pixel i (S.pod ℓ x) - S.pixel i (S.pod ℓ y)) ≤ Real.exp (-(δ - r * R.p^ℓ)) := by
  rw [pixel_castJet,pixel_castJet,castJet_pod,castJet_pod]
  unfold Osc.pn
  rw [norm_sub_rev]
  have hy := (h.jetDeep ℓ i.1 i.2.1).neg
  rw [neg_sub] at hy
  exact hy.close_of_sub hr hδ (hx.jetDeep _ _ _) _ (ENat.natCast_lt_natCast.mpr i.2.2.2)

lemma jetAgrees_of_pixel (hr : 0 ≤ r) (hδ : 0 ≤ δ) {x : S.Matrices Q.WB}
    (hx : x.Pole r) {u : S.atlas ℓ Q.pool}
    (h : ∀ i, Q.pn (S.pixel i u - S.pixel i (S.pod ℓ x)) ≤ Real.exp (-δ)) :
    Matrices.JetAgrees Q (S.castJet Q ℓ u) (x.merJet ℓ) (δ / R.p^ℓ - r) := by
  simp only [pixel_castJet,castJet_pod] at h
  have key (i) :
      Q.JetDeep ((S.castJet Q ℓ u).eye false i - (x.merJet ℓ).eye false i)
        (δ / R.p^ℓ - r) :=
    Osc.JetClose.deep (fun j hj => h (false,i,⟨j,ENat.natCast_lt_natCast.mp hj⟩)) hr hδ
      (hx.jetDeep _ _ _)
  exact ⟨fun i j e k l => key ⟨.inl ⟨i,j⟩,e,k,l⟩,
    fun i e k l => key ⟨.inr i,e,k,l⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
