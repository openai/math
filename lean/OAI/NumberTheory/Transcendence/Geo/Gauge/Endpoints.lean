module

public import OAI.NumberTheory.Transcendence.Geo.Gauge.FinBasis
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Zigzag

/-! # Detecting endpoints by relative cohomology
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cell

open Groups Betti SFT

variable {K : Type} [Field K] (s : K →+* ℂ) {X D : SchFT K}

local notation "σ" => Sp.pt s

variable (f : D ⟶ X) (p q : base (Sp K) ⟶ D)

private lemma eval_pullB (a : (single X).HB σ ℚ 0) (x : D.pt σ) :
    value x (singleB σ ℚ 0 _ (pullB σ ℚ 0 (singleMap f) a)) =
      value (f.pt x) (singleB σ ℚ 0 _ a) := by
  rw [singleB_pullB]
  exact value_pull _ _ _

private lemma diff_eq
    (a : (single D).HB σ ℚ 0)
    (b : (single (base (Sp K))).HB σ ℚ 0) :
    b = pullB σ ℚ 0 (singleMap p - singleMap q) a ↔
      value (basePt σ) (singleB σ ℚ 0 _ b) =
        value (p.pt (basePt σ)) (singleB σ ℚ 0 _ a) -
        value (q.pt (basePt σ)) (singleB σ ℚ 0 _ a) := by
  rw [← eval_pullB, ← eval_pullB, ← map_sub, ← map_sub]
  unfold pullB
  rw [pullS_sub, LinearMap.sub_apply]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  exact (singleB σ ℚ 0 _).injective (value_ext fun x => by rw [basePt_unique x]; exact h)

/-- If endpoints on D are not joined in D but joined in X,
the relative degree-one system has a unit subquotient. -/
lemma unit_subquotient_pair [HBFinite]
    (hD : ¬ Joined (p.pt (basePt σ)) (q.pt (basePt σ)))
    (hX : Joined (f.pt (p.pt (basePt σ))) (f.pt (q.pt (basePt σ))))
    {m : Type} [DecidableEq m] [Fintype m] (b : (pair f).BBasis s 1 m) :
    (RSys.unit _ _).Subquotient ((pair f).gsys s 1 b) := by
  let U := single (base (Sp K))
  let a : U.BBasis s 0 Unit := unitBBasis s
  have ua : U.gsys s 0 a = _ := gsys_unit s a
  rw [← ua]
  let A := (single D).shift 1
  let c := A.finBBasis s 1
  let e := (single D).shiftB σ ℚ (show (1 : ℤ) + 0 = 1 from rfl)
  let g := pullB σ ℚ 0 (singleMap p - singleMap q) ∘ₗ e.toLinearMap
  have hg : (A.gsys s 1 c).IsHom (U.gsys s 0 a)
      (LinearMap.toMatrixOver (algebraMap ℚ ℂ) c a g) := by
    unfold g
    rw [LinearMap.toMatrixOver_comp _ _ ((single D).finBBasis s 0)]
    exact (isHom_gsys_pull s (singleMap p - singleMap q) ((single D).finBBasis s 0) a).comp
      (isHom_gsys_shift s (show (1 : ℤ) + 0 = 1 from rfl) c ((single D).finBBasis s 0))
  apply RSys.Subquotient.of_zigzag_linear (isHom_gsys_pull s (𝟙 _) a a) hg
    (isHom_gsys_pull s (πCone (singleMap f)) c b)
  · intro x
    classical
    let k := value (basePt σ) (singleB σ ℚ 0 _ x)
    obtain ⟨z,hz⟩ := exists_value (fun y => if Joined (p.pt (basePt σ)) y then k else 0)
      (fun _ _ h => if_congr ⟨(·.trans h),(·.trans h.symm)⟩ rfl rfl)
    refine ⟨e.symm ((singleB σ ℚ 0 _).symm z), ?_⟩
    unfold pullB
    rw [pullS_id]
    change x = pullB σ ℚ 0 (singleMap p - singleMap q) (e (e.symm _))
    rw [e.apply_symm_apply, diff_eq, LinearEquiv.apply_symm_apply,
      hz, hz, ite_eq_right hD, ite_eq_left (Joined.refl _), sub_zero]
  · intro x y hx hy
    have : δB σ ℚ (singleMap f) rfl (e y) = 0 := by
      change -(pullB σ ℚ 1 (πCone (singleMap f)) (e.symm (e y))) = 0
      rw [LinearEquiv.symm_apply_apply,hy,neg_zero]
    obtain ⟨z,hz⟩ := (exact_pullS_δS (SFT.anFunctor σ) ℚ (singleMap f) (show (0 : ℤ)+1 = 1 from rfl) _).mp this
    unfold pullB at hx
    rw [pullS_id, LinearMap.id_apply] at hx
    refine hx.trans (Eq.symm ((diff_eq s p q (e y) 0).mpr ?_))
    change pullB σ ℚ 0 (singleMap f) z = e y at hz
    rw [← hz, eval_pullB, eval_pullB, value_joined _ hX, sub_self, map_zero, map_zero]

end OAI.NumberTheory.Transcendence.Cell
