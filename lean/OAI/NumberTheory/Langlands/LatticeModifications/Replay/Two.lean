module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Last
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Seat
import OAI.NumberTheory.Langlands.Price.Rank
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Price.D

/-! # Two positive cells suffice -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open CategoryTheory Limits UpperHalfPlane
open ArithmeticGeometry.Langlands.Slot Sweep

variable {C : TriCat.{0}}

public lemma r_tail (P : Price C) {p q : ℝ} (h : p+1 ≤ q) (U : C) :
    P.r p U ≤ P.mass (P.lower q U) :=
  ((le_abs_self _).trans (abs_turnIm_le _ _)).trans ((P.norm_Z_le_mass _).trans (by
    rw [P.mass_piece (by linarith : p ≤ p+1)]
    exact (sub_le_self _ (P.mass_nonneg _)).trans (P.monotone_mass_lower U h)))

lemma defect (P : Price C) {p η : ℝ} {A B D T U W V₁ : C}
    {f : A ⟶ V₁} {g : V₁ ⟶ T} {h : T ⟶ B} {k : B ⟶ D}
    {d : D ⟶ U} {b : U ⟶ W}
    (t : C.tri f g) (s : C.tri h k) (u : C.tri d b)
    (x : P.High p A) (y : P.High p T)
    (cone : P.mass (P.lower (p+1+1) W) ≤ η) :
    P.r p B ≤ P.rk p (g ≫ h) + P.rk p (k ≫ d) + η ∧
    P.r p U ≤ P.rk p (k ≫ d) + η := by
  rw [P.rk_comp_of_high t x, P.rk_comp_of_high s y]
  constructor
  · obtain ⟨_,a,v⟩ := C.fiber d
    have e := v.susp u
    have le := P.rk_le_source p a
    rw [← P.r_susp e] at le
    linarith [le.trans ((r_tail P le_rfl _).trans cone),
      P.rk_add p s, P.rk_le_target p k, P.rk_add p v]
  · rw [← P.rk_add p u]
    gcongr
    exact (P.rk_le_target p b).trans ((r_tail P (by linarith) _).trans cone)

variable {R : Route}

/-- Right presentation on the last edge from a positive cell approximation.
Use with the two low cells of a longer complex, or with `A = 0`.
`D` approximates `U` in low phases (high cohomological degrees).
The error is tested also at a single width. -/
public lemma Runs.twoCells {K δ η : ℝ} {E : R.LastEdge}
    (run : Runs R 0 E K δ) (small : δ ≤ 1/32)
    (law : LensLaw R.G (R.X 1)) {V₀ V₁ A T D U W : (R.X 1).Act}
    (t : (R.X 1).Act.ext A V₁ T) (s : (R.X 1).Act.ext T V₀ D)
    (u : (R.X 1).Act.ext D U W)
    (a : ((R.X 1).P I).Ge (-1/8) A)
    (y : ((R.X 1).P I).Ge (-1/8) T)
    (z : (R.X 1).Q.High (-1/2) ((lens R.G (R.X 1) 0).obj T))
    (cone : let P := (R.X 1).P I; P.mass (P.lower (19/10) W) ≤ η/2)
    (eval : (R.X 1).Q.r (-1/2) ((lens R.G (R.X 1) 0).obj W) ≤ η) :
    TwoCells E R.f η U V₀ V₁ := by
  obtain ⟨f,g,t⟩ := t; obtain ⟨h,k,s⟩ := s; obtain ⟨d,b,u⟩ := u
  have hf : R.f ≤ -7/32 := by unfold Route.f; linarith [R.base_high]
  let P := (R.X 1).P I; let Q := (R.X 0).P I
  have m : ∀ X, Q.mass (E.S.obj X) ≤ 2 * P.mass X := fun X =>
    (run.glove.mass 0 (Nat.zero_le _) X).trans (mul_le_mul_of_nonneg_right
      (by linarith) (P.mass_nonneg X))
  have phase : P.Sends Q E.S δ := run.glove.phase 0 (Nat.zero_le _)
  have w : Q.mass (Q.lower (R.f+1+1) (E.S.obj W)) ≤ η :=
    (map_tail run.exactS (fun _ h => phase.ge (P.high_ge h) (by linarith))
      (by norm_num) m cone).trans (by linarith)
  refine ⟨g ≫ h, k ≫ d, by rw [Category.assoc, ← Category.assoc h, s.comp, zero_comp, comp_zero],
    ?_⟩
  obtain ⟨e₁,e₂⟩ := defect Q (run.exactS t) (run.exactS s) (run.exactS u)
    (phase.ge a (by linarith)) (phase.ge y (by linarith)) w
  rw [E.S.map_comp, E.S.map_comp]
  refine ⟨e₁,e₂,?_⟩
  rw [Functor.map_comp, (R.X 1).Q.rk_comp_of_high (law.exact 0 s) z,
    ← (R.X 1).Q.rk_add _ (law.exact 0 u)]
  exact add_le_add le_rfl (((R.X 1).Q.rk_le_target ..).trans eval)

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
