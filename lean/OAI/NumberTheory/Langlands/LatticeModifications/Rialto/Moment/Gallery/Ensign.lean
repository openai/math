module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment.Gallery
public import OAI.NumberTheory.Langlands.LatticeModifications.Pennant
import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Util

/-!
# Canopy from the peak pennant
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment

open Wall AG

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]

open Tangent
open MvPolynomial

namespace Gallery

lemma speed_pos (f : Fan S) (i) : 0 < f.speed i := by
  unfold Fan.speed
  positivity

private def axisWidth (S : Shape R) (j : S.Panel) := S.signed (Pi.single j (1:ℝ))

private def rod (f : Fan S) : Plane S.Panel :=
  f.pennant ver (fun j => line (axisWidth S j, 0))

private def lead (f : Fan S) :=
  ∏ i, f.speed i ^ S.panelDim i

private lemma poly_homogeneous {ι : Type} {x y : Plane ι}
    (hx : IsHomogeneous x 1) (hy : IsHomogeneous y 1) (r) :
    IsHomogeneous (poly r x y) r := by
  rw [← mem_homogeneousSubmodule]
  refine Submodule.sum_mem _ (fun j hj => ?_)
  have le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  change IsHomogeneous _ _
  simpa [Nat.add_sub_of_le le] using (hx.pow j).mul ((hx.add hy).pow (r - j))

private lemma poly_zero {T : Type*} [CommRing T] (y : T) (r) :
    poly r 0 y = y ^ r := by
  rw [poly, Finset.sum_eq_single 0]
  · simp
  · intro j _ ne; simp [ne]
  · simp

private lemma upright (f : Fan S) :
    Upright (S.dim + 1) ((lead f)⁻¹ • rod f) := by
  constructor
  · refine (homogeneousSubmodule _ _ _).smul_mem _ ?_
    rw [← S.sum_panelDim, Nat.add_comm, mem_homogeneousSubmodule, rod, Fan.pennant]
    exact homogeneous_ver.mul (IsHomogeneous.prod _ _ _ (fun i _ =>
      poly_homogeneous (homogeneous_line _)
        ((homogeneousSubmodule _ _ _).smul_mem _ homogeneous_ver) _))
  · have e (j) : readout (0 : S.Panel → Plane S.Panel) ver
        (line (axisWidth S j, 0)) = 0 := by rw [line_apply]; simp
    have ne : lead f ≠ 0 :=
      (Finset.prod_pos (fun i _ => pow_pos (speed_pos f i) _)).ne'
    rw [map_smul, rod, Fan.map_pennant]
    simp only [e, readout_ver, Fan.pennant, poly_zero, smul_pow]
    have : ∏ i, f.speed i ^ S.panelDim i • (ver : Plane S.Panel) ^ S.panelDim i =
        lead f • ver ^ S.dim := by
      simp [Algebra.smul_def, lead, Finset.prod_mul_distrib,
        ← Finset.prod_pow_eq_pow_sum, ← S.sum_panelDim]
    rw [this, mul_smul_comm, inv_smul_smul₀ ne, pow_succ']

private def spoke (u : S.Panel → σ → ℝ) (j : S.Panel) : σ → ℝ :=
  ∑ i, axisWidth S j i • u i

private def signal (f : Fan S) (u : S.Panel → σ → ℝ) (w : σ → ℝ) :=
  f.pennant (SymmetricAlgebra.ι ℝ _ w)
    (fun j => SymmetricAlgebra.ι ℝ _ (spoke u j))

omit [Finite σ] in
private lemma spoke_class {Q : Counter S σ} {u} (hu : Aligned Q u) (j) :
    Q.L (spoke u j) = Q.M.hrz (axisWidth S j) := by
  have : ∑ i, axisWidth S j i • Regalia.kronecker i = axisWidth S j := by
    classical
    ext
    simp [Regalia.kronecker]
  rw [← congrArg Q.M.hrz this]
  simp [spoke, hu _]

private lemma received {Q : Counter S σ} {f : Fan S} {u w}
    (h : Q.Vanishes (signal f u w)) : Canopy Q u w S.dim := by
  refine ⟨_, upright f, ?_⟩
  rw [map_smul]
  apply (Q.desk.nullIdeal _).smul_of_tower_mem
  change Q.desk.ZeroOn _ _
  rw [rod, Fan.map_pennant]
  have spokes (j) : readout (xx Q u) (ww Q w) (line (axisWidth S j, 0)) =
      Q.desk.deriv (Q.hor (spoke u j)) := by
    rw [line_apply]
    simp [spoke, xx, ← partialLine_apply]
  simpa only [Counter.Vanishes, signal, Fan.map_pennant, Counter.hMark_ι, Counter.sign_mark,
    readout_ver, spokes] using! h

variable {A : Ordnance S} {f : Fan S} {F : A.Fort f}
variable {d : Dial S σ} {t : ℝ} {u : S.Panel → σ → ℝ}

omit [Finite σ] in
private lemma sends {X : A.PeakBody f} (hp : X.Pennant) (hu : d.Lifts u) (t : ℝ) :
    (counter d t X).Rubbed (signal f (inlet ∘ u) (highKnob t)) := by
  let Q := counter d t X
  let cols (j) := Q.hor (spoke (inlet ∘ u) j)
  have penny := hp Q.Measured
    (Q.H.rangeRestrict (Q.hor (highKnob t))) (fun j => Q.H.rangeRestrict (cols j))
    ((Q.H_hor _).trans (xi ..)) (fun _ =>
      (Q.H_hor _).trans (spoke_class (aligned _ t X hu) _))
  unfold Counter.Rubbed
  simp only [signal, Fan.map_pennant, Counter.hMark_ι, Counter.color_mark]
  exact penny

open Filter

private def band (d : Dial S σ) (t : ℝ) (F : A.Fort f) :=
  F.bunker.battalion (fun i => (counter d t (F.X i)).L)

omit [Finite σ] in
private lemma rich (g : Funds d t F) (solid : F.Solid) (hd : d.Valid) :
    (band d t F).Rich := by
  refine solid.policy.rich (fun i => g.healthy solid hd i) ?_
  intro i j r hr x
  obtain ⟨b, rfl⟩ := hr
  exact pull d t b _

lemma Funds.canopy (g : Funds d t F) (solid : F.Solid) (hd : d.Valid) (hu : d.Lifts u)
    (sound : Counter.Battalion.SoundDzeroAPI.{1}) (pennant : ∀ i, (F.X i).Pennant) :
    ∀ᶠ i in F.bunker.skyfilter,
      Canopy (counter d t (F.X i)) (inlet ∘ u) (highKnob t) S.dim := by
  obtain ⟨i⟩ := solid.policy.inhabited
  have ev := @Bunker.eventually_vanishes _ _ _ _ sound F.bunker
    (fun j => (counter d t (F.X j)).L) (rich g solid hd) i _
      (sends (pennant i) hu t)
  exact ev.mono fun _ h => received h

end Gallery
end OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment
