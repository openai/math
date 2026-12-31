module

public import OAI.NumberTheory.Langlands.LatticeModifications.Windlass.Line
public import OAI.NumberTheory.Langlands.LatticeModifications.Windlass.Splice
public import OAI.NumberTheory.Langlands.TeichmullerDigits
import OAI.NumberTheory.Langlands.WittVector.Unit

/-!
# Determinant interpretation at full Witt level
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windlass

open AG Wall Wall.Shape

variable {R : Roster} (S : Shape R) (i : R.I) (j : (S.profile i).Leg)

/-- Test on a ground-field algebra `A`. The cell uses full Witt
over the perfect core. The quotient determinant is evaluated in `A`
via projection from that core. -/
@[implicit_reducible] def residualCell (R : Roster) (A : R.Alg) : Cell where
  A := R.Jet ⊤ A
  K := Witt.Laurent R.p (R.Coord A)
  R := A
  t := R.tag ⊤ (0 : R.Coord A)
  ι := Witt.Laurent.of.comp JetRing.topEquiv.symm.toRingHom
  inj := by
    intro x y h
    apply JetRing.topEquiv.symm.injective
    exact Witt.Laurent.of_injective h
  u := Witt.Laurent.pu _ _
  invt := by simp [Ground.tag]
  ρ := (R.res₁ A).comp (JetRing.lower le_top)
  red := by simp [Ground.tag]; exact ZeroCast.eq_zero ..

abbrev Base (R : Roster) := WittVector R.p R.k

def baseMap (R : Roster) (A : R.Alg) : Base R →+* (residualCell R A).A :=
  JetRing.of.comp (WittVector.map (algebraMap R.k (R.Coord A)))

lemma base_splits (R : Roster) : SplitsOne (Base R) := by
  classical
  obtain ⟨x,h⟩ := Infinite.exists_notMem_finset ({0,1} : Finset R.k)
  simp at h
  let u := WittVector.teichmuller R.p x
  have hu : IsUnit u := (isUnit_iff_ne_zero.mpr h.1).map _
  have hv : IsUnit (1-u) := by
    rw [WittVector.isUnit_iff_coeff_zero]
    change IsUnit (WittVector.constantCoeff (1-u))
    rw [map_sub, map_one, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm h.2))
  exact ⟨hu.unit,hv.unit, add_sub_cancel _ _⟩

lemma residual_splits (R : Roster) (A : R.Alg) : SplitsOne (residualCell R A).A :=
  (base_splits R).map (baseMap R A)

variable {A : R.Alg}

lemma arrowEdge_residue (g : (S.gd ⊤).arr A) :
    Step.Edge.map (residualCell R A).ρ (residualCell R A).red (arrowEdge S i j g) =
    residueEdge S i j ((S.forgetMap le_top).arr.app g) :=
  Step.Edge.ext rfl rfl

/-- The actor's full edge, for a step matching this leg. -/
def fullEdge {d : Step R.n R.E} (h : d = step S i j) (g : (S.gd ⊤).arr A) :
    d.Edge (residualCell R A).t :=
  h.symm ▸ arrowEdge S i j g

lemma Bill.full_voice (b : Bill R.E) {d : Step R.n R.E} (h : d = step S i j)
    (g : (S.gd ⊤).arr A) :
    (b.voice d (Step.Edge.map (residualCell R A).ρ (residualCell R A).red
      (fullEdge S i j h g))).val =
    ((b.char S i j).pull (S.forgetMap le_top)).fn g := by
  subst d
  rw [fullEdge, arrowEdge_residue, Bill.voice_residue]
  rfl

variable {I : Type} [Fintype I] [DecidableEq I] {w : Weights R.n R.E I}
  (L : Reel w (Base R)) {s : Stroke R.n R.E} (h : s.step = step S i j)

/-- The level-one line carrying the rate formula really represents
the determinant computation at full level. In the basis presentation of
the expansion determinant, the line is specified by transitions on
full-level arrows: precisely the LHS. -/
theorem Reel.full_fee (e : Expansion I)
    (stable : ∀ D f, e.Stable (L.beam D f) s) (g : (S.gd ⊤).arr A) :
    ((stable (residualCell R A) (baseMap R A)).fee (fullEdge S i j h g)).val =
      (((e.bill s w).char S i j).pull (S.forgetMap le_top)).fn g := by
  rw [L.fee_eq _ _ _ (residual_splits R A) _ stable]
  exact Bill.full_voice S i j _ h g

namespace Recipe

variable (a : Recipe w s) (t : a.Jump)

def char : (S.gd 1).Char :=
  ((a.expansion t).bill s w).char S i j

lemma price :
    EPicR.cls (a.char S i j t).line = (a.rate t : ℝ) • S.widthPart ⟨i,.inl j⟩ :=
  Bill.price ..

theorem full_fee (ha : L.Live s a.read) (g : (S.gd ⊤).arr A) :
    ((Beam.stable_expansion _ _ a (ha.holds _ (baseMap R A)) t).fee
      (fullEdge S i j h g)).val =
    ((a.char S i j t).pull (S.forgetMap le_top)).fn g :=
  L.full_fee S i j h _ (fun _ _ => Beam.stable_expansion _ _ a (ha.holds _ _) t) g

end Recipe

end OAI.NumberTheory.Langlands.LatticeModifications.Windlass
