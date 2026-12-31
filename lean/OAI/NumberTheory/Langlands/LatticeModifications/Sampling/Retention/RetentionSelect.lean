module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Retention.RetentionBase

/-! Retention: selecting liftable roots -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Retention
open Bulb Wall AG Space _root_.CategoryTheory Filter Topology
open scoped Ultra

variable {G : Ground} {F : FieldOver G} {ι : Type} {d : ℕ}
    {D : Raw G ι (Fin d)} {P : Relay D} {α : Type} {U : UFrame α}


open Polynomial

def read (P : Relay D) (f : (Base G ι (Fin d))[X]) : D.R :=
  (f.map P.base.toRingHom).eval P.h

lemma read_eq {A : Type} [CommRing A] [Algebra G.k A] (y : D.R →ₐ[G.k] A)
    (f : (Base G ι (Fin d))[X]) :
    y (read P f) = (f.map (y.comp P.base).toRingHom).eval (y P.h) := by
  simp only [read]
  change y.toRingHom _ = (f.map (y.toRingHom.comp P.base.toRingHom)).eval (y.toRingHom _)
  rw [← Polynomial.map_map, eval_map_apply]

lemma ball_mem (x : unitBall F.K) :
    x ∈ IsLocalRing.maximalIdeal _ ↔ ‖x‖ < 1 := by
  change ¬ IsUnit x ↔ _
  rw [unitBall.isUnit_iff]
  exact ⟨lt_of_le_of_ne x.property, fun h => h.ne⟩

def Pass (P : Relay D) (x : D.R ⟶ F.ring) : Prop :=
  ‖(x (read P P.F) : unitBall F.K)‖ < ‖(x (read P P.Fc) : unitBall F.K)‖

variable {x : α → (D.R ⟶ F.ring)} (T : TwoStage F U)

abbrev fall (T : TwoStage F U) (x : α → (D.R ⟶ F.ring)) :=
  fling U x ≫ crumb T

lemma finer (hx : ∀ᶠ i in U.f, D.Closes (x i).hom) (a) (ha : D.x a = 0) :
    T.residue (fall T x a) = 0 := by
  change T.residue (T.reduce _) = _
  rw [T.residue_reduce]
  exact (F.vRes_zero _ _).mpr (hx.mono fun i hi => (ball_mem _).mp (hi a ha))

set_option backward.isDefEq.respectTransparency.types false in
lemma specializes (hx : ∀ᶠ i in U.f, D.Closes (x i).hom) :
    point (X:=Spec D.R) (fall T x) ⊥ ⤳ bpt D.site := by
  let A := CommAlgCat.of G.k (U.H G.k)
  let r := CommAlgCat.ofHom T.residue
  have eq : (Spec D.R).map r (fall T x) = D.site.app (A:=A) () := by
    change fall T x ≫ r = _
    ext a
    change T.residue ((fall T x).hom a) = algebraMap _ _ (D.x a)
    rw [← sub_eq_zero, ← T.residue.commutes, ← (fall T x).hom.commutes, ← map_sub, ← map_sub]
    exact finer T hx _ (by simp)
  let p := primeMap (fromBase A) ⊥
  have e : p = (⊥ : PrimeSpectrum G.k) := Subsingleton.elim _ _
  have bp : basePt G.k = point (X:=pt G.k) (A:=A) () ⊥ := by
    refine Eq.trans ?_ (point_map (X:=pt G.k) (fromBase A) () _).symm
    rw [show primeMap _ _ = _ from e]; rfl
  rw [bpt, bp, ptMap_point, ← eq, point_map]
  exact ((PrimeSpectrum.le_iff_specializes _ _).mp bot_le).map (continuous_point _)

lemma separation (a b : D.R) (ha : fall T x a = 0) (hb : fall T x b ≠ 0) :
    ∀ᶠ i in U.f, ‖(x i a : unitBall F.K)‖ < ‖(x i b : unitBall F.K)‖ := by
  obtain ⟨c,hc,lo⟩ := (crumb_zero _ _ _).mp ha
  rw [Ne, fall, crumb_zero] at hb
  have hi : ∀ᶠ i in U.f, ¬ ‖(x i b : unitBall F.K)‖ ≤ c :=
    Ultrafilter.eventually_not.mpr fun h => hb ⟨_,hc,h⟩
  filter_upwards [lo,hi] with i l h using l.trans_lt (not_le.mp h)

def Ready (P : Relay D) (L : Width F ι d) (r : ℝ) (x : D.R ⟶ F.ring) : Prop :=
  D.Closes x.hom ∧ L.Fit r (x.hom.comp P.base)

@[simp]
lemma base_X (j) : P.base (MvPolynomial.X j) = P.coords j := MvPolynomial.aeval_X _ _

lemma select [Finite ι] (h : P.Works) {L : Width F ι d} {r : α → ℝ}
    (hr : Tendsto r U.f (𝓝[>] 0)) (hx : ∀ᶠ i in U.f, Ready P L (r i) (x i)) :
    ((∀ᶠ i in U.f, Pass P (x i)) ↔ point (X:=Spec D.R) (fall T x) ⊥ ∈ D.sel) ∧
      ((∀ᶠ i in U.f, Pass P (x i)) → fall T x (read P P.Fc) ≠ 0) := by
  let f := CommAlgCat.ofHom T.frac
  let y : D.R →ₐ[G.k] T.κ := T.frac.comp (fall T x).hom
  have pt : D.point y = point (X:=Spec D.R) (fall T x) ⊥ := by
    have : primeMap f ⊥ = ⊥ := by
      refine PrimeSpectrum.ext (Ideal.ext fun r => ?_)
      change T.frac r = 0 ↔ r = 0
      exact map_eq_zero_iff _ T.frac_inj
    change point ((Spec D.R).map f (fall T x)) _ = _
    erw [point_map, this]
  have sp : D.point y ⤳ bpt D.site := pt ▸ specializes T (hx.mono fun _ e => e.1)
  obtain ⟨zero,gen⟩ := Width.coarse T hr (hx.mono fun _ e => e.2)
  change (fall T x).hom (P.base _) = _ at zero
  rw [base_X] at zero
  have t0 : y P.t = 0 := show T.frac _ = _ from (congrArg T.frac zero).trans (map_zero _)
  change AlgebraicIndependent _ (fun _ => y (P.base _)) at gen
  simp_rw [base_X] at gen
  obtain ⟨hf,hc⟩ := h.selected y sp t0 gen
  have criterion (g) : (g.map (y.comp P.base).toRingHom).IsRoot (y P.h) ↔
      fall T x (read P g) = 0 := by
    rw [IsRoot.def, ← read_eq]
    exact map_eq_zero_iff _ T.frac_inj
  rw [criterion,pt] at hf hc
  by_cases s : point (X:=Spec D.R) (fall T x) ⊥ ∈ D.sel
  · have he := hc.not.mpr (not_not.mpr s)
    exact ⟨iff_of_true (separation T _ _ (hf.mpr s) he) s, fun _ => he⟩
  · have no (ok : ∀ᶠ i in U.f, Pass P (x i)) : False := by
      obtain ⟨_,h₁,h₂⟩ := ((separation T _ _ (hc.mpr s) (hf.not.mpr s)).and ok).exists
      exact h₁.not_gt h₂
    exact ⟨iff_of_false no s,fun h => (no h).elim⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Retention
