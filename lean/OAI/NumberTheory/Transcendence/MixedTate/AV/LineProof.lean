module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.LineChart
public import OAI.NumberTheory.Transcendence.MixedTate.AV.ThetaDifference
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Appell

/-!
# Consequences for line bundles

Flatness, symmetric bundles and extension periods.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp
open Analytic

variable {k : Type} [Field k] {q : (Sp k).pt ℂ} {A B : AGp (Sp k)}
    {L : A.alg.X.Line}

namespace Theta

variable [ExpTheory] (T : A.Theta q L)

lemma add_iso [AlgebraizeMap] (h : B.AbVar) (hz : T.H = 0) (f g : B ⟶ A) :
    ((f+g).alg.hom.lineMap L).Isomorphic (f.alg.hom.lineMap L * g.alg.hom.lineMap L) := by
  apply ((T.pull (f+g)).iso_iff ((T.pull f).mul (T.pull g)) h).mpr
  constructor
  · ext
    simp [hz]
  · intro v hv
    simp [T.shift _ _ (d_lattice g _ hv),hz]

lemma exists_lineExt [AlgebraizeMap] (h : A.AbVar) (hz : T.H = 0) :
    Nonempty (A.LineExt L) := by
  rw [lineExt_iff h,lineDefect,
    ← lineCode_split (X := A.alg.prod A.alg),lineCode_div,← lines_iso_iff]
  have e := T.add_iso (h.prod h) hz (A.fst A) (A.snd A)
  erw [add_alg,fst_alg,snd_alg,SFT.pair_fst_snd,Category.id_comp] at e
  exact e

section Even

variable (h : A.AbVar) (he : (A.negHom.hom.lineMap L).Isomorphic L)
include h he

lemma neg (v) (hv : v ∈ A.lattice q) : T.p (-v) = T.p v := by
  simpa using ((T.pull (-𝟙 A)).of_iso T h (by simpa [neg_alg])).2 v hv

lemma sq (v) (hv : v ∈ A.lattice q) : T.p v ^ 2 = expU (T.H v v) := by
  have e := T.shift (-v) v hv
  rw [neg_add_cancel,T.zero,T.neg h he _ hv,map_neg,expU_neg,← div_eq_mul_inv] at e
  rw [pow_two]
  exact div_eq_one.mp e.symm

lemma nsmul (v) (hv : v ∈ A.lattice q) (n : ℕ) :
    T.p (n • v) = T.p v ^ (n^2) := by
  induction n with
  | zero => simp [T.zero]
  | succ n ih =>
    rw [add_smul,one_smul,T.shift _ _ hv,ih,map_nsmul,nsmul_eq_mul,
      expU_nat_mul,← T.sq h he _ hv,← pow_mul]
    rw [show (n+1)^2 = (n^2+1) + 2*n by ring,pow_add,pow_succ (T.p v)]

include T in
lemma square [AlgebraizeMap] (n : ℕ) :
    ((n • 𝟙 A).alg.hom.lineMap L).Isomorphic (L^(n^2)) := by
  apply ((T.pull _).iso_iff (T.pow _) h).mpr
  constructor
  · ext
    simp [pow_two,mul_smul]
  · intro v hv
    simpa using T.nsmul h he v hv n

lemma square_trivial [AlgebraizeMap] (hz : T.H = 0) :
    (L^2).Isomorphic 1 := by
  rw [(T.pow 2).trivial_iff h]
  exact ⟨by simp [hz],fun v hv => by simp [T.sq h he _ hv,hz]⟩

end Even
end Theta

variable [ExpTheory] [AppellTheory]

lemma lineExt_flat_iff [AlgebraizeMap] (h : A.AbVar) (q : (Sp k).pt ℂ) :
    Nonempty (A.LineExt L) ↔ A.herm q L = 0 := by
  constructor
  · rintro ⟨E⟩
    obtain ⟨T,_,hz,-⟩ := E.exists_theta h q
    exact (T.H_eq h).symm.trans hz
  · obtain ⟨T⟩ := exists_theta h q L
    rw [← T.H_eq h]
    exact T.exists_lineExt h

lemma herm_discrepancy (h : A.AbVar) (q : (Sp k).pt ℂ) (L : A.alg.X.Line)
    (a : A.ratPt) : A.herm q (A.discrepancy L a) = 0 := by
  obtain ⟨T⟩ := exists_theta h q L
  obtain ⟨w,e⟩ := h.toGood.exp_surjective q (A.ratMap q a)
  rw [← (T.flat e).H_eq h, T.flat_H]

lemma discrepancy_chart (h : A.AbVar) {a : A.ratPt}
    (E : A.LineExt (A.discrepancy L a)) (w : A.Lie q) (hw : A.exp q w = A.ratMap q a)
    (θ : A.Lie q →ₗ[ℝ] ℂ) (l : A.Lie q →ₗ[ℂ] ℂ)
    (e : ∀ v, θ v = l v - A.herm q L v w) :
    Nonempty (E.Chart θ) := by
  obtain ⟨T⟩ := exists_theta h q L
  apply E.exists_chart h (T.flat hw) θ (l - T.H w)
  intro v hv
  rw [T.flat_p,T.diff_of_period _ _ hv,e,← T.H_eq h,Theta.bracket,
    LinearMap.sub_apply]
  congr 1
  abel

theorem LineTheory.assemblyStep [AlgebraizeMap] : LineTheory where
  herm_iso h s L M e := by
    obtain ⟨T⟩ := exists_theta h s L
    obtain ⟨U⟩ := exists_theta h s M
    rw [← T.H_eq h,← U.H_eq h]
    exact (T.of_iso U h e).1
  herm_mul h s L M := by
    obtain ⟨T⟩ := exists_theta h s L
    obtain ⟨U⟩ := exists_theta h s M
    rw [← T.H_eq h,← U.H_eq h,← (T.mul U).H_eq h,T.mul_H]
  herm_pull hA hB f s L v w := by
    obtain ⟨T⟩ := exists_theta hB s L
    rw [← T.H_eq hB, ← (T.pull f).H_eq hA,T.pull_H]
  iso_of_herm_zero h s L he hz := (h.theta s L).square_trivial h he (by rwa [Theta.H_eq _ h])
  square h s L he n := (h.theta s L).square h he n
  exists_lineExt h s L a := (lineExt_flat_iff h s).mpr (herm_discrepancy h s L a)
  exists_chart h _ _ _ E w hw := discrepancy_chart h E w hw _ 0 (by simp)

end OAI.NumberTheory.Transcendence.AGp
