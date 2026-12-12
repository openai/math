module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.Plane
public import OAI.NumberTheory.Transcendence.MumfordTate.F.Class
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorSequence
import OAI.NumberTheory.Transcendence.Groups.Spectrum
import OAI.NumberTheory.Transcendence.MumfordTate.F.Pairing
import OAI.NumberTheory.Transcendence.MumfordTate.G.Cr
import OAI.NumberTheory.Transcendence.Groups.Affine.Descent
import OAI.NumberTheory.Transcendence.Arith.Local.Frob
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Plane Frobenius polynomials

We match Frobenius characteristic polynomials on the planes, using
the crystalline coefficient test. The reciprocity needed by
`Detector.frob_quad` follows by using the rational orbit of the
semisimple part (theorem G(vi)) and purity. Then transfer from
crystalline to étale Frobenius also uses G(vi). We state the
implication directly for packets; we will supply the reading
hypothesis for those obtained via Kuga–Sato.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms

open Groups Matrix Arith.Local Filter
open scoped ComplexConjugate

variable {ι : Type} [DecidableEq ι] [Fintype ι]

namespace PlaneBasis

variable {V : Submodule ℂ (ι → ℂ)} {b : Matrix ι (Fin 2) ℂ}
variable {z : GL ι ℂ} {t d : ℂ}

private lemma trace_of_nil {A A' : Matrix ι ι ℂ} {u v : Matrix (Fin 2) (Fin 2) ℂ}
    (h : PlaneBasis V b)
    (hu : b * u = A * b) (hv : b * v = A' * b) (hn : IsNilpotent (A - A')) :
    u.trace = v.trace := by
  obtain ⟨k,hk⟩ := hn
  have aux (i : ℕ) : b * ((u-v)^i) = (A-A')^i * b := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.mul_sub, Matrix.sub_mul, hu, hv]
  have hnu : IsNilpotent (u-v) := ⟨k, mat_cancel_left h.inj
    (by rw [aux, hk, Matrix.zero_mul, Matrix.mul_zero])⟩
  rw [← sub_eq_zero, ← trace_sub]
  exact (Matrix.isNilpotent_trace_of_isNilpotent hnu).eq_zero

private lemma rank_two (u : Matrix (Fin 2) (Fin 2) ℂ) :
    u.det = (u.trace ^ 2 - (u*u).trace)/2 := by
  simp only [det_fin_two, trace_fin_two, mul_apply, Fin.sum_univ_two]
  ring

lemma onPlane_ssPart (h : PlaneBasis V b) (hz : MatStable z.val V)
    (hs : MatStable (ssPart z).val V) :
    OnPlane V z t d ↔ OnPlane V (ssPart z) t d := by
  rw [h.onPlane hz, h.onPlane hs]
  have hu := (h.comm hz).symm
  have hv := (h.comm hs).symm
  have hn := isNilpotent_sub_ssPart z
  rw [rank_two, rank_two, h.trace_of_nil hu hv hn,
    h.trace_of_nil (msq_mul hu hu) (msq_mul hv hv)]
  have hc := (commute_ssPart z).units_val
  rw [← sq, ← sq, hc.sq_sub_sq]
  exact (((Commute.refl _).sub_right hc).add_left
    (hc.symm.sub_right (Commute.refl _))).isNilpotent_mul_left hn

lemma onPlane_conj (h : PlaneBasis V b) {g : GL ι ℂ}
    (hz : MatStable z.val V) (hg : MatStable g.val V) :
    OnPlane V z t d ↔ OnPlane V (g * z * g⁻¹) t d := by
  have hb := h.map g
  rw [hg.glSub_eq] at hb
  have hs : MatStable (g * z * g⁻¹).val V := (hg.mul hz).mul hg.inv
  rw [h.onPlane hz, hb.onPlane hs, hb.coord_eq (r := coord b z)]
  rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel_right,
    Units.val_mul, Matrix.mul_assoc, h.comm hz, Matrix.mul_assoc]

lemma onPlane_twist (h : PlaneBasis V b) (hz : MatStable z.val V) (σ : GalC)
    (he : OnPlane V z t d) :
    OnPlane (twistSub σ V) (twist σ z) (σ t) (σ d) := by
  have hs : MatStable (twist σ z).val (twistSub σ V) := hz.twist σ
  rw [(h.twists σ).onPlane hs, h.coord_twist hz σ]
  obtain ⟨rfl,rfl⟩ := (h.onPlane hz _ _).mp he
  exact ⟨(ClassTest.twist_trace σ _).symm, (twist_matrix_det σ _).symm⟩

lemma onPlane_orbit
    (h : PlaneBasis V b) {H : Subgroup (GL ι ℂ)}
    {s : Set (GL ι ℂ)} (hs : RSys.RationalOrbit H s) (hsH : s ⊆ H)
    (stable : ∀ g ∈ H, MatStable g.val V)
    {z z' : GL ι ℂ} (hz : z ∈ H) (hz' : z' ∈ H)
    (hzs : ssPart z ∈ s) (hzs' : ssPart z' ∈ s) :
    OnPlane V z t d ↔ OnPlane V z' t d := by
  obtain ⟨g,hg,_,e⟩ := hs.conjugate ℂ hzs hzs' (by simp) (by simp)
  have hss := stable _ (hsH hzs)
  rw [h.onPlane_ssPart (stable z hz) hss, h.onPlane_ssPart (stable z' hz') (stable _ (hsH hzs')),
    h.onPlane_conj hss (stable g hg), e]

lemma annihilate (h : PlaneBasis V b) (hz : MatStable z.val V)
    (he : OnPlane V z t d) {v} (hv : v ∈ V) :
    z.val *ᵥ z.val *ᵥ v - t • (z.val *ᵥ v) + d • v = 0 := by
  obtain ⟨rfl,rfl⟩ := (h.onPlane hz _ _).mp he
  rw [← h.range] at hv
  obtain ⟨u, rfl⟩ := hv
  have hc (x) : z.val *ᵥ b *ᵥ x = b *ᵥ (coord b z).val *ᵥ x := by
    rw [mulVec_mulVec, h.comm hz, ← mulVec_mulVec]
  rw [mulVecLin_apply, hc, hc, ← mulVec_smul b, ← mulVec_sub, ← mulVec_smul b, ← mulVec_add]
  have h0 := Matrix.aeval_self_charpoly (coord b z).val
  rw [charpoly_fin_two, map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X,
    Polynomial.aeval_C, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h0
  have h1 := congrArg (fun m => m *ᵥ u) h0
  rw [sq, add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec, one_mulVec,
    zero_mulVec] at h1
  rw [h1, mulVec_zero]

lemma root (h : PlaneBasis V b) (hz : MatStable z.val V)
    (he : OnPlane V z t d) {x : ℂ} (hx : x ^ 2 - t * x + d = 0) :
    z.val.charpoly.IsRoot x := by
  obtain ⟨rfl,rfl⟩ := (h.onPlane hz _ _).mp he
  obtain ⟨p,hp⟩ := charpoly_dvd_of_injective (h.comm hz).symm h.inj
  rw [hp, charpoly_fin_two]
  simp [Polynomial.IsRoot, hx]

/-- Weight-circle roots force conjugate invariants. -/
lemma reciprocal (h : PlaneBasis V b) (hz : MatStable z.val V)
    (he : OnPlane V z t d) (q : ℂ)
    (hw : ∀ x, z.val.charpoly.IsRoot x → conj x * x = q) :
    conj t * d = q * t ∧ conj d * d = q ^ 2 := by
  obtain ⟨x,y,ht,hd⟩ : ∃ x y : ℂ, t = x + y ∧ d = x*y := by
    obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (t^2 - 4*d) (by decide : 0 < 2)
    exact ⟨(t+s)/2, (t-s)/2, by ring, by linear_combination hs / 4⟩
  subst t d
  have hx := hw x (h.root hz he (by ring))
  have hy := hw y (h.root hz he (by ring))
  rw [map_add, map_mul]
  exact ⟨by linear_combination y * hx + x * hy,
    by rw [mul_mul_mul_comm, hx, hy, sq]⟩

end PlaneBasis

namespace Packet

open MixedTate.Modular.Weight Detector

variable {X : Sys ⊥ ι} {n M : ℕ} (A : Packet X n M)

/-- Quadratic annihilation at a prime on de Rham vectors must
imply a coefficient test for each newform. -/
def Reads (p : Nat.Primes) (F : GL ι ℂ) (i : ℚ_[p] →+* ℂ) : Prop :=
  ∀ f : Newform n, f.level ∣ M → ∀ t d : ℂ,
    let v := X.P.val *ᵥ A.hol f
    F.val *ᵥ F.val *ᵥ v - t • (F.val *ᵥ v) + d • v = 0 →
    Detector.Test i (n+1) f.a t d

def Reading (φ : Phi) : Prop :=
  ∀ᶠ p : Nat.Primes in cofinite, ∀ j, ∃ i, A.Reads p (X.cr φ p j) i

variable {A} {p : Nat.Primes} {t d : ℂ}

lemma Reads.test (h : A.Full) {i} {F z : GL ι ℂ} (hr : A.Reads p F i)
    (square : F * X.P = X.P * z) (hz : z ∈ X.group)
    {f : Newform n} (hf : f.level ∣ M) (he : OnPlane (A.plane f) z t d) :
    Detector.Test i (n+1) f.a t d := by
  have ha := (A.pair_basis f hf).annihilate (h.stable f hf hz) he (A.hol_mem f)
  refine hr f hf t d ?_
  have c (w) : F.val *ᵥ X.P.val *ᵥ w = X.P.val *ᵥ z.val *ᵥ w := by
    rw [mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, square, Units.val_mul]
  rw [c, c, ← mulVec_smul X.P.val, ← mulVec_smul X.P.val, ← mulVec_sub, ← mulVec_add, ha, mulVec_zero]

variable [Theory]

lemma onPlane_bar (h : A.Full)
    {s : Set (GL ι ℂ)} (hs : RSys.RationalOrbit X.group s) (hsub : s ⊆ X.group)
    {z : GL ι ℂ} (hz : z ∈ X.group) (hzs : ssPart z ∈ s)
    {f : Newform n} (hf : f.level ∣ M) (he : OnPlane (A.plane f) z t d) :
    OnPlane (A.plane f.bar) z (conj t) (conj d) := by
  have hd : DefinedOver ℚ s := by
    rw [← hs.equations, F.locus_eq]
    exact definedOver_zClosureOver
  have hz' := X.definedOver_group kappa (.rat _) hz
  have hzs' : ssPart (twist kappa z) ∈ s := F.twist_ssPart kappa z ▸ hd kappa (.rat _) hzs
  have hb : f.bar.level ∣ M := by rwa [f.bar_level]
  apply ((A.pair_basis _ hb).onPlane_orbit hs hsub
    (fun _ => h.stable _ hb) hz' hz hzs' hzs).mp
  have ht := (A.pair_basis f hf).onPlane_twist (h.stable f hf hz) kappa he
  rw [A.twist_plane f hf] at ht
  exact ht

private lemma bar_eps (f : Newform n) (m : ℕ) :
    f.bar.eps m = (f.eps m)⁻¹ := by
  have he := Theory.gal_eps MixedTate.Modular.Newform.conjQ f m
  rw [Int.cast_natCast, Int.cast_natCast] at he
  exact he.trans (f.eps_conj _)

lemma Reads.onPlane (h : A.Full) {i} {F z : GL ι ℂ} (hr : A.Reads p F i)
    (square : F * X.P = X.P * z)
    {s : Set (GL ι ℂ)} (hs : RSys.RationalOrbit X.group s) (hsub : s ⊆ X.group)
    (hz : z ∈ X.group) (hzs : ssPart z ∈ s)
    (hw : ∀ x, z.val.charpoly.IsRoot x → conj x * x = p.val ^ (n+1))
    {f : Newform n} (hf : f.level ∣ M) (good : ¬ p.val ∣ f.level) :
    OnPlane (A.plane f) z ((f.eps p.val)⁻¹ * f.a p) ((f.eps p.val)⁻¹ * p.val ^ (n+1)) := by
  have b := A.pair_basis f hf
  have stab := h.stable f hf hz
  have he := (b.onPlane stab _ _).mpr ⟨rfl,rfl⟩
  have he' := onPlane_bar h hs hsub hz hzs hf he
  obtain ⟨ht,hd⟩ := b.reciprocal stab he _ hw
  have ha (g : Newform n) : Detector.Hecke p (n+1) g.a (g.eps p.val) :=
    ⟨g.a_one, g.ppow p.property⟩
  exact (b.onPlane stab _ _).mpr (Detector.frob_quad (Nat.succ_ne_zero _)
    (f.eps_ne_zero p.property good) (ha f) (bar_eps f p.val ▸ ha f.bar)
    (by rw [f.bar_a, Theory.conjugate f p.property good])
    (hr.test h square hz hf he) (hr.test h square hz (by rwa [f.bar_level]) he') ht hd)

variable {φ : Phi}

omit [Theory] in
private lemma locus_periods : X.P ∈ RSys.relationLocus (⊥ : IntermediateField ℚ ℂ) {X.P} := by
  rw [F.locus_eq]
  exact subset_zClosureOver rfl

theorem Reading.crTraces (h : A.Full) (hr : A.Reading φ)
    (hw : X.CrPure φ (n+1)) (hc : X.FrobeniusClasses φ) :
    A.CrTraces φ := by
  intro f hf
  have ht : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  filter_upwards [hr, hw, hc.classes, ht.eventually (eventually_gt_atTop f.level)]
    with p hr hw hc hp
  intro j
  obtain ⟨i,hr⟩ := hr j
  obtain ⟨s,hsub,hs,hj⟩ := (hc j).1
  obtain ⟨hz,hzs⟩ := (hj j (SamePlace.refl _ _)).2 _ locus_periods
  refine hr.onPlane h (X.cr_mul_P φ p j) hs hsub hz hzs ?_ hf
    (fun e => hp.not_ge (Nat.le_of_dvd f.positive e))
  intro x hx
  rw [RSys.crBetti, Units.val_mul, charpoly_mul_comm, ← Units.val_mul, mul_inv_cancel_left] at hx
  rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, hw j x hx, resCard_bot,
    ← Nat.cast_add_one, zpow_natCast, Complex.ofReal_pow, Complex.ofReal_natCast]

omit [Theory] in
theorem CrTraces.etaleTraces (h : A.Full) (hc : X.FrobeniusClasses φ)
    (ha : A.CrTraces φ) :
    A.EtaleTraces := by
  intro f hf
  filter_upwards [ha f hf, hc.classes] with p ha hc ℓ hl j σ hσ
  obtain ⟨s,hsub,hs,hj⟩ := (hc j).1
  obtain ⟨he,hc⟩ := hj j (SamePlace.refl _ _)
  obtain ⟨hz,hzs⟩ := hc _ locus_periods
  exact ((A.pair_basis f hf).onPlane_orbit hs hsub
    (fun _ => h.stable f hf) hz (X.rho_mem_group ℓ σ) hzs (he ℓ hl σ hσ)).mp (ha j)

end Packet
end OAI.NumberTheory.Transcendence.MumfordTate.CForms
