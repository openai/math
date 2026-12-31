module

import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Criterion
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Light.Lift
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSM1.SM1
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSM1.SM1Ext
import OAI.NumberTheory.Langlands.SatakeEq.HasWindows.Windows
import OAI.NumberTheory.Langlands.URep.URepBasic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Extending the CH constraint

The Bohr-density consequence of P6 windows allows extension from Frobenius
to arbitrary motion elements in identities involving unitaries.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Light

open FRep _root_.Filter GlobalLanglandsGroup
open scoped Topology ComplexConjugate

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {e : ClosureHom ℚ ℚ}
  {ℓ : ℕ} [Fact ℓ.Prime]
  {ι : QpBar ℓ ≃+* ℂ} {X Y : FRep (QpBar ℓ) (AbsGal ℚ)}

open scoped Matrix.Norms.L2Operator

section unitary

variable {G : Type} [Group G] [TopologicalSpace G]
  {I : Type} [Fintype I]

private lemma readable (R : URep G) (g : G) : Readable (R.rep.ρ g) := by
  let m := R.ρ g
  have nm : IsStarNormal m := ⟨(R.unitary g).1.trans (R.unitary g).2.symm⟩
  refine ⟨m.finite_spectrum.toFinset, fun p q h ↦ ?_⟩
  have eq : Polynomial.aeval m p = Polynomial.aeval m q := by
    let : CStarAlgebra (Matrix (Fin R.dim) (Fin R.dim) ℂ) := { }
    rw [← cfc_polynomial _ _ nm, ← cfc_polynomial _ _ nm]
    exact cfc_congr fun z hz ↦ h z (by simpa)
  change Polynomial.aeval (Matrix.toLpLinAlgEquiv 2 m) p =
    Polynomial.aeval (Matrix.toLpLinAlgEquiv 2 m) q
  rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply _ m q, eq]

private lemma readable_pack (R : I → URep G) (g : G) :
    Readable (allRep (fun i ↦ (R i).rep) g) := by
  classical
  choose s hs using fun i ↦ readable (R i) g
  refine ⟨Finset.univ.biUnion s, fun p q h ↦ ?_⟩
  funext i
  let ev : Pack (fun i ↦ (R i).rep) →ₐ[ℂ] _ := Pi.evalAlgHom _ _ i
  let x := allRep (fun i ↦ (R i).rep) g
  change ev (Polynomial.aeval x p) = ev (Polynomial.aeval x q)
  rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply]
  exact hs i p q fun z hz ↦ h z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hz⟩)

private lemma compact_matrices (n : ℕ) :
    CompactSpace (unitary (Matrix (Fin n) (Fin n) ℂ)) := by
  change CompactSpace ↥(unitary (Matrix (Fin n) (Fin n) ℂ) : Set (Matrix (Fin n) (Fin n) ℂ))
  rw [← isCompact_iff_compactSpace]
  refine (isCompact_closedBall (0 : Matrix (Fin n) (Fin n) ℂ) ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖).of_isClosed_subset
    isClosed_unitary (fun m hm ↦ ?_)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_eq (by simpa using CStarRing.norm_mem_unitary_mul 1 hm)

@[expose] def Listens (l : Filter G) (z : G) : Prop :=
  ∀ R : URep G, Tendsto R.ρ l (𝓝 (R.ρ z))

attribute [local instance] compact_matrices

private lemma listen {s : Set G} (hs : SatakeEq.HasWindows s) (z : G) :
    ∃ l : Filter G, l.NeBot ∧ Listens l z ∧ s ∈ l := by
  let H (R : URep G) := unitary (Matrix (Fin R.dim) (Fin R.dim) ℂ)
  let e : G →ₜ* ∀ R, H R :=
    { toFun := fun z R ↦ ⟨R.ρ z, R.unitary z⟩
      map_one' := funext fun R ↦ Subtype.ext (map_one R.ρ)
      map_mul' := fun x y ↦ funext fun R ↦ Subtype.ext (map_mul R.ρ x y)
      continuous_toFun := continuous_pi fun R ↦ R.continuous_ρ.subtype_mk _ }
  have hc := hs.dense_in_image e Set.univ isCompact_univ (Set.subset_univ _) (Set.mem_range_self z)

  refine ⟨𝓟 s ⊓ comap e (𝓝 (e z)), ?_, fun R ↦ ?_, mem_inf_of_left (mem_principal_self s)⟩
  · rw [← map_neBot_iff e, Filter.push_pull, map_principal, inf_comm]
    exact mem_closure_iff_clusterPt.mp hc
  let π : (∀ R, H R) → Matrix (Fin R.dim) (Fin R.dim) ℂ := fun a ↦ (a R).val
  have hp : Continuous π := continuous_subtype_val.comp (continuous_apply R)
  exact (hp.tendsto (e z)).comp (tendsto_iff_comap.mpr inf_le_right)

end unitary

theorem listen_frob [LocSM1 K] {P : ZF K e → Prop}
    (h : ∀ᶠ v in cofinite, ∀ g, P (g * aFrob K e v * g⁻¹)) (z : ZF K e) :
    ∃ l : Filter (ZF K e), l.NeBot ∧ Listens l z ∧ ∀ᶠ x in l, P x := by
  let s : Set (FinPlace ℚ) := {v | ∀ g, P (g * aFrob K e v * g⁻¹)}
  have hs : s ∈ degreeOne ℚ := degreeOne_le_cofinite h
  obtain ⟨l, n, u, m⟩ := listen (LocSM1.windows K e hs) z
  refine ⟨l, n, u, ?_⟩
  filter_upwards [m]
  rintro _ ⟨v, hv, g, rfl⟩
  exact hv g

section burst

variable {G : Type} [Group G] [TopologicalSpace G]
variable {f : Formal G} (hf : ∀ d, 0 ≤ f d)

private def mint (hf : ∀ d, 0 ≤ f d) : Burst G where
  I := f.support
  R d := d.val.rep
  simple d := d.val.simple
  distinct := fun a _ ne i ↦ ne (Subtype.ext ((a.val.iso_iff _).mp i))
  readable := readable_pack (fun d : f.support ↦ d.val.urep)
  w d := f d
  pos d := lt_of_le_of_ne (hf _) (Ne.symm (Finsupp.mem_support_iff.mp d.property))

private lemma mint_char (z : G) : (mint hf).char z = value f z := by
  rw [Burst.char_eq, value_eq f _ (s := f.support) (by rfl)]
  symm
  rw [← Finset.sum_attach]
  change _ = ∑ d : f.support, (f d : ℂ) * d.val.urep.rep.char z
  simp_rw [URep.char_rep]
  rfl

@[expose] def Sound (f : Formal G) (z : G) (s : Multiset ℂ) : Prop :=
  ∀ k : ℕ, value f (z ^ k) = (s.map (· ^ k)).sum

lemma Sound.conj {s : Multiset ℂ} {z : G} (h : Sound f z s) (g) :
    Sound f (g * z * g⁻¹) s := by
  intro k
  rw [conj_pow, value_conj, h]

private lemma mint_at {s : Multiset ℂ} {z : G} (h : Sound f z s) :
    (mint hf).At z s := by intro k; rw [mint_char, h]

set_option backward.isDefEq.respectTransparency.types false in
private lemma extend {z : G} {l : Filter G} [l.NeBot] (h : Listens l z) (n : ℕ)
    (hl : ∀ᶠ x in l, (mint hf).Equation n x) :
    (mint hf).Equation n z := by
  let ρ := (mint hf).rep
  let T := (mint hf).tr
  let eqv (d : f.support) :=
    (Matrix.toLpLinAlgEquiv (n := Fin d.val.dim) (R := ℂ) 2).symm
  let π (d : f.support) : Pack (mint hf).R →ₐ[ℂ] _ :=
    (eqv d).toAlgHom.comp (Pi.evalAlgHom _ _ d)
  have t (d) : Tendsto (fun x ↦ π d (ρ x)) l (𝓝 (π d (ρ z))) := by
    have eq (x) : π d (ρ x) = d.val.urep.ρ x := (eqv d).apply_symm_apply _
    simp_rw [eq]
    exact h d.val.urep
  have c (k d) : Tendsto (fun x ↦ π d (level T (ρ x) k)) l (𝓝 (π d (level T (ρ z) k))) := by
    induction k generalizing d with
    | zero => exact tendsto_const_nhds
    | succ m ih =>
      let a x := ρ x * level T (ρ x) m
      have ca (j) : Tendsto (fun x ↦ π j (a x)) l (𝓝 (π j (a z))) := by
        simp only [a, map_mul]
        exact (t j).mul (ih j)
      have tc : Tendsto (fun x ↦ T (a x)) l (𝓝 (T (a z))) := by
        refine tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_
        let u := (LinearMap.trace ℂ _).comp (eqv j).symm.toLinearMap
        have p := (u.continuous_of_finiteDimensional.tendsto _).comp (ca j)
        have eq (x) : u (π j (a x)) = LinearMap.trace ℂ _ (a x j) :=
          congrArg _ ((eqv j).symm_apply_apply _)
        simpa only [Function.comp_def, eq] using p
      simp only [level, map_sub, map_smul]
      exact (ca d).sub ((tc.const_mul _).smul tendsto_const_nhds)
  funext d
  apply (eqv d).injective
  exact tendsto_nhds_unique ((c n d).congr' (hl.mono fun _ e ↦ congrArg (π d) e)) tendsto_const_nhds

end burst

/-- If the spectral positions are exposed frequently, the CH argument
produces a coefficient exactly one. -/
theorem hit [LocSM1 K] {n : ℕ} {f : Formal (ZF K e)} (hf : ∀ d, 0 ≤ f d)
    (s : FinPlace ℚ → Multiset ℂ)
    (h : ∀ᶠ v in cofinite, (s v).card = n ∧ Sound f (aFrob K e v) (s v))
    (hs : ∃ᶠ v in cofinite, ∃ b : Band ℂ,
      b.letters = s v ∧ b.Exposed (3 * n) ∧ b.letters.count b.peak = 1) :
    ∃ d, f d = 1 := by
  let P := (mint hf).Equation n
  have all (z) : P z := by
    have good : ∀ᶠ v in cofinite, ∀ g, P (g * aFrob K e v * g⁻¹) := by
      filter_upwards [h]
      rintro v ⟨en, hv⟩ g
      unfold P
      rw [← en]
      exact (mint_at hf (hv.conj g)).spec.level_zero
    obtain ⟨l, ne, hz, p⟩ := listen_frob good z
    exact extend hf hz n p
  obtain ⟨v, ⟨b, eq, he, hb⟩, _, hv⟩ := (hs.and_eventually h).exists
  rw [← eq] at hv
  obtain ⟨d, p⟩ := Burst.coefficient_one all he hb (mint_at hf hv)
  exact ⟨d.val, p⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Light
