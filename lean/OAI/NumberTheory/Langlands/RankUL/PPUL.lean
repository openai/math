module

public import OAI.NumberTheory.Langlands.TensorPP.TensorPP
public import OAI.NumberTheory.Langlands.RankUL
import OAI.NumberTheory.Langlands.RankUL.ULHom
import OAI.NumberTheory.Langlands.TensorPP.PPDesc
import OAI.NumberTheory.Langlands.TensorPP.PPPi

/-!
# Cylinders on rank ultraproducts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RankUL

open scoped Ac

open Filter Topology

variable {C : Ac} [Tensor C] {I : Type} {U : UFrame I} {P : I → RawPP C}
variable {L : ∀ i, (P i).Length ℝ} {S : RankPP C}
variable (Q : RankUL U L S) (T : ∀ i, TensorPP (P i))

/-- Cylinders pass to the limit if they respect equality in the quotient. -/
theorem exists_tensor_of_eq
    (h : ∀ (Y : C) ⦃X⦄ ⦃p q : ∀ i, (P i).pred X⦄, Q.cls p = Q.cls q →
      Q.cls (fun i => (T i).cyl Y (p i)) = Q.cls (fun i => (T i).cyl Y (q i))) :
    ∃ S' : TensorPP S.toRawPP, ∀ (Y : C) {X} (p : ∀ i, (P i).pred X),
      Q.cls (fun i => (T i).cyl Y (p i)) = S'.cyl Y (Q.cls p) :=
  (TensorPP.pi T).exists_desc Q.toHom (fun _ => Q.surj) h

/-- Passage assuming a rank limit law for cylinders. -/
theorem exists_tensor (r : C → ℝ)
    (h : ∀ (Y : C) {X} (p : ∀ i, (P i).pred X),
      Tendsto (fun i => L i ((T i).cyl Y (p i))) U.f (𝓝 (S.len (Q.cls p) * r Y))) :
    ∃ S' : TensorPP S.toRawPP,
      (∀ (Y : C) {X} (p : ∀ i, (P i).pred X),
        Q.cls (fun i => (T i).cyl Y (p i)) = S'.cyl Y (Q.cls p)) ∧
      ∀ (Y : C) {X} (p : S.pred X), S.len (S'.cyl Y p) = S.len p * r Y := by
  have hf (Y : C) {X} (p q : ∀ i, (P i).pred X) (hpq : Q.cls p = Q.cls q) :
      Q.cls (fun i => (T i).cyl Y (p i)) = Q.cls (fun i => (T i).cyl Y (q i)) := by
    rw [Q.eq_iff]
    simpa only [RawPP.Length.dist, TensorPP.cyl_sup, TensorPP.cyl_inf, cls_sup, cls_inf,
      hpq, sup_idem, inf_idem, sub_self] using
      (h Y (fun i => p i ⊔ q i)).sub (h Y (fun i => p i ⊓ q i))
  obtain ⟨S', k⟩ := Q.exists_tensor_of_eq T (fun Y _ p q => hf Y p q)
  refine ⟨S', k, ?_⟩
  intro Y X x
  obtain ⟨p, rfl⟩ := Q.surj x
  rw [← k]
  exact tendsto_nhds_unique (Q.tendsto_len _) (h Y p)

end OAI.NumberTheory.Langlands.RankUL
