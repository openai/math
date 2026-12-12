module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.FTransfer
public import OAI.NumberTheory.Transcendence.Modularity.LLC.TComplex
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmAveragingNormal

/-! # Adic separation by averaging

Suppose Γ acts on a p-adic tower, smooth at each finite
coefficient level relative to a prime-to-p filtration of Γ.
Then on the complexified adic limit we have a separating
family of averaging projectors (`Approx`), provided the adic
limit is torsion-free.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing


open Module Representation Deep
open scoped CScalar

variable {p : ℕ} [Fact p.Prime]
variable {Γ : Type*} [Group Γ]

/-- Normal filtration with relative index prime to p. -/
structure GoodFiltration (p : ℕ) [Fact p.Prime] (U : ℕ → Subgroup Γ) : Prop where
  normal : ∀ m, (U m).Normal
  anti : Antitone U
  unit : ∀ {m n}, m ≤ n → IsUnit ((U n).relIndex (U m) : ℤ_[p])

variable {U : ℕ → Subgroup Γ} (h : GoodFiltration p U)
include h

lemma GoodFiltration.inl (H : Type*) [Group H] :
    GoodFiltration p (fun n => (U n).map (MonoidHom.inl _ H)) where
  normal n := ⟨by
    rintro _ ⟨a,ha,rfl⟩ g
    exact ⟨_,(h.normal n).conj_mem a ha g.1, Prod.ext rfl (by simp)⟩⟩
  anti _ _ l := Subgroup.map_mono (h.anti l)
  unit l := by
    rw [Subgroup.relIndex_map_map_of_injective _ _ (fun _ _ e => congrArg Prod.fst e)]
    exact h.unit l

lemma GoodFiltration.comap {H : Type*} [Group H] (f : H →* Γ) :
    GoodFiltration p (fun n => (U n).comap f) where
  normal n := have := h.normal n; inferInstance
  anti _ _ l := Subgroup.comap_mono (h.anti l)
  unit {m n} l := by
    have := h.normal n
    rw [Subgroup.relIndex_comap, ← Subgroup.relIndex_sup_right]
    refine isUnit_of_dvd_unit (Nat.cast_dvd_cast ?_) (h.unit l)
    exact ⟨_, (Subgroup.relIndex_mul_relIndex _ _ _ le_sup_right
      (sup_le (Subgroup.map_comap_le ..) (h.anti l))).symm⟩

private lemma GoodFiltration.hasAvg {V : Type*} [AddCommGroup V] [Module ℤ_[p] V]
    (ρ : Representation ℤ_[p] Γ V)
    (hs : ∀ v, ∃ m, ∀ g ∈ U m, ρ g v = v) (n : ℕ) :
    HasAvg (ρ.comp (U n).subtype) := by
  apply hasAvg_of_finite
  intro v
  obtain ⟨m,hm⟩ := hs v
  have := h.normal (max m n)
  have a := h.unit (le_max_right m n)
  exact ⟨(U (max m n)).subgroupOf _, inferInstance, Nat.cast_ne_zero.mp a.ne_zero, a,
    fun _ hg => hm _ (h.anti (le_max_left m n) hg)⟩

variable {A : ATower p} (r : Γ → A.Hom A)

private lemma adicProjectors
    (one : r 1 = .id A) (mul : ∀ g j, r (g*j) = (r g).comp (r j))
    (smooth : ∀ k x, ∃ m, ∀ g ∈ U m, (r g).f k x = x) :
    ∃ P : ℕ → A.Hom A,
      (∀ g n, (r g).comp (P n) = (P n).comp (r g)) ∧
      (∀ n, ∀ g ∈ U n, (r g).comp (P n) = P n) ∧
      (∀ {m n}, m ≤ n → (P m).comp (P n) = P m) ∧
      ∀ x, (∀ n, (P n).lim x = 0) → x = 0 := by
  let ρ (k : ℕ) : Representation ℤ_[p] Γ (A k) :=
    { toFun := fun g => adicLinear p ((r g).f k)
      map_one' := by rw [one]; rfl
      map_mul' := fun g j => by rw [mul]; rfl }
  have av (k n : ℕ) := h.hasAvg (ρ k) (smooth k) n
  let P (n : ℕ) : A.Hom A :=
    { f := fun k => (avgEnd ((ρ k).comp (U n).subtype)).toAddMonoidHom
      comm := fun {a b} l => (av b n).map (av a n)
        (adicLinear p (A.map l)) (fun g => (r g).comm l) }
  refine ⟨P, fun g n => ?_, fun n g hg => ?_, fun {m n} l => ?_, fun x hx => ?_⟩
  · have := h.normal n
    exact ATower.Hom.ext fun k => (av k n).avg_comm (ρ k) g
  · exact ATower.Hom.ext fun k => (av k n).self_avgEnd ⟨g,hg⟩
  · exact ATower.Hom.ext fun k =>
      (av k n).apply_avgEnd _ (fun g => (av k m).avgEnd_self ⟨g,h.anti l g.2⟩)
  · refine ATower.Lim.ext fun k => ?_
    obtain ⟨n,hn⟩ := smooth k (x k)
    exact ((av k n).avgEnd_of_mem (x k) (fun g => hn g g.2)).symm.trans
      (congrArg (fun y => y.val k) (hx n))

/-- Separation by averaging for representations realized on adic
towers. -/
theorem GoodFiltration.approx [IsTorsionFree ℤ_[p] A.Lim]
    (one : r 1 = .id A) (mul : ∀ g j, r (g*j) = (r g).comp (r j))
    (smooth : ∀ k x, ∃ m, ∀ g ∈ U m, (r g).f k x = x)
    (V : Rep ℂ Γ) (e : V ≃ₗ[ℂ] A.CX)
    (action : ∀ g x, e (V.ρ g x) = (r g).cx (e x)) :
    Nonempty (Approx U V) := by
  obtain ⟨P,c,f,nest,d⟩ := adicProjectors h r one mul smooth
  let T (n : ℕ) : V.Hom' V :=
    { toLinearMap := e.symm.toLinearMap ∘ₗ (P n).cx ∘ₗ e.toLinearMap
      isIntertwining' := fun g => LinearMap.ext (fun x => e.injective (by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, action,
          LinearEquiv.apply_symm_apply]
        exact DFunLike.congr_fun (by rw [← ATower.Hom.comp_cx,
          ← ATower.Hom.comp_cx, c] :
          (P n).cx ∘ₗ (r g).cx = (r g).cx ∘ₗ (P n).cx) _)) }

  have step (n : ℕ) (x : V) : e (T n x) = (P n).cx (e x) := e.apply_symm_apply _
  refine ⟨T, fun n g hg x => e.injective ?_, fun {m n} l x => e.injective ?_,
    fun x hx => e.injective ?_⟩
  · rw [action, step, ← LinearMap.comp_apply, ← ATower.Hom.comp_cx, f n g hg]
  · rw [step, step, step, ← LinearMap.comp_apply, ← ATower.Hom.comp_cx, nest l]
  · obtain ⟨k,a,y,ha,eq⟩ := A.exists_cx (e x)
    have hz (n : ℕ) : (P n).cx (e x) = 0 := by rw [← step, hx, map_zero]
    simp only [eq, map_sum, map_smul, ATower.Hom.cx_toCX] at hz
    have hy (i : Fin k) : y i = 0 :=
      d _ (fun n => A.sum_smul_toCX_eq_zero ha _ (hz n) i)
    simp [eq,hy]

end OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing
