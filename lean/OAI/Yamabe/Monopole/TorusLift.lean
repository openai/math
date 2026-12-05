module
public import OAI.Yamabe.Monopole.TorusCartan
public import OAI.Yamabe.Monopole.CharacterIdentities
public import OAI.Yamabe.Monopole.GaugeCoveringGroup

namespace OAI

/-!
# Lifted diagonal and its centralizers
-/
@[expose] public noncomputable section
namespace Yamabe.Monopole

open Real (fourierChar)
open CoveringGaugeGroup (mk pr last)

namespace DiagonalTorus

/-- Inclusion in the lifted gauge group. -/
def lift : DiagonalTorus →* CoveringGaugeGroup where
  toFun d := mk (fun i => Sp1.diag (d i.castSucc)) (d 3)
  map_one' := CoveringGaugeGroup.ext (fun _ => map_one _) rfl
  map_mul' _ _ := CoveringGaugeGroup.ext (fun _ => map_mul Sp1.diag _ _) rfl

@[simp] theorem pr_lift (d : DiagonalTorus) (i : Fin 3) :
    pr i (lift d) = Sp1.diag (d i.castSucc) := rfl

@[simp] theorem last_lift (d : DiagonalTorus) : last (lift d) = d 3 := rfl

@[fun_prop] theorem continuous_lift : Continuous lift := by
  change Continuous (fun d : DiagonalTorus => mk (fun i => Sp1.diag (d i.castSucc)) (d 3))
  fun_prop

theorem lift_injective : Function.Injective lift := by
  intro x y h
  funext i
  refine Fin.lastCases ?_ ?_ i
  · exact congrArg last h
  · intro j; exact Sp1.diag_injective (congrArg (pr j) h)

end DiagonalTorus

@[fun_prop] theorem TorusAngles.continuous_diag : Continuous TorusAngles.diag :=
  continuous_pi fun i => Real.continuous_fourierChar.comp (continuous_apply i)

theorem CoveringGaugeGroup.isConj_iff_pr {g h : CoveringGaugeGroup} :
    IsConj g h ↔ (∀ i, IsConj (pr i g) (pr i h)) ∧ last g = last h := by
  simp only [isConj_iff]
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨fun i => ⟨pr i k, by simp⟩, by simp [mul_comm (last k) (last g)]⟩
  · rintro ⟨hp,hl⟩
    choose p hp using hp
    exact ⟨mk p 1, CoveringGaugeGroup.ext (by simp [hp]) (by simp [hl])⟩

theorem turns_exp_surj_Ioc (z : Circle) :
    ∃ t ∈ Set.Ioc (-1/2) (1/2), fourierChar t = z := by
  rcases turns_exp_surj z with ⟨x,rfl⟩
  rcases existsUnique_sub_zsmul_mem_Ioc zero_lt_one x (-1/2) with ⟨n,hn,-⟩
  rw [show (-1/2:ℝ) + 1 = 1/2 by norm_num, zsmul_one] at hn
  exact ⟨_,hn,(turns_exp_eq_iff.mpr ⟨n, by ring⟩).symm⟩

theorem turns_exp_inj_Ioc : Set.InjOn fourierChar (Set.Ioc (-1/2) (1/2)) := by
  rintro x ⟨h₁,h₂⟩ y ⟨h₃,h₄⟩ he
  rcases turns_exp_eq_iff.mp he with ⟨n,hn⟩
  have l : -1 < n := by exact_mod_cast show (-1:ℝ) < n by linarith
  have u : n < 1 := by exact_mod_cast show (n:ℝ) < 1 by linarith
  rw [show n = 0 by omega, Int.cast_zero, sub_eq_zero] at hn
  exact hn

namespace TorusAngles

theorem exists_dominant (g : CoveringGaugeGroup) :
    ∃ t : TorusAngles, t.Dominant ∧ t 3 ∈ Set.Ioc (-1/2) (1/2) ∧ IsConj g (DiagonalTorus.lift t.diag) := by
  choose x hx hc using fun i => Sp1.exists_dominant (pr i g)
  rcases turns_exp_surj_Ioc (last g) with ⟨y,hy,he⟩
  let t : TorusAngles := Fin.snoc x y
  have p (i) : t (Fin.castSucc i) = x i := Fin.snoc_castSucc ..
  have l : t 3 = y := Fin.snoc_last ..
  refine ⟨t, fun i => p i ▸ hx i, l.symm ▸ hy, CoveringGaugeGroup.isConj_iff_pr.mpr ⟨?_,?_⟩⟩
  · intro i; rw [DiagonalTorus.pr_lift, diag_apply, p]; exact hc i
  · rw [DiagonalTorus.last_lift, diag_apply, l, he]

variable {t t' : TorusAngles} (ht : t.Dominant) (ht' : t'.Dominant)
  (hc : IsConj (DiagonalTorus.lift t.diag) (DiagonalTorus.lift t'.diag))

include ht ht' hc

theorem Dominant.eq_castSucc (i : Fin 3) : t i.castSucc = t' i.castSucc :=
  Sp1.dominant_unique (ht i) (ht' i) ((CoveringGaugeGroup.isConj_iff_pr.mp hc).1 i)

theorem Dominant.diag_eq : t.diag = t'.diag := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · exact (CoveringGaugeGroup.isConj_iff_pr.mp hc).2
  · intro j; rw [diag_apply, diag_apply, ht.eq_castSucc ht' hc]

theorem Dominant.unique
    (hl : t 3 ∈ Set.Ioc (-1/2) (1/2)) (hl' : t' 3 ∈ Set.Ioc (-1/2) (1/2)) : t = t' := by
  funext i
  exact Fin.lastCases (turns_exp_inj_Ioc hl hl' (congrFun (ht.diag_eq ht' hc) 3))
    (ht.eq_castSucc ht' hc) i

end TorusAngles

variable {s s' : Finset (Fin 3)}

/-- Full group on factors in s; diagonal elsewhere. -/
def LiftedCentralizer (s : Finset (Fin 3)) : Subgroup CoveringGaugeGroup where
  carrier := {g | ∀ i ∉ s, pr i g ∈ Sp1.diag.range}
  one_mem' := fun _ _ => by rw [map_one]; exact one_mem _
  mul_mem' hx hy i hi := by rw [map_mul]; exact mul_mem (hx i hi) (hy i hi)
  inv_mem' hx i hi := by rw [map_inv]; exact inv_mem (hx i hi)

theorem mem_CenLift {g : CoveringGaugeGroup} :
    g ∈ LiftedCentralizer s ↔ ∀ i ∉ s, pr i g ∈ Sp1.diag.range := Iff.rfl

theorem DiagonalTorus.lift_mem (d : DiagonalTorus) (s) : DiagonalTorus.lift d ∈ LiftedCentralizer s :=
  fun _ _ => ⟨_,rfl⟩

namespace LiftedCentralizer

theorem mono (h : s ⊆ s') : LiftedCentralizer s ≤ LiftedCentralizer s' :=
  fun _ hg i hi => hg i (fun e => hi (h e))

theorem univ : LiftedCentralizer Finset.univ = ⊤ := by
  apply top_unique; intro g _; simp [mem_CenLift]

theorem empty : LiftedCentralizer ∅ = DiagonalTorus.lift.range := by
  apply le_antisymm
  · intro g hg
    choose z hz using fun i => hg i (by simp)
    let d : DiagonalTorus := Fin.snoc z (last g)
    have p (i) : d (Fin.castSucc i) = z i := Fin.snoc_castSucc ..
    exact ⟨d, CoveringGaugeGroup.ext (by simp [p,hz]) (show d 3 = last g from Fin.snoc_last ..)⟩
  · rintro _ ⟨_,rfl⟩; apply DiagonalTorus.lift_mem

theorem conj_diag {g} (hg : g ∈ LiftedCentralizer s) :
    ∃ d, ∃ k ∈ LiftedCentralizer s, k * DiagonalTorus.lift d * k⁻¹ = g := by
  have h (i) : ∃ z p, (i ∉ s → p ∈ Sp1.diag.range) ∧
      p * Sp1.diag z * p⁻¹ = pr i g := by
    by_cases hi : i ∈ s
    · obtain ⟨_,_,hc⟩ := Sp1.exists_dominant (pr i g)
      obtain ⟨p,he⟩ := isConj_iff.mp hc.symm
      exact ⟨_,p,fun nh => (nh hi).elim,he⟩
    · obtain ⟨z,hz⟩ := hg i hi
      exact ⟨z, 1, fun _ => one_mem _, by simpa using hz⟩
  choose z p hp he using h
  let d : DiagonalTorus := Fin.snoc z (last g)
  have e (i) : d (Fin.castSucc i) = z i := Fin.snoc_castSucc ..
  have l : d 3 = last g := Fin.snoc_last ..
  exact ⟨d, mk p 1, hp, CoveringGaugeGroup.ext (by simp [e,he]) (by simp [l])⟩

theorem closed (s) : IsClosed (LiftedCentralizer s : Set CoveringGaugeGroup) := by
  change IsClosed {g | ∀ i ∉ s, pr i g ∈ Sp1.diag.range}
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun _ => ?_
  exact (isCompact_range Sp1.continuous_diag).isClosed.preimage (CoveringGaugeGroup.continuous_pr i)

instance (s) : CompactSpace (LiftedCentralizer s) :=
  isCompact_iff_compactSpace.mp (closed s).isCompact

instance (s) : PathConnectedSpace (LiftedCentralizer s) := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  refine ⟨1, (LiftedCentralizer s).one_mem, ?_⟩
  intro g hg
  rcases conj_diag hg with ⟨d,k,hk,he⟩
  rcases TorusAngles.diag_surjective d with ⟨t,rfl⟩
  let f : C(unitInterval, CoveringGaugeGroup) :=
    ⟨fun u => k * DiagonalTorus.lift ((u:ℝ) • t).diag * k⁻¹, by fun_prop⟩
  have h₀ : f 0 = 1 := by simp [f, TorusAngles.diag_zero]
  have h₁ : f 1 = g := by simpa [f] using he
  exact ⟨⟨f,h₀,h₁⟩, fun _ => mul_mem (mul_mem hk (DiagonalTorus.lift_mem _ s)) (inv_mem hk)⟩

end LiftedCentralizer

/-- Centralizer of the specified diagonal turns. -/
theorem TorusAngles.commU (t : TorusAngles) (k : CoveringGaugeGroup) :
    Commute (DiagonalTorus.lift t.diag) k ↔ k ∈ LiftedCentralizer t.roots := by
  constructor
  · intro h i hi
    have := h.map (pr i)
    rw [DiagonalTorus.pr_lift, Sp1.commute_diag, ← mem_roots_iff] at this
    exact this.resolve_left hi
  · intro h
    apply CoveringGaugeGroup.ext
    · intro i
      rw [map_mul, map_mul, DiagonalTorus.pr_lift]
      apply Commute.eq
      rw [Sp1.commute_diag, ← mem_roots_iff]
      exact or_iff_not_imp_left.mpr (h i)
    · rw [map_mul, map_mul, mul_comm]

end Yamabe.Monopole

end

end OAI
