module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Window
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Double

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise

variable {I : Type} {U : UFrame I} {s : I → ℝ} {X P : I → Plate}

namespace Window
variable (w : Window U s P)

/-- If a component of a scaled decomposition has degree tending to zero,
both components automatically recover degree. -/
lemma summands {Z : I → Plate} (f : ∀ i, (X i).obj → (P i).obj) (g : ∀ i, (Z i).obj → (P i).obj)
    (d : ∀ i, Double (X i) (Z i) (P i) (f i) (g i))
    (h : ∀ T, Tendsto (fun i => s i * (X i).c.d T ⊤) U.f (𝓝 0)) :
    w.Wins (fun i => f i ⊤) ∧ w.Wins (fun i => g i ⊤) ∧
      Separate w.view.c (w.q fun i => f i ⊤) (w.q fun i => g i ⊤) := by
  let x := fun i => f i ⊤
  let z := fun i => g i ⊤
  have rx : PReg U x := .of_forall fun i => (d i).fst.reg_top
  have rz : PReg U z := .of_forall fun i => (d i).snd.reg_top
  have lx T : Tendsto (fun i => s i * (P i).c.d T (x i)) U.f (𝓝 0) :=
    (h T).congr fun i => congrArg _ ((d i).fst.d _ (X i).c.reg_top).symm
  have lz T : Tendsto (fun i => s i * (P i).c.d T (z i)) U.f (𝓝 (w.view.c.d T ⊤)) := by
    have l := (w.law.top.tendsto T).sub (h T)
    rw [sub_zero,TopHomClass.map_top w.q] at l
    apply l.congr
    intro i
    change s i * (P i).c.d T ⊤ - _ = s i * (P i).c.d T (g i ⊤)
    rw [(d i).snd.d _ (Z i).c.reg_top, ← mul_sub]
    congr 1
    rw [Chart.d,(d i).total]
    exact add_sub_cancel_left ..
  obtain ⟨ax,m⟩ := w.sees rx (fun _ => 0) (fun T _ _ g => (lx T).eventually (lt_mem_nhds g))
  obtain ⟨az,n⟩ := w.sees rz (fun T => w.view.c.d T ⊤)
    (fun T _ _ g => (lz T).eventually (lt_mem_nhds g))
  have sup : w.q x ⊔ w.q z = ⊤ := by
    rw [← map_sup w.q, show x ⊔ z = ⊤ from funext fun i => (d i).top, TopHomClass.map_top w.q]
  have inf : w.q x ⊓ w.q z = ⊥ := by
    rw [← map_inf w.q, show x ⊓ z = ⊥ from funext fun i => (d i).dis.eq_bot, map_bot w.q]
  have E (T) (ht : T ∈ ST.K) :
      w.view.c.d T (w.q x) = 0 ∧ w.view.c.d T (w.q z) = w.view.c.d T ⊤ := by
    have k := bill ht ax az
    rw [sup,inf,zero_bill] at k
    constructor <;> linarith only [m T ht,n T ht,k]
  refine ⟨⟨rx,ax,?_⟩,⟨rz,az,?_⟩,disjoint_iff.mpr inf,ax,az,?_⟩
  · intro T
    have eq : w.view.c.d T (w.q x) = 0 := by
      obtain ⟨V,a,W,b,rfl⟩ := ST.cone.exists_sub T
      simpa [Chart.d] using congrArg₂ (· - ·) (E V a).1 (E W b).1
    exact eq.symm ▸ lx T
  · intro T
    have eq : w.view.c.d T (w.q z) = w.view.c.d T ⊤ := by
      obtain ⟨V,a,W,b,rfl⟩ := ST.cone.exists_sub T
      simpa [Chart.d] using congrArg₂ (· - ·) (E V a).2 (E W b).2
    exact eq.symm ▸ lz T
  · intro T ht
    change w.view.c.d T (w.q x ⊔ w.q z) = w.view.c.d T (w.q x) + w.view.c.d T (w.q z)
    rw [sup,(E T ht).1,(E T ht).2,zero_add]

end Window
end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
