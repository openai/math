module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BackdropAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Descend

/-!
# Lifting evaluated Laurent gauges with a pole estimate
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AlgebraicGeometry.Langlands

open Wall Filter _root_.OAI.NumberTheory.Langlands.Witt
open scoped Witt.Bounded.SupNorm

variable {n : ℕ} {E : Type} {G : Ground} {F : FieldOver G}
  {D : CFF.FunctionField G.k} {T U : Finset D.Places}
  {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

namespace FieldBudget

def Rate (x : Laurent G.p (D.reg T)) (c : ℝ) : Prop :=
  ∀ (w : T) i, -c ≤ (D.ord w.val (x.digit i) : ℝ)

lemma eventually_rate {x : Laurent G.p (D.reg T)}
    (hx : (Laurent.map (D.reg T).val.toRingHom x).Temper D) :
    ∀ᶠ c in atTop, Rate x c := by
  refine eventually_all.mpr (fun w : T => ?_)
  obtain ⟨a,ha⟩ := hx w
  refine (eventually_ge_atTop (-a : ℝ)).mono (fun c hc i => ?_)
  refine (neg_le.mp hc).trans ?_
  exact_mod_cast (show a ≤ D.ord w.val (x.digit i) from by specialize ha i; rw [Laurent.digit_map] at ha; exact ha)

end FieldBudget
open FieldBudget

namespace Gauge

def Charge (x : Gauge n E (Laurent G.p (D.reg T))) (c : ℝ) : Prop :=
  (∀ e i j, Rate (matrix x e i j) c) ∧ (∀ e i j, Rate (matrix x⁻¹ e i j) c)


lemma eventually_charge [Finite E] {x : Gauge n E (Laurent G.p (D.reg T))}
    (h : (map (Laurent.map (D.reg T).val.toRingHom) x).Temper D) :
    ∀ᶠ c in atTop, x.Charge c := by
  rw [Temper, ← map_inv] at h
  refine Eventually.and ?_ ?_ <;>
    refine eventually_all.mpr (fun e => eventually_all.mpr (fun i =>
      eventually_all.mpr (fun j => eventually_rate ?_)))
  · exact h.1 e i j
  · exact h.2 e i j

variable {r c : ℝ} (hc : 0 ≤ c)
  (Γ : CFF.Frame F.K U A) (h : T ⊆ U) (hr : 0 ≤ r) (hb : LegsBound Γ T r)

include hc hr hb

lemma Charge.eval {x : Gauge n E (Laurent G.p (D.reg T))} (hx : x.Charge c) :
    ∃ y : Gauge n E (Witt.Bounded G.p (F.perf A).B),
      map Witt.Bounded.toLaurent y = map (Laurent.map (F.evalReg D Γ h).toRingHom) x ∧
      y.Pole (r*c) := by
  set f := (F.evalReg D Γ h).toRingHom
  have key {z : Laurent G.p (D.reg T)} (hz : Rate z c) (i) :
      ‖(Laurent.map (p := G.p) f z).digit i‖ ≤ Real.exp (r*c) := by
    rw [Laurent.digit_map]
    exact F.norm_evalReg_le D Γ h hr hc (fun _ _ hw => hb _ hw _) _ (fun _ hw => hz ⟨_,hw⟩ _)
  have lift {z : Laurent G.p (D.reg T)} (hz : Rate z c) : ∃ y, Witt.Bounded.toLaurent y = Laurent.map (p := G.p) f z :=
    ⟨_,Witt.Bounded.toLaurent_mk _ ⟨_,key hz⟩⟩
  obtain ⟨y,hy⟩ : ∃ y : Gauge n E (Witt.Bounded G.p (F.perf A).B),
      map Witt.Bounded.toLaurent y = map (Laurent.map f) x := by
    rw [map_range_iff Witt.Bounded.toLaurent_injective,← map_inv]
    exact ⟨fun e i j => lift (hx.1 e i j),fun e i j => lift (hx.2 e i j)⟩
  have pole {x : Gauge n E (Laurent G.p (D.reg T))}
      {y : Gauge n E (Witt.Bounded G.p (F.perf A).B)} (hx : ∀ e i j, Rate (matrix x e i j) c)
      (hy : map Witt.Bounded.toLaurent y =
        map (Laurent.map (p := G.p) f) (n := n) (E := E) x) :
      (matrix y).Pole (r*c) := by
    intro e i j
    apply Witt.Bounded.norm_le.mpr
    have he : (matrix y e i j).toLaurent = Laurent.map f (matrix x e i j) :=
      congrArg (fun z => matrix z e i j) hy
    intro d
    rw [Witt.Bounded.digit,he]
    exact key (hx e i j) d
  exact ⟨y,hy,pole hx.1 hy,pole hx.2 (by rw [map_inv,map_inv,hy])⟩

lemma Charge.evalWB {x : Gauge n E (WittVector G.p (D.reg T))}
    (hx : (laurent x).Charge c) :
    ∃ y, map WB.witt y = map (WittVector.map (F.evalReg D Γ h).toRingHom) x ∧
      y.Pole (r*c) := by
  obtain ⟨y,hy,hp⟩ := hx.eval hc Γ h hr hb
  rw [← laurent_map] at hy
  set z := map (WittVector.map (F.evalReg D Γ h).toRingHom) x
  have lift {a b} (he : map Witt.Bounded.toLaurent a =
      laurent (n := n) (E := E) (R := (F.perf A).B) (p := G.p) b) (e i j) :
      ∃ w, WB.toBounded w = matrix a e i j := by
    have he' : (matrix a e i j).toLaurent = Laurent.of (matrix b e i j) :=
      congrArg (fun g => matrix g e i j) he
    exact (WB.exists_toBounded _).mpr (by
      intro d hd; rw [Witt.Bounded.digit,he',Laurent.digit_of_neg _ hd])
  obtain ⟨u,hu⟩ := (map_range_iff WB.toBounded_injective _).mpr
    ⟨lift hy, lift (b := z⁻¹) (by rw [map_inv,map_inv,hy])⟩
  refine ⟨u,laurent_injective ?_,?_⟩
  · rw [← hy,← hu]; ext; exact WB.of_witt _
  · subst y
    exact (pole_map_isometry WB.toBounded WB.norm_toBounded ..).mp hp

end Gauge
end OAI.NumberTheory.Langlands.LatticeModifications
