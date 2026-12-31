module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Posted
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Drum.Bell

/-! Positive fee on transmission-invariant cuts. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
open EN Lab

namespace Halo

variable {R : Arith} [LMS.CompletionTheory.{0}] {v : R.Place} (h : Halo v)
  {r : Regs finiteKit.groupoid R} (X : Row R.B)
  {Γ : Geo finiteKit} (P : Poster v.system r Γ)

theorem fee_listen (Y : ALab finiteKit) (U : Alphabet)
    (q : State Γ Y.lab) (center : v.system.Centered (P.showAt q))
    (send : Emits Y q 0)
    (empty : ∀ t, 0 ≤ t → Emits Y (anchor Γ Y.lab t) 0)
    (hot : ∃ t, 0 ≤ t ∧ Emits Y (anchor Γ Y.lab t) q)
    (u : (cabin r X (Y.lab.prod U)).bdl.Cut)
    (fix : r.weave X.bdl (Cross.tx Y U).port (r.weave X.bdl (.left _ Y.lab) u) =
      r.weave X.bdl (.left _ Y.lab) u) :
    0 ≤ h.fee r X (route r (.left _ U) (P.showAt q)) u := by
  rw [fee, ← P.show_left]
  apply h.value_nonneg
  intro t
  have le := P.listen X Y U q send empty hot (h.ray _ u t) (by
    rw [← h.ray_left, ← h.ray_gate, fix])
  have le' := pow_le_pow_left₀ dist_nonneg le 2
  rw [h.cross _ _ _ _ center] at le'
  have dist_eq : dist (P.showAt (q ⊗ₑ (0 : State Γ U))) 0 = dist (P.showAt q) 0 := by
    let p := Port.left Y.lab U
    have zero : route r (v := v) p 0 = 0 := Port.sys_zero _ _
    rw [P.show_left, ← zero]
    exact Port.dist_sys _ _ _ _
  rw [echo_dist_zero, dist_eq]
  exact le'

end Halo
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

/-! Quiet emitting signals. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
open EN Lab

namespace Drum

variable {R : Arith} [Ambient R] {K : GField} {S : Static} {M : Mount S R} {C : Climate S}
  (d : Drum R K) (h : M.Valid)

private theorem tx_fix (hc : C.Valid)
    (Y : ALab finiteKit) (U : Alphabet)
    (read : K.G → _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port Y.lab (Y.lab.prod U)) {t : ℝ} (ht : 0 ≤ t) (m : Motion d.w) :
    let u := d.link h (fun g => m.run (C.tag (read g) t))
    M.r.weave d.bundle (Cross.tx Y U).port (M.r.weave d.bundle (.left _ Y.lab) u) =
      M.r.weave d.bundle (.left _ Y.lab) u := by
  dsimp only
  rw [← d.link_port, ← d.link_port]
  congr 1
  funext g
  simp_rw [← m.run_port, ← C.tag_trans]
  exact congrArg _ (hc.tag_eq_hot ht (fun _ _ => Iff.rfl))

variable [LMS.CompletionTheory.{0}] {v : R.Place} (l : Halo v)
  {Γ : Geo finiteKit} (P : Poster v.system M.r Γ)
  {I : Type} [Finite I] (r : Recipe K.G I)

theorem quiet (hc : C.Valid) (pos : 0 ≤ r.theta)
    (q : State Γ r.Hot) (center : v.system.Centered (P.showAt q))
    (send : Emits (hub r) q 0)
    (empty : ∀ t, 0 ≤ t → Emits (hub r) (anchor Γ r.Hot t) 0)
    (hot : ∃ t, 0 ≤ t ∧ Emits (hub r) (anchor Γ r.Hot t) q)
    (emit : ∀ i g, Emit (tip r i) (A := r.Hot) ⟨far r i g, trivial⟩ q 0) :
    d.Quiet h r C (d.bell l (P.showAt q)) where
  low m := by
    unfold bell
    apply l.fee_listen d.row P (hub r) r.stock.Rest q center send empty hot
    exact d.tx_fix h hc (hub r) r.stock.Rest r.rod pos m
  common i g x _ := by
    rw [d.link_port, bell, ← P.show_companion r i g q (emit i g)]
    exact l.fee_apart M.r d.row (listen_apart r i g) (P.showAt q) center _

end Drum
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
