module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.QC
public import OAI.NumberTheory.Transcendence.Modularity.Aut.Packets
public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeAPI
import OAI.NumberTheory.Transcendence.Modularity.Classicality.QCMul
import OAI.NumberTheory.Transcendence.Modularity.Aut.GFinite
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmSmooth

/-!
# QC API assembly
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular GLAd Classicality CongruenceSubgroup
open scoped MatrixGroups

namespace QC

private theorem induction' {w} (P : rep w → Prop) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (c : ℂ) x, P x → P (c • x))
    (t : ∀ m i (hw : m+2+2*i=w) x, P (thetaAd m i hw x)) :
    ∀ v, P v := by
  rintro ⟨f,hf⟩
  induction hf using induction with
  | zero => exact zero
  | add _ _ _ _ hx hy => exact add _ _ hx hy
  | smul c _ _ h => exact smul c _ h
  | theta m i hw x => exact t m i hw x

private theorem smooth [Packets] (w) : (rep w).IsSmooth := by
  refine induction' _ ?_ ?_ ?_ ?_
  · simp
  · intro x y hx hy
    filter_upwards [hx,hy] with g e e'
    rw [map_add,e,e']
  · intro c x h
    filter_upwards [h] with g e
    rw [map_smul,e]
  · intro m i hw x
    filter_upwards [(Packets.twisted_adm _ _).smooth x] with g e
    rw [← (thetaAd m i hw).map_ρ, e]

private theorem column [Bridge] [Packets] {w N W : ℕ} [NeZero N] (v : rep w)
    (hv : v ∈ (rep w).Fixed (Kp N)) (hw : w ≤ W) :
    (fun x n : ℕ => (x:ℂ)^w * Q n (v.val 1)) ∈ columns N W := by
  have hK := (co_Kp N).isCompact
  let col : rep w →ₗ[ℂ] (ℕ → ℕ → ℂ) := LinearMap.pi fun x => LinearMap.pi fun n =>
    (x:ℂ)^w • ((Q n).comp ((LinearMap.proj 1).comp (QC w).subtype))
  let U := (columns N W).comap (col.comp ((rep w).avg (Kp N)))
  rw [← (smooth w).avg_of_mem hK hv]
  change v ∈ U
  refine induction' _ (U.zero_mem) (fun _ _ => U.add_mem)
    (fun c _ => U.smul_mem c) ?_ v
  intro m i e z
  change col ((rep w).avg _ _) ∈ columns N W
  rw [← (thetaAd m i e).map_avg (Packets.twisted_adm _ _).smooth (smooth w) hK z,
    Rep.avg_twist _ (fun _ hg => detNegPow_K _ (Kp_le _ hg))]
  let u := (A.rep (m+2)).avg (Kp N) z
  have h := Bridge.principal u ((A.rep _).avg_mem _ z) 1 (one_mem _)
  let f := ((A.form u).isGlobal 1).bundle h
  refine Submodule.subset_span ⟨m+2,i,by omega,by omega,f,?_⟩

  funext x n
  change (x:ℂ)^w * Q n (theta (m+2) i u 1) = _
  rw [Q_theta, map_one, one_mul, Rat.cast_natCast,
    ← Q_gamma, Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N)),
    e, mul_assoc]
  rfl

theorem API.assemblyStep [Bridge] [Packets] : API where
  mul_mem := QC.mul_mem
  smooth := QC.smooth
  columns := column
  Q_realize e v g r hr := by
    change Q r (theta _ _ (e.incl v) g) = _
    rw [Q_theta, Bridge.Q_eq (e.incl v) g r hr, e.incl.map_ρ, A.twisted_ρ,
      LinearMap.smul_apply, map_smul, smul_eq_mul, map_mul (detNegPow _),
      detNegPow_apply _ (a _),
      detAbs_eq, det_a, Ifd.abs_rat (x := Units.mk0 r hr.ne') hr,
      Units.val_inv_eq_inv_val, Units.val_mk0, Rat.cast_inv,
      inv_inv]
    ring
  span_realize w := by
    let U : Submodule ℂ (rep w) :=
      ⨆ (e : Entry) (hw : e.wt = w), LinearMap.range (e.realizeAt hw).toLinearMap
    suffices ∀ x, x ∈ U from top_unique (fun x _ => this x)
    refine induction' _ (U.zero_mem) (fun _ _ => U.add_mem)
      (fun c _ => U.smul_mem c) ?_
    intro m i h z
    let V : Submodule ℂ (A.rep (m+2)) := U.comap (thetaAd m i h).toLinearMap
    refine A.span_induction z (P := (· ∈ V)) V.zero_mem ?_ (fun _ _ => V.add_mem)
    intro f y
    show thetaAd m i h (f.incl y) ∈ U
    exact Submodule.mem_iSup_of_mem (Entry.mk m i f)
      (Submodule.mem_iSup_of_mem h ⟨y,rfl⟩)

end QC
end OAI.NumberTheory.Transcendence.Modularity
