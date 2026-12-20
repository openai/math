module
public import OAI.NumberTheory.ShaFiniteness.Bin.Rack
public import OAI.NumberTheory.ShaFiniteness.Fee.ProbeBite

/-!
# Probe grading
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.FS.Bin.Rack
open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR WC Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)

set_option synthInstance.maxSize 4096

variable {D : Script} [TapeTheory] {S : FS D} {b : S.Bin} {e : Gate →* Gate}
  {h : b.Respects e} (r : Rack h) (s : S.menu) (p : Fee.Probe D)

private theorem cls_suffix (v : Option Stamp) (x : (b.vHi s).sub)
    (k : (b.vHi s).incl x ∈ S.suffix s v) :
    (b.vLo s).cls _ x ∈ r.cabinet.suffix s v := by
  change _ ∈ (Fee.request S.menu s.val v).elim ⊤ (fun t => (b.res s t).ker)
  rw [Cabinet.suffix] at k
  cases req : Fee.request S.menu s.val v with
  | none => exact Cut.mem_top
  | some t =>
    rw [req] at k
    have kt := (Fee.request_spec req).2
    change _ ∈ (b.res s t).ker
    rw [Hom.mem_ker,b.res_intervalMap kt,Hom.intervalMap_cls,Cut.cls_eq_zero,
      Hom.incl_subMap, Hom.mem_ker.mp k]
    exact Cut.zero_mem _

private theorem cls_act {T : D.Bop} (kt : T.Rat) (kp : T.Pure) (x : (b.vHi s).sub) :
    ∃ y : (b.vHi s).sub,
      (b.vHi s).incl y = (S.slot s).act T ((b.vHi s).incl x) ∧
      (r.cabinet.slot s).act T ((b.vLo s).cls _ x) = (b.vLo s).cls _ y := by
  use ((S.slot s).act (D.rename e T)).subMap _ _ (h.stable_vHi s kt) x
  erw [Hom.incl_subMap]
  constructor
  · rw [D.rename_pure e kp]
  · change b.patch s s _ _ = _
    rw [patch,Hom.patch_eq (h.stable_vLo s kt) (h.stable_vHi s kt)]
    rfl

private theorem cls_probe (x : (b.vHi s).sub) (k : (b.vHi s).incl x ∈ S.probe s p) :
    (b.vLo s).cls _ x ∈ r.cabinet.probe s p := by
  rw [Cabinet.probe_eq_comap,Hom.mem_comap,Cabinet.mem_web] at k ⊢
  intro i
  obtain ⟨y,ey,ey'⟩ := r.cls_act s p.okB.rat p.okB.pure x
  rw [ey']
  obtain ⟨z,ez,ez'⟩ := r.cls_act s (D.rat_lift (Op.rat_block p.block i _))
    (fun _ => Op.pure_block ..) y
  refine ez' ▸ r.cls_suffix s _ z ?_
  rw [ez,ey]
  exact k i

theorem resizes : r.cabinet.Resizes s ⊤ := by
  intro t ht
  rw [Hom.map_top,Hom.range_eq_top.mpr (r.cabinet.res_surjective ht)]
  change (h.slot t).obj.vol = (h.slot s).obj.vol * _
  rw [h.slot_vol,h.slot_vol]
  field_simp [s.val.width_pos.ne']

theorem part_probe : b.part s (S.probe s p) = r.cabinet.probe s p := by
  apply eq_of_len_eq
  · exact Hom.map_le.mpr (fun x => r.cls_probe s p x)
  rw [part,Cut.len_part,gap,inf_comm _ (S.probe s p),inf_assoc,
    inf_eq_right.mpr (b.vLe s)]
  unfold vLo vHi
  erw [b.fine_hi.good.len_probe_inf_view s p b.sp_hi,b.fine_lo.good.len_probe_inf_view s p b.sp_lo,
    S.tie.len_view s b.fine_lo.good,S.tie.len_view s b.fine_hi.good,
    r.cabinet.len_probe_eq s (r.resizes s)]
  change _ = (h.slot s).obj.vol * p.keep S.menu _
  rw [h.slot_vol,mass,wt,mul_sub,sub_mul]

theorem pre_probe :
    b.pre s (r.cabinet.probe s p) = b.vLo s ⊔ (S.probe s p ⊓ b.vHi s) := by
  rw [← r.part_probe,b.pre_part, inf_comm]

end OAI.NumberTheory.ShaFiniteness.FS.Bin.Rack
