module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Jamb.Auger
public import OAI.NumberTheory.RankCircuits.Crystal.Ratline
public import OAI.NumberTheory.RankCircuits.Lantern.Passive
public import OAI.NumberTheory.RankCircuits.Veil.Hidden
public import OAI.NumberTheory.EllipticRank.Oscillator.Cupping

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

open NSA Growth ScaleSeq Igneous Square Ramp Tunnel Arena.Pt HX Archive Hearth Cipher
open scoped Rack
set_option linter.unusedSectionVars false

variable [PlaceAPI] [Rails]
variable {z : Archive} [z.Ukulele] [z.Printer] [z.RichHarp] [z.Weld] [z.Airtime] {s : Slot} (l : Low s)

namespace Cipher

theorem Fan.onto {cells : Mask → z.Z.Pt} {R : ℕˢ → z.Z.Pt} {shadow} {h}
    (fan : Fan cells R shadow h)
    (ec : ∀ i, z.Exposed l (cells i))
    (er : ∀ k, z.Exposed l (R k))
    (es : z.Exposed l shadow) :
    Fan (fun i => z.onto l (cells i)) (fun k => z.onto l (R k)) (z.onto l shadow) h := by
  constructor
  · change Legal (fun k => z.ontoFit l (R k) (er k).fits)
    have : Legal R := fan.legal
    legal
  · rw [fan.zero,z.onto_zero]
  · intro i
    rw [← (er _).onto_add (ec _)]
    rtrop [fan.step i,(er (hval i+1)).d ((er (hval i)).add (ec i))]
  · rtrop [fan.orth, es.pair (er maskCount)]
  · xrtrop [fan.norm, (er maskCount).norm]

namespace Strip
variable {B : Obj.{0}} {S : Strip z.E B} {x : Packet z.E ⟶ᵢ B}
variable {g : (z.Pool s).Aut}
open Crystal.Deck
variable {P : Irises z.E ⟶ᵢ HPerm (Cell z.E)}
  (stick : z.Sticker g (fun i => steer (P i)))
  (read : ∀ i : z.k.Iris, z.Stop s i.p → Terse (P i) ∧ S.CanRead x (P i))
  (tx : Terse x)
include stick read tx

theorem Meter.pool [Nonempty B] [HFinite B] {θ}
    (m : Meter S θ) {p f c Y} (paid : S.Paid f) (y : z.Fired p (.burn f c) Y) :
    ((g (z.onto l Y)).pair (z.onto l (z.ray x))).val ≤ₐ[Q 499] θ * gain * Ramp.info B := by
  obtain ⟨r,fixes,msg⟩ := unveil l stick read m.terseB m.terse tx
  have ey := Node.exposed l y.output
  have sh := z.exposed_shadowMT l S.hide
  refine ((m.ready.fan m.terseB m.terse).onto l (fun _ => z.exposed_ray l _) (fun _ => z.exposed_ray l _) sh).cap
    (Y:=r (z.onto l Y)) le_rfl (info_nonneg B) m.info m.nonneg m.le (by rtrop) ?_ ?_
  · rw [← fixes,Arena.Obj.Iso.d]
    rtrop only [ey.d sh,Node.distance_mt y.output,m.norm,d_triangle Y z.mt (z.shadowMT S.hide)]
  · intro i
    have e : z.poolAct s (S.mat i) (z.onto l Y) = z.onto l Y := by
      rw [← ey.onto_drive (S.varnish _)]
      exact ((ey.eq_iff (ey.drive (S.varnish _))).mpr (y.hidden paid.1 (paid.2 i))).symm
    rw [pair_comm, ← msg i, ← (r * z.poolAct s (S.mat i) * g⁻¹).pair (z.onto l (z.ray x)),
      Arena.Obj.Iso.mul_apply (g _), Arena.Obj.Iso.inv_apply_apply,
      Arena.Obj.Iso.mul_apply (z.onto l Y),e]
    rtrop

end Strip
end Cipher

namespace Archive
open Crystal.Deck Jamb
attribute [local instance] panelNonempty

variable (z)

theorem opaque_of_mask : z.Opaque := by
  intro s l a c m p x hx g hg
  obtain ⟨P,shade,stick⟩ := hg
  have read (i : z.k.Iris) (hi : z.Stop s i.p) :=
    And.intro (shade i hi).2 (glass_reads _ _ (shade i hi).1)
  have ok := hx.ok
  rw [flare,Tag.ok_burn] at ok
  have uses (j) : (Fuel.pair (duetRow a 0) (ifst c) (duetRow a 1) (isnd c)).Uses (duetRow a j) := by
    obtain e|e : j = 0 ∨ j = 1 := by standardize; fin_cases j <;> simp
    all_goals simp [e]
  have p := (glass_meter z a).pool l stick read (by brief) (glass_paid _ _ ok.1 uses) hx
  rw [zero_mul,zero_mul] at p
  unfold poolPilot
  rtrop only [p]

end Archive
end OAI.NumberTheory.RankCircuits
