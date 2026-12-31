module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Rig
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.HubAPI

/-! # Projection rig of a chart -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
open Thick
open scoped Ac

variable {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {D : ℝ}
  {A : Source s Ω D} {L : Panel.Law Ω} {ν : Digits}

lemma Rig.Fit.cut (h : Rig.Fit D ν) : FitsCut D ν := ⟨h.1,h.2⟩

namespace Chart

abbrev rig (C : Chart A) : Rig r D A.clock where
  row := C.row
  proj := C.proj
  room _ v := A.rooms v.val _
  mark := C.mark
  digit := C.digit
  digits := C.digits

namespace Law

variable {C : Chart A}

lemma digit_bot (h : C.Law) (g : FitsCut D ν) (q) : C.digit ν q 0 = ⊥ := by
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [Sb.rk_bot, h.len_digit g, max_eq_right (min_le_right ..), mul_zero]

lemma digits_le (h : C.Law) (g : FitsCut D ν) {d z} :
    C.digits ν d ≤ z ↔ ∀ q, C.digit ν q (d q) ≤ z := by
  rw [digits, Finset.sup_le_iff]
  refine ⟨fun f q => ?_, fun f q _ => f q⟩
  by_cases w : d q = 0
  · rw [w, h.digit_bot g]
    exact bot_le
  exact f q (Finsupp.mem_support_iff.mpr w)

lemma digits_join (h : C.Law) (g : FitsCut D ν) (d e) :
    C.digits ν (d ⊔ e) = C.digits ν d ⊔ C.digits ν e := by
  apply eq_of_forall_ge_iff
  intro z
  rw [h.digits_le g, sup_le_iff, h.digits_le g, h.digits_le g, ← forall_and]
  refine forall_congr' fun q => ?_
  rw [Finsupp.sup_apply, (h.mono_digit g q).map_sup, sup_le_iff]

lemma single (h : C.Law) (g : FitsCut D ν) (q w) :
    C.digits ν (Finsupp.single q w) = C.digit ν q w := by
  apply eq_of_forall_ge_iff
  intro z
  rw [h.digits_le g]
  refine ⟨fun f => by simpa using f q, fun f q' => ?_⟩
  by_cases e : q = q'
  · rw [← e, Finsupp.single_eq_same]
    exact f
  rw [Finsupp.single_eq_of_ne (Ne.symm e), h.digit_bot g]
  exact bot_le

lemma rig_law (h : C.Law) (api : HubAPI) (hA : A.Good L) : C.rig.Law where
  flat := hA.tower.flat 0
  rank g := h.len g.cut
  self g := by
    apply (h.epic g.cut).cancel.mp
    dsimp [Rig.gen, rig]
    rw [← A.ar.gen.map_seq, h.send_proj g.cut g.cut le_rfl, Mor.seq_aid]
  trans g j k a b := by
    apply (h.epic g.cut).cancel.mp
    dsimp [Rig.gen, rig]
    rw [← Mor.seq_assoc, ← A.ar.gen.map_seq, h.send_proj g.cut j.cut a, ← A.ar.gen.map_seq,
      h.send_proj j.cut k.cut b, ← A.ar.gen.map_seq, h.send_proj g.cut k.cut (a.trans b)]
  epic g j := h.proj_epic g.cut j.cut
  ker g j := h.proj_ker g.cut j.cut
  digits_sup g _ _ _ _ := h.digits_join g.cut _ _
  single g q _ _ := h.single g.cut q _
  d_digit g q _ _ _ := h.d_digit g.cut q _
  push_digit g j a q eq w _ _ := by
    simpa [eq] using h.proj_digit g.cut j.cut a q w
  mono_mark g _ _ hy a := by
    have e := h.join g.cut (hy.mono a) hy
    rw [sup_eq_right.mpr a] at e
    exact sup_eq_right.mp e.symm
  push_mark g j := h.proj_mark g.cut j.cut
  hub g v := api hA h g.cut v.val

end Law
end Chart
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
