module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.SpreadIrred
public import OAI.NumberTheory.Transcendence.MumfordTate.J.AdelicNodes
import OAI.NumberTheory.Transcendence.MumfordTate.J.SpreadLang
import OAI.NumberTheory.Transcendence.MumfordTate.J.DensityCycle
import OAI.NumberTheory.Transcendence.MumfordTate.J.BoundaryBasic

/-! # Conclusion: algorithm for spread, Lang boundary -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Groups Arith.Local

namespace Cover
open Density Residual

local notation "GLm" => GeneralLinearGroup.map

variable {n : Type} [DecidableEq n] [Fintype n]
    {G : Model n} {c : Cover G} {b : ℕ} {p : Nat.Primes}

private lemma lift_fixed (h : G.Spread b) (hp : b < p.val)
    {x} (hx : x ∈ G.pts (kbar p)) (hf : GLm (frobenius _ p.val) x = x) :
    ∃ x' ∈ G.pts ℤ_[p], red p x' = x := by
  let i := castFp (K := kbar p) p.val
  obtain ⟨z,rfl⟩ := exists_GL_map i i.injective x fun k =>
    (mem_range_castFp _).mpr (grid_entries _ ((mem_fixed _).mpr hf) k)
  obtain ⟨x,hx,e⟩ := h.lift hp ((G.map_mem_iff i i.injective).mp hx)
  exact ⟨x,hx,by rw [← e]; rfl⟩

private lemma at_inv (h : c.Spread b) (hp : b < p.val) (hg : c.ModGood p)
    [IsDomain (c.H.Coord (kbar p))]
    {g : GQp p} (hf : IsGeoFrob g p.val) {z} (hz : z ∈ c.Z (Qpbar p)) :
    ∃ x ∈ G.pts ℤ_[p], ∃ a ∈ c.boundary p x, a g⁻¹ = z := by
  have hi := Inverted.kbar hp
  have := h.upstairs.smooth hi
  have hz' := hg.reduce_Z.mapsTo hz
  obtain ⟨y,hy,e⟩ := Model.Lang.surjective p.val _ (h.upstairs.closureIdeal hi)
    (fun {S} _ _ => h.upstairs.group (hi.map (algebraMap _ _))) hz'.1
  have fixed : GLm (frobenius _ p.val) (c.q y) = c.q y := by
    rw [← hg.iso.q_map _ hy, (inv_mul_eq_iff_eq_mul.mp e),
      hg.iso.q_mul hy hz'.1, hz'.2, mul_one]
  obtain ⟨x,hx,ex⟩ := lift_fixed h.downstairs hp (hg.iso.q_mem hy) fixed
  obtain ⟨w,hw,ew⟩ := (hg.fiber_bij hx).surjOn (show y ∈ c.fiber _ from ⟨hy,ex.symm⟩)
  refine ⟨x, hx, delta w, ⟨w,hw,rfl⟩,
    hg.reduce_Z.injOn (hg.delta_Z hw g⁻¹) hz ?_⟩
  have act : MulSemiringAction.toRingHom _ (kbar p) g⁻¹ = frobenius _ p.val :=
    RingHom.ext hf.inv_res
  rw [hg.delta_reduce hw, ew, act, e]

theorem Spread.boundary (h : c.Spread b) (hp : b < p.val) (hg : c.ModGood p)
    [IsDomain (c.H.Coord (kbar p))] :
    c.BoundarySurjective p := by
  obtain ⟨g,hf⟩ := exists_geoFrob p
  intro a ha hm hu hmul
  obtain ⟨x,hx,d,hd,e⟩ := at_inv h hp hg hf (hm g⁻¹)
  have unram t ht : d t = a t :=
    (hg.boundary_inertia hd ht).trans (hu t ht).symm
  have eg := unram (g * g⁻¹) (by simp)
  rw [boundary_cocycle hd, hmul, e] at eg
  have he : d = a := funext ((IsFrob.local_geo hf).induction
    (isClosed_eq (boundary_continuous hd) ha) unram (fun t ht => by
      rw [boundary_cocycle hd, hmul, ht, mul_right_cancel eg]))
  exact ⟨x,hx,he ▸ hd⟩

end Cover

open ACF ACF.Spread Effective

theorem SpreadAlgorithm.assemblyStep [BoundaryToolkit] [Logic] [EnumQbar]
    [Cover.FinitenessToolkit] :
    SpreadAlgorithm where
  can := by
    eff_intro' n G c μ ν hc r s hg hh
    eff_obtain d hd := Model.can_spread n G μ hg r
    any_goals try eff
    eff_obtain t ht := Model.can_spread (Fin c.m) c.H ν hh s
    any_goals try eff
    eff_obtain u hu := Cover.can_qBound n G c hc
    any_goals try eff
    eff_obtain v hv := BoundaryToolkit.spread n G c hc
    any_goals try eff
    eff_use max (max d t) (max u v)
    · eff
    intro b hb
    simp only [ge_iff_le, max_le_iff] at hb
    have hG := (hd b hb.1.1).1
    obtain ⟨hH,dom⟩ := ht b hb.1.2
    have sp : c.Spread b :=
      ⟨hG, hH, fun h => hc.iso.toIsHom.extendClosure (hH.closureIdeal h) (hG.closureIdeal h),
        fun h => hu (h.weaken' hb.2.1) (hH.closureIdeal h) (hG.closureIdeal h) (hH.smooth h)⟩
    have modGood (p : Nat.Primes) (hp : b < p.val) := hv p (hb.2.2.trans_lt hp)
    exact ⟨sp, modGood, fun p hp => by
      have := dom p hp
      exact sp.boundary hp (modGood p hp)⟩

end OAI.NumberTheory.Transcendence.MumfordTate.J
