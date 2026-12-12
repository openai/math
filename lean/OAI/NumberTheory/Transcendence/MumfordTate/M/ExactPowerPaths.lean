module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSuitable
public import OAI.NumberTheory.Transcendence.MumfordTate.L.CuspDisk
import OAI.NumberTheory.Transcendence.Curves.PathTopology
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# Loop control under a power map

Every loop comes from the new base after adjusting at the cusp.
The reason: while we may also have removed some extra points in the
pullback, removing points is surjective on paths.
-/

noncomputable section

open Path.Homotopic.Quotient

namespace OAI.NumberTheory.Transcendence.MumfordTate

open Curves

variable {B C : L.Base} {e : ℕ}

namespace L.Base

variable {x y : B.plane} {p : πpath x y}

public theorem LocalPath.symm (hp : LocalPath p) : LocalPath p.symm := by
  obtain ⟨p,rfl,hp⟩ := hp
  rw [← mk_symm]
  exact ⟨_, rfl, fun t => hp _⟩

end L.Base

namespace M.Trellis.Power

open L.Base

variable (h : Power B C e)

public theorem head_local : LocalPath h.head :=
  ⟨_, h.head_eq.symm, h.inCusp⟩

public theorem map_local {x y : B.plane} {p : πpath x y} (hp : LocalPath p) :
    LocalPath (p.map h.map) := by
  obtain ⟨p,rfl,hp⟩ := hp
  rw [← mk_map]
  exact ⟨_, rfl, fun t => (h.cusp (hp t)).trans C.anchor_lt⟩

public theorem path_local {x : B.plane} {p : πpath B.anchor x} (hp : LocalPath p) :
    LocalPath (h.path p) :=
  h.head_local.trans (h.map_local hp)

open Topology Analytic in
lemma surj {E : Set ℂ} (ho : IsOpen E) (s : B.plane ⊆ E) (x y : B.plane) :
    Function.Surjective (fun p : πpath x y => p.map (.inclusion s)) := by
  have hd := pureDim_complex.subtype ho
  have := hd.cManifold
  refine (paths_removal (fun z => by rw [(hd z).cdim_eq]; decide) (.inclusion s)
    (IsInducing.of_comp_iff .subtypeVal |>.mp .subtypeVal) ?_).2.2 x y
  exact (B.poles.finite_toSet.countable.preimage Subtype.val_injective).mono
    (fun z hz => not_not.mp fun hz' => hz ⟨⟨z,hz'⟩,rfl⟩)

lemma adjust (γ : πpath (h.map B.anchor) (h.map B.anchor)) :
    ∃ (β : B.Loop) (c : πpath (h.map B.anchor) (h.map B.anchor)),
      LocalPath c ∧ β.map h.map = γ.trans c := by
  induction γ with | mk p =>
  let E := (fun z : ℂ => z ^ e) ⁻¹' C.plane
  have ho : IsOpen E := (isOpen_U _).preimage (by fun_prop)
  have s : B.plane ⊆ E := fun z hz => h.ordinary ⟨_,hz⟩
  have hc := ((isCoveringMapOn_npow (𝕜 := ℂ) e (by exact_mod_cast h.pos.ne')).mono
    (show C.plane ⊆ _ from fun z hz => C.ne_zero ⟨z,hz⟩)).isCoveringMap_restrictPreimage _
  let f : C(E, C.plane) := ⟨_,hc.continuous⟩
  let i := ContinuousMap.inclusion s
  obtain ⟨g,hg,h0⟩ := hc.exists_path_lifts p.toContinuousMap (i B.anchor) p.source
  have e1 : h.map B.anchor = f (g 1) := ((congrFun hg 1).trans p.target).symm
  have ea : ‖(g 1 : ℂ)‖ = B.a := by
    rw [← B.norm_a]
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) h.pos.ne').mp
    rw [← norm_pow, ← norm_pow]
    exact congrArg (fun z : C.plane => ‖(z:ℂ)‖) e1.symm
  have lt := ea.trans_lt B.anchor_lt
  let x : B.plane := ⟨_, B.plane_of_cusp (B.pos_real.trans_eq ea.symm) lt.le⟩
  obtain ⟨q,hq⟩ := exists_inCusp (x := x) lt
  let lift : Path (i B.anchor) (g 1) := ⟨g,h0,rfl⟩
  let tail : Path (g 1) (i B.anchor) := q.symm.map i.continuous
  obtain ⟨β,hβ⟩ := surj ho s B.anchor B.anchor (.mk (lift.trans tail))
  change β.map i = _ at hβ
  refine ⟨β,.mk ((tail.map f.continuous).cast e1 rfl), ⟨_, rfl, fun t =>
    (h.cusp (hq _)).trans C.anchor_lt⟩, ?_⟩
  change β.map (f.comp i) = _
  rw [map_comp, hβ, ← mk_map, Path.map_trans, ← mk_trans]
  have he : p = (lift.map f.continuous).cast rfl e1 := Path.ext hg.symm
  rw [he]
  rfl

public lemma loops_post (γ : C.Loop) :
    ∃ β c, LocalPath c ∧ h.loop β = γ.trans c := by
  obtain ⟨β,c,hc,hβ⟩ := h.adjust (h.head.symm.trans (γ.trans h.head))
  refine ⟨β, _, h.head_local.trans (hc.trans h.head_local.symm), ?_⟩
  simp [loop, path, hβ, trans_assoc]

public lemma loop_symm (β : B.Loop) : h.loop β.symm = (h.loop β).symm := by
  simp [loop, path, trans_assoc]

public lemma loops_pre (γ : C.Loop) :
    ∃ (β : B.Loop) (c : C.Loop), LocalPath c ∧ h.loop β = c.trans γ := by
  obtain ⟨β,c,hc,hβ⟩ := h.loops_post γ.symm
  exact ⟨β.symm,_,hc.symm,by simp [loop_symm, hβ]⟩

end M.Trellis.Power
end OAI.NumberTheory.Transcendence.MumfordTate
