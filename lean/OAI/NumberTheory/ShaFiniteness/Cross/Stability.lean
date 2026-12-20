module

public import OAI.NumberTheory.ShaFiniteness.Cross.Sweep

/-!
# Stability via insertion-equivariant evaluation
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Cross.Sweep
open OAI.NumberTheory.HeckeWeil.AR WC Stage Stage.Obj Function

variable {V : Type} {wt : V → ℝ} {W : WC wt} {n : ℕ}
    {S : W.Face} {D : W.Bundle} {B : Fin (n+1) → W.Bundle}
    (A : Sweep S D B)

variable {f : S.obj ⟶ₒ S.obj}
    (he : ∀ i : Fin n, (A.ev i.castSucc).comp (A.insert i) = f.comp (A.ev i.succ))
include he

theorem stable_of {M} (h : f.Stable M) (hi : Injective f) : A.Stable M := by
  intro i
  rw [← Hom.comp_comap, he, Hom.comp_comap, h.comap_eq hi]

/-- Stability on a bar by a local action specializing between adjacent instants,
with specializing left inverse. -/
theorem stable_trace [W.Sound] {M} (h : f.Stable M) (v)
    (hs : ∀ i : Fin n, ∃ k t u, (A.slot i.succ).Spec (A.slot i.castSucc) f v t ∧
      (A.slot i.castSucc).Spec (A.slot i.succ) k v u ∧ LeftInverse k f)
    {d} (hd : 0 ≤ d) :
    (A.bar v hd).Stable (S.trace v d M) := by
  intro i
  obtain ⟨k,t,u,hf,hk,hl⟩ := hs i
  let g : S.bar v d ⟶ₒ S.bar v d := hf.bar d
  have hs : g.Stable (S.trace v d M) := hf.bar_map_le d h
  have hi : Injective g := (hf.bar_leftInverse hk hl d).injective
  have he' : ((A.bar v hd).ev i.castSucc).comp ((A.bar v hd).insert i) =
      g.comp ((A.bar v hd).ev i.succ) :=
    ((A.integral_insert i).specialize v).bar_square
      ((A.integral_ev i.castSucc).specialize v) ((A.integral_ev i.succ).specialize v)
      hf (he i) d
  rw [← Hom.comp_comap, he', Hom.comp_comap, hs.comap_eq hi]

end OAI.NumberTheory.ShaFiniteness.Cross.Sweep
