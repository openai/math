module

public import OAI.NumberTheory.Langlands.LocalLaws
public import OAI.NumberTheory.Langlands.Genuine
public import OAI.NumberTheory.Langlands.PlacesRestrict
import OAI.NumberTheory.Langlands.Square
import OAI.NumberTheory.Langlands.PointRestrict
import OAI.NumberTheory.Langlands.ProlongExists
import OAI.NumberTheory.Langlands.LocalArcExists

/-! Strict subgroup restriction, with explicitly *inner* ambiguity (`fun:recovery`).

Unlike `Transports` this is for choices at one point. Use alongside
`Transports` (including its pullback and archimedean image assertions). -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery

open Langlands

open _root_.NumberField

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

variable [FullLocal K] [FullLocalBasic K] [GenuineWeil K]

structure Restriction : Prop where
  below (w : Place F) (Q : Prolong K ι w) :
    ∃ P : Prolong K (.id ℚ) (w.restrict (algebraMap ℚ F)), P.pt = Q.pt
  above (v : Place ℚ) (P : Prolong K (.id ℚ) v) : ∃ (w : Place F) (Q : Prolong K ι w), P.pt = Q.pt
  compatible (v : Place ℚ) (P : Prolong K (.id ℚ) v) (w : Place F) (Q : Prolong K ι w)
    (he : P.pt = Q.pt) :
    w.restrict (algebraMap ℚ F) = v ∧
    ∃ g : ClosureHom v.Comp w.Comp,
      Continuous g.base ∧ g.comp P.loc = Q.loc.comp ι
  finite (v : FinPlace ℚ) (P : Prolong K (.id ℚ) v) (w : FinPlace F) (Q : Prolong K ι w)
    (he : P.pt = Q.pt) (g : ClosureHom v.Comp w.Comp) (hc : Continuous g.base)
    (hs : g.comp P.loc = Q.loc.comp ι) :
    ∃ c, ∀ x u,
      ZF.subtype K ι (Q.genuineLocFin (x, u)) =
      ZF.subtype K (.id ℚ) (P.genuineLocFin (LocalWeil.map g hc x, c * u * c⁻¹))
  infinite (v : InfinitePlace ℚ) (P : Prolong K (.id ℚ) v)
    (w : InfinitePlace F) (Q : Prolong K ι w)
    (he : P.pt = Q.pt) (g : ClosureHom v.Comp w.Comp) (hc : Continuous g.base)
    (hs : g.comp P.loc = Q.loc.comp ι) :
    ∃ z, let c := LocalWeil.ofComplex w.Comp z
          ∀ x, ZF.subtype K ι (Q.locInf x) =
            ZF.subtype K (.id ℚ) (P.locInf (LocalWeil.map g hc (c * x * c⁻¹)))


variable [FullLocalMoveFinite K] [FullLocalMoveArch K]

theorem restriction : Restriction K ι := by
  let a : MotionArc K (.id ℚ) ι := .incl K ι rfl
  have tr {x y} (e : x = y) : a.k ∈ PlacePt.transport y x :=
    e ▸ PlacePt.one_mem_transport _
  have inc (z) : ZF.subtype K ι z = ZF.subtype K (.id ℚ) (a.map z) := by
    rw [a.subtype_map]
    change _ = 1 * _ * 1⁻¹
    rw [one_mul, inv_one, mul_one]
  constructor
  · intro w Q
    exact Prolong.exists_pt _ _ Q.pt (by simpa [PlacePt.rational] using (Q.pt.restrict_rational ι).symm)
  · intro v P
    obtain ⟨Q, h⟩ := Prolong.exists_pt ι _ P.pt rfl
    exact ⟨_, Q, h.symm⟩
  · intro v P w Q he
    have hw := Q.pt.restrict_rational ι
    rw [Q.place, ← he, PlacePt.rational, P.place] at hw
    obtain ⟨b, hb⟩ := LocalArc.exists_carries (P := P) (Q := Q) a (tr he)
    exact ⟨hw, b.g, b.continuous, by rw [b.square, hb]; rfl⟩
  · intro v P w Q he g hc hs
    let b : LocalArc P Q := ⟨a, g, hc, hs, tr he⟩
    obtain ⟨c, hc'⟩ := b.movesFinite.inner
    refine ⟨c, fun x u => ?_⟩
    obtain ⟨t, rfl⟩ := Q.proj_surjective x
    have hp : P.proj (b.mapW t) = LocalWeil.map g hc (Q.proj t) := b.proj_mapW t
    rw [inc, ← hp, Q.genuineLocFin_proj, P.genuineLocFin_proj]
    congr 1
    rw [show Q.locFin (t, u) = Q.locW t * Q.locSU u by
      simp [Prolong.locW_apply, Prolong.locSU_apply, ← map_mul]]
    change b.a.map _ = _
    rw [map_mul, ← b.locW_mapW, hc']
    simp [Prolong.locW_apply, Prolong.locSU_apply, ← map_mul]
  · intro v P w Q he g hc hs
    let b : LocalArc P Q := ⟨a, g, hc, hs, tr he⟩
    obtain ⟨c, -, hc'⟩ := b.inner_locInf
    refine ⟨g.archTwistUnits c, fun x => ?_⟩
    rw [inc]
    congr 1
    rw [map_mul (LocalWeil.map g hc), map_mul (LocalWeil.map g hc), map_inv (LocalWeil.map g hc),
      LocalWeil.map_ofComplex, g.archTwistUnits_involutive hc]
    exact hc' x

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery
