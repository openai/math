module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.Intrinsic
public import OAI.NumberTheory.Langlands.LocalLaws
import OAI.NumberTheory.Langlands.MackeyWeil
import OAI.NumberTheory.Langlands.LocalArcExists
import OAI.NumberTheory.Langlands.MotionArc.ArcCompare
import OAI.NumberTheory.Langlands.PlacePt.TransportLift

/-! Transport of the recovered maps, with K° ambiguity.

A compatible closure square is realizable by a local arc that is `Strict` (i.e.,
local maps commute on the nose). Its compact lift differs from a given one only by
an element of K°. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery

open Langlands

open _root_.NumberField

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

omit [Stabilizers K] in
theorem isNeutral_of [ComponentArtin K] {z : ZF K ι} (ht : z.1 = 1)
    (hg : ZF.gal K ι z = 1) : IsNeutral K ι z := by
  refine ⟨ht, ?_⟩
  rw [← ComponentArtin.ker_eq]
  change TimeGroup.gal K (ZF.subtype K ι z) = 1
  rw [← ZF.galMap_gal, hg, map_one]

variable {K ι} {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}

omit [Stabilizers K] in
private theorem restricts_of_strict [ComponentArtin K] {S T : Type}
    {a : MotionArc K ι ι'} {p : T → ZF K ι} {q : S → ZF K ι'} {f : S → T}
    (b : MotionArc K ι ι') (h : b.f = a.f)
    (he : ∀ s, p (f s) = b.map (q s))
    (hr : ∀ t, t ∈ Set.range f ↔ p t ∈ Set.range b.map) :
    Restricts a p q f := by
  constructor
  · have hb : a.f.base = b.f.base := by rw [h]
    refine ⟨(1, a.ratio b hb), isNeutral_of K ι rfl (a.ratio_gal b h.symm hb), fun s => ?_⟩
    rw [a.ratio_map, he]
  · intro t
    rw [hr, a.mem_range_map, b.mem_range_map, h]

open Langlands.LocalWeil in
theorem transports
    [ComponentArtin K] [FullLocal K] [FullLocalLaws K] [GenuineWeil K]
    (a : MotionArc K ι ι') : Transports K ι ι' a where
  square v w P Q := by
    constructor
    · rintro ⟨g, hc, hs⟩ x
      -- as in LocalArc.exists_square
      rw [LocalArc.carries_norm]
      have hh t : g.bar (P.loc.bar t) = Q.loc.bar (a.f.bar t) :=
        congrArg (fun f => f.bar t) hs
      rw [← hh, (g.isometry_bar hc).norm_map_of_map_zero (map_zero _)]
    · intro h
      obtain ⟨k, hk, hg⟩ := PlacePt.exists_transport _ h
      let c : MotionArc K ι ι' := ⟨a.f, k, by rw [hg, a.eq]⟩
      obtain ⟨b, hb⟩ := LocalArc.exists_carries (P := P) (Q := Q) c hk
      exact ⟨b.g, b.continuous, by rw [b.square, hb]⟩
  finite v w P Q g hc hs := by
    obtain ⟨c, hc', hg⟩ := LocalArc.exists_square P Q _ g hc hs
    obtain ⟨b, hb, hf, hg', -⟩ := c.exists_strictFinite
    have : b.g = g := hg'.trans hg
    subst this
    exact restricts_of_strict b.a (hf.trans hc') hb.genuine b.mem_range_weilFin
  infinite v w P Q g hc hs := by
    obtain ⟨c, hc', hg⟩ := LocalArc.exists_square P Q _ g hc hs
    obtain ⟨b, hb, hf, hg'⟩ := c.exists_strictArch
    have : b.g = g := hg'.trans hg
    subst this
    exact restricts_of_strict b.a (hf.trans hc') (fun x => (hb x).symm) hb.mem_range
  range_infinite v w g hc x := by
    have h z : map g hc (ofComplex _ (g.archTwistUnits z)) = ofComplex _ z := by
      rw [map_ofComplex, g.archTwistUnits_involutive hc]
    constructor
    · rintro ⟨y, rfl⟩
      rcases absDegree_arch (K := w.Comp) with hw | hw
      · exact Or.inl hw
      · right
        obtain ⟨z, rfl⟩ := surjective_ofComplex hw y
        rw [map_ofComplex, toGalois_ofComplex]
    · rintro (hw | hx)
      · induction x using arch_cases with
        | pos z => exact ⟨_, h z⟩
        | neg _ z =>
          exact ⟨ofComplex _ (g.archTwistUnits z) * j _, by rw [map_mul, h, map_j _ _ hw]⟩
      · obtain ⟨z, rfl⟩ := (toGalois_eq_one_iff_arch _ x).mp hx
        exact ⟨_, h z⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery
