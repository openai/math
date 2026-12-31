module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Curtain
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ShadeTools.Tools
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade.TesterBasic

/-!
# Shades are saturated on full lamps
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter
open scoped Ac Topology Classical

namespace Lamp.Shade.Sound

variable [ShadeTools] {B : Bench} {p q : Lamp B} {S : p.Shade q} (h : S.Sound)
include h

lemma lift_sub (X : B.N) : Function.Surjective (S.incl.sub (X := q.eval X)) := by
  intro V
  obtain ⟨f,e⟩ := ShadeTools.cover h.wide ((S.reduce X).pull V)
  refine ⟨(q.eye.map f).range, (h.reduces_range f).symm.trans ?_⟩
  rw [e,(h.epic _).push_pull]

lemma sat (hq : q.Full) : S.incl.SaturatedEmbedding where
  exact := h.exact
  faithful := h.faithful
  sub_surj X V := by
    obtain ⟨Y,f,a⟩ := hq.roof X
    obtain ⟨T,u⟩ := h.lift_sub Y ((S.incl.map f).pull V)
    exact ⟨f.push T, by rw [h.exact.sub_push, u, (h.exact.map_epic a).push_pull]⟩

end Lamp.Shade.Sound

variable {I : Type} [Serre.Available.{0}]

lemma Relay.step_sat {J : Type} {U : UFrame I} {V : UFrame J} {p q H K}
    (R : Relay U p V q) (L : LightPath p H) (M : LightPath q K)
    (h : R.af.SaturatedEmbedding) :
    (R.step L M).SaturatedEmbedding :=
  (((L.beam_sat U).seq h).of_iso (R.compare L M).symm).of_seq (M.beam_sat V).faithful

namespace Curtain.Down

variable {B : I → Bench} {p q : Bulbs B} {S : Curtain p q} {U : UFrame I}
    (h : S.Down U)

lemma faithful : h.bridge.af.Faithful := by
  rw [h.bridge.exact.faithful_iff]
  intro x e
  let X := (haze U (films q)).repr x
  have u := (haze.isZero_obj U (films p) (h.annual.stage X)).mp e
  exact (haze.isZero_obj U (films q) X).mpr ((tendsto_congr'
    (h.cleaned.mono fun _ c => c.ν_incl _)).mp u)

variable [ShadeTools]

omit [ShadeTools] in
private lemma lift {X : ∀ i, (q i).C}
    (k : ∀ᶠ i in U.f, Function.Surjective ((S.clean i).incl.sub (X := X i))) :
    Function.Surjective (h.bridge.af.sub (X := (haze U (films q)).fuse.obj X)) := by
  intro V
  obtain ⟨T,e⟩ := (haze U (films p)).cut_surjective (h.annual.stage X) V
  let W i := Function.invFun ((S.clean i).incl.sub (X := X i)) (T i)
  refine ⟨(haze U (films q)).fuse.cut W, Eq.trans (h.annual.cut W) (Eq.trans ?_ e)⟩
  exact Fog.cut_congr _ (k.mono fun _ a => Function.invFun_eq (a _))

lemma wire_lift (X) :
    Function.Surjective (h.bridge.af.sub (X := wire U q X)) :=
  h.lift (h.cleaned.mono (fun _ c => c.lift_sub _))

lemma sat (full : ∀ᶠ i in U.f, (q i).Full) :
    h.bridge.af.SaturatedEmbedding where
  exact := h.bridge.exact
  faithful := h.faithful
  sub_surj x := h.lift (X := (haze U (films q)).repr x)
    ((h.cleaned.and full).mono (fun _ c => (c.1.sat c.2).sub_surj _))

lemma α_sat (clear : ∀ i x, (q i).τ.app x = 0) (fac : ∀ i, (q i).factor = 1)
    (full : ∀ᶠ i in U.f, (q i).Full) :
    (h.α clear fac).SaturatedEmbedding :=
  h.bridge.step_sat _ _ (h.sat full)

end Curtain.Down
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
