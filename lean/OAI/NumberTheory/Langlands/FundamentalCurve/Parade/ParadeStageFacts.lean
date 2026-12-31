module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Parade.ParadeStage
import OAI.NumberTheory.Langlands.FundamentalCurve.Pennant.MapLift
import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.LiftArrows

/-!
# Comparing lifts of parades
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Parade

open ArithmeticIntersections ED
open scoped Ac

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {d : Type} [Fintype d]
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {F : Parade P L G d}
/-- Parade with valid objects and arrows (even if we form pencils
only on a smaller width set). -/
structure Badge (F : Parade P L G d) (l : t.Label G) (m : PrimeMotion P G) : Prop where
  obj (W) : (F W).Valid l m
  map {W V} (a : Division.Arrow W V) : (F.map a).Valid l

theorem Valid.badge (h : F.Valid l m s) : F.Badge l m :=
  ⟨h.obj,h.map⟩

namespace Badge

variable (h : F.Badge l m)
include h

theorem neutral {w W} (hw : W ∈ F.domain w) : ((F W).T w).Neutral :=
  (h.obj W).tape.neutral (le_of_lt hw)

theorem TwiresCmp_natural (w) :
    ((F.Twires w).post R.nIncl).Natural (F.T w) (F.domain w) (F.TwiresCmp w) :=
  fun _ _ hw hv a => ((h.neutral hw).covers_asNMap (h.neutral hv) ((F.map a).tape w)).eq

theorem TwiresCmp_isIso {w W} (hw : W ∈ F.domain w) : (F.TwiresCmp w W).IsIso :=
  (h.neutral hw).fromN_isIso

variable [R.NeutralTensor] {S : HStage R}

theorem TCmp_isIso {w W} (hw : W ∈ F.domain w) : (F.TCmp S w W).IsIso :=
  (S.realize.iso.app _).hom_isIso.seq (h.TwiresCmp_isIso hw)

theorem TCmp_natural (w) :
    ((F.TH S w).post S.realize.bundleAF).Natural
      (F.T w) (F.domain w) (F.TCmp S w) := by
  intro W V hw hv a
  have e := S.realize.iso.natural ((F.Twires w).map a)
  have e' := h.TwiresCmp_natural w hw hv a
  rw [TCmp, TCmp, ← Mor.seq_assoc]
  erw [e, Mor.seq_assoc, e', ← Mor.seq_assoc]

variable {f : Profile G}

theorem slotCmp_natural (w) (hf : ∀ W, (F W).Ready S l f) :
    ((F.slotH S w f).post S.realize.bundleAF).Natural
      (F.slot w f) Set.univ (F.slotCmp S w f) :=
  fun W V _ _ a => ((h.map a).covers (hf W) (hf V) w).eq

theorem slotMove_natural {T : HStage R} {i : Arith.BasedTMap S.F T.F} (w)
    (hf : ∀ W, (F W).Ready S l f)
    {g} (hg : ∀ W, (F W).Ready T l g)
    (hm : ∀ W, (F W).Moves S T i f g) :
    ((F.slotH S w f).post i.bundleAF).Natural
      (F.slotH T w g) Set.univ (F.slotMove S T i w f g) :=
  fun W V _ _ a =>
    ((h.map a).covers_move (hf W) (hf V) (hg W) (hg V) (hm W) (hm V) w).eq

theorem resH_natural (w)
    (hf : ∀ W, (F W).Ready S l f)
    {g} (hg : ∀ W, (F W).Ready S l g) (hle : g ≤ f) :
    (F.slotH S w f).Natural (F.slotH S w g) Set.univ (F.resH S w f g) :=
  fun W V _ _ a => ((h.map a).resH (hf W) (hf V) (hg W) (hg V) hle w).symm

theorem radH_natural {p u w} (hp : p ∈ t.uses) (huw : u ≤ w)
    (hf : ∀ W, (F W).Ready S l f) :
    (F.slotH S u f).Natural (F.slotH S w f) Set.univ (F.radH S p u w f) :=
  fun W V _ _ a => ((h.map a).radH (hf W) (hf V) hp huw).symm

theorem covers_eval {w W} (hf : (F W).Ready S l f) (hw : W ∈ F.domain w) :
    S.realize.bundleAF.Covers (F.TCmp S w W) (F.slotCmp S w f W)
      (F.evalH S w f W) (F.eval w f W) := by
  have n : WireClass.all.OK ((F W).T w) := h.neutral hw
  let i : Mor (F.Twires w W) n.inN := F.TwiresCmp w W
  have m := (S.covers_wire i).seq
    (hf.stage.covers_eval (hf.ok _) (le_of_lt hw) n)
  apply AF.Liftable.covers
  refine ⟨?_, h.TCmp_isIso hw, hf.cmp_iso w, ?_⟩
  · exact (show Mor _ _ from S.H.obj.map (S.F.map i) ≫ₐ S.eval _ _ _ n)
  · rw [TCmp, Mor.seq_assoc]
    exact m.eq

theorem evalH_natural (w) (hf : ∀ W, (F W).Ready S l f) :
    (F.TH S w).Natural (F.slotH S w f) (F.domain w) (F.evalH S w f) := by
  intro W V hw hv a
  have e : S.realize.bundleAF.Covers (F.TCmp S w W) (F.TCmp S w V)
      ((F.TH S w).map a) ((F.T w).map a) :=
    ⟨h.TCmp_isIso hw, h.TCmp_isIso hv, h.TCmp_natural w hw hv a⟩
  have e' : S.realize.bundleAF.Covers (F.slotCmp S w f W) (F.slotCmp S w f V)
      ((F.slotH S w f).map a) ((F.slot w f).map a) :=
    ⟨(hf W).cmp_iso w, (hf V).cmp_iso w, ((h.map a).covers (hf W) (hf V) w).eq⟩
  exact (e.seq (h.covers_eval (hf V) hv)).congr ((h.covers_eval (hf W) hw).seq e')
    (fun {X Y} u v => S.faithful (f := S.H.obj.map u) (g := S.H.obj.map v))
    ((h.map a).eval hw hv (hf W).slotOK).symm

end Badge
end OAI.NumberTheory.Langlands.FundamentalCurve.Parade
