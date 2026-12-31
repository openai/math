module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Watches.Watch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.SatPairCyl
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Obs.ObsBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat

/-!
# Operations on product observations
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active

open ArithmeticIntersections Arith Filter
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {y : J} {X Y : B.R.N}
    (e : T.Active y)
    (A : T.Atlas) [A.Valid] (F : Filter (Profile T.K)) {w : ℝ} (hw : 0 ≤ w)
    {S S' : Sb (e.F.bundle X).obj} {p p' : (T.prod J).pred (A.wire hw ⊗ₒ X)}

include hw in
theorem tape_neutral [e.Valid] : ((e.atlas A).label.source.T w).Neutral :=
  e.neutral_bundle (A.wire hw)

namespace Watches

variable {e A F hw}

theorem filter_mono (h : e.Watches A F hw S p) {F'} (hf : F' ≤ F) :
    e.Watches A F' hw S p :=
  ⟨h.const, h.obs.filter_mono hf⟩

theorem mono (h : e.Watches A F hw S p) (hs : S ≤ S') :
    e.Watches A F hw S' p :=
  ⟨h.const, h.obs.mono hs⟩

variable [e.Valid]

variable (e A F hw) in
theorem top (X : B.R.N) : e.Watches A F hw (X := X) ⊤ ⊤ := by
  refine ⟨(T.const y).top, ?_⟩
  rw [e.sat₂_top]
  exact KernelSource.Obs.top (e.tape_neutral A hw) (e.neutral_bundle X).obj

variable (e A F hw) in
theorem bot (X : B.R.N) : e.Watches A F hw (X := X) ⊥ ⊥ := by
  refine ⟨(T.const y).bot, ?_⟩
  rw [e.sat₂_bot]
  exact KernelSource.Obs.bot (e.tape_neutral A hw) (e.neutral_bundle X).obj

variable [ActiveAPI] [B.Valid] [T.Valid]

theorem shrink (h : e.Watches A F hw S p) (hp : p' ≤ p) (hc : (T.const y).mem p') :
    e.Watches A F hw S p' :=
  ⟨hc, h.obs.shrink ((e.sat₂_le_sat₂ hc h.const).mpr hp) (e.neutral_sat₂ hc)⟩

theorem sup (h : e.Watches A F hw S p) (h' : e.Watches A F hw S' p') :
    e.Watches A F hw (S ⊔ S') (p ⊔ p') := by
  refine ⟨(T.const y).sup h.const h'.const, ?_⟩
  rw [e.sat₂_sup h.const h'.const]
  exact h.obs.sup h'.obs

theorem inf (h : e.Watches A F hw S p) (h' : e.Watches A F hw S' p') :
    e.Watches A F hw (S ⊓ S') (p ⊓ p') := by
  refine ⟨(T.const y).inf h.const h'.const, ?_⟩
  rw [e.sat₂_inf h.const h'.const]
  exact h.obs.inf h'.obs

theorem push (h : e.Watches A F hw S p) (f : Mor X Y) :
    e.Watches A F hw ((e.wet.map f).push S)
      ((T.prod J).map (A.wire hw ◁ₐ f) p) := by
  refine ⟨(T.const y).map _ h.const, ?_⟩
  rw [e.sat₂_map_wl f h.const]
  exact h.obs.push (e.neutral_bundle Y).obj (e.wet.map f)

theorem pull (h : e.Watches A F hw S p) (f : Mor Y X) :
    e.Watches A F hw ((e.wet.map f).pull S)
      ((T.prod J).pre (A.wire hw ◁ₐ f) p) := by
  refine ⟨(T.const y).pre _ h.const, ?_⟩
  rw [e.sat₂_pre_wl f h.const]
  exact h.obs.pull (e.neutral_bundle Y).obj (e.wet.map f)

theorem cyl (h : e.Watches A F hw S p) (Y : B.R.N) :
    e.Watches A F hw ((e.wet.mul X Y).hom.push ((tRight (e.wet Y)).sub S))
      ((T.prod J).ten.cyl12 Y p) := by
  refine ⟨(T.const y).map _ ((T.const y).cyl _ h.const), ?_⟩
  rw [e.sat₂_cyl12 Y h.const]
  exact (h.obs.tRight (e.neutral_bundle Y).obj).push
    (e.neutral_bundle (X ⊗ₒ Y)).obj (e.wet.mul X Y).hom

variable (e A F hw) in
theorem of_const {p : (T.prod J).pred X} (hp : (T.const y).mem p) :
    e.Watches A F hw ((e.F.bundle X).sat (e.cut p))
      ((T.prod J).ten.lcyl (A.wire hw) p) := by
  refine ⟨(T.const y).lcyl _ hp, ?_⟩
  rw [e.sat₂_lcyl _ hp]
  exact KernelSource.Obs.cylinder (e.tape_neutral A hw) (e.neutral_bundle X).obj
    (((e.clear_iff _).mpr hp).sat_neutral (e.neutral_bundle X))

end Watches

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active
