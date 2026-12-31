module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Exact.Arena
public import OAI.NumberTheory.Langlands.WeightMonodromy.Uniform
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.GeomRes
import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.FRep.WDRes
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.FRep.Tate
import OAI.NumberTheory.Langlands.FRep.TensorGeneratedBasic
import OAI.NumberTheory.Langlands.FRep.GlobalBasic

/-!
# Functorial operations for exact comparison
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Exact

open FRep

variable [PeriodRings] [LocalWDData] [LocalWDTheory]
variable {F : Type} [Field F] [NumberField F]
variable {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal F)}
variable [GeoAPI]

lemma arena (v : FinPlace F) :
    EvalArena v (fun X : FRep (QpBar p) (AbsGal F) => X.Geometric ∧ X.TraceOK) where
  ok h := h.2
  sums h := sums v fun _ e => (h.1.of_embeds e).loc v
  sub h e := ⟨h.1.of_embeds e, h.2.of_embeds e⟩
  tate h d := ⟨h.1.tate d, h.2.tate d⟩
  tate_wd h d := h.1.wd_tate d v

lemma tensor (hx : X.Geometric) (v : FinPlace F) {V} (t : X.TensorGenerated V) :
    (X.wd v).r.TensorGenerated (V.wd v).r := by
  induction t with
  | self => exact .self
  | one => exact TensorGenerated.one.iso (wd_one v).r.symm
  | prod a b ih il =>
    exact (ih.prod il).iso ((hx.tensorGenerated a).wd_prod (hx.tensorGenerated b) v).r.symm
  | tensor a b ih il =>
    exact (ih.tensor il).iso ((hx.tensorGenerated a).wd_tensor (hx.tensorGenerated b) v).r.symm
  | dual a ih => exact ih.dual.iso ((hx.tensorGenerated a).wd_dual v).r.symm
  | sub a e ih =>
    have gy := hx.tensorGenerated a
    have gz := gy.of_embeds e
    obtain ⟨i, hi⟩ := e
    exact ih.sub ⟨(wdMap _ v i).r, (gz.wdMap_injective gy i v).mpr hi⟩

omit [GeoAPI] [PeriodRings] [LocalWDData] [LocalWDTheory] in
private lemma dvd_comp {k W W' : Type} [Field k] [CharZero k] [Group W] [TopologicalSpace W]
    [WeilDegree W] [Group W'] [TopologicalSpace W'] [WeilDegree W']
    (A : WD k W) (B : WD k W') {u : W →* W'} {hu : WeilDegree.Compatible u}
    (h : A.Iso (B.comp u hu)) : A.r.inertiaIndex ∣ B.r.inertiaIndex := by
  rw [h.r.inertiaIndex]
  exact B.r.inertiaIndex_comp_dvd hu

lemma auxiliary : WDAuxiliary := by
  intro F _ _ p _ X hx
  exact {
    sums := fun v => sums v fun _ e => (hx.of_embeds e).loc v
    withTate := hx.prod (geometric_tateLine ..)
    unram := hx.finitelyRamified.eventually_good.mono fun _ h =>
      inertiaIndex_one (fun _ hg => (hx.wd_unramified h).2 hg)
    galRes := hx.galRes
    res_dvd := by
      intro K _ _ f v
      refine ⟨v.restrict f.base, ?_⟩
      exact dvd_comp _ _ (hx.wd_galRes f (w := v) rfl)
    label := hx.tensorGenerated
    tensor_dvd := fun v t => (tensor hx v t).inertiaIndex_dvd
  }

end OAI.NumberTheory.Langlands.WeightMonodromy.Exact
