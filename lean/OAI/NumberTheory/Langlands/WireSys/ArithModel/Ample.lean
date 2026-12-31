module

public import OAI.NumberTheory.Langlands.CategoryEmb
public import OAI.NumberTheory.Langlands.ResolutionResolution
public import OAI.NumberTheory.Langlands.StableWire
public import OAI.NumberTheory.Langlands.WireSys.ClassifyTransfer
import OAI.NumberTheory.Langlands.TFun.Compresses.PromoteMeasured
import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.WireSys.PullAttained

/-!
# Transfer from wires to intervals

This is phrased in terms of arithmetic models to minimize bureaucracy
when asking for naturality w.r.t. all the inclusion functors in a
horizontal tower; only generic categories are used.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WireSys.ArithModel

open ArithmeticIntersections Arith
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S S' : WireSys C}

structure Ample (M : S.ArithModel) : Prop where
  full : M.Full
  dense : M.genericWire.SubquotDense
  compresses : M.genericWire.Compresses S.mass

variable {M : S.ArithModel}

theorem Resolution.Valid.ample {H : M.Resolution} {c} (v : H.Valid c)
    (h : UniversalTransverse S.mass) :
    H.Ample :=
  ⟨v.full, v.generates.generic,
    h.compresses (fun X =>
      (mass_ofCategory _ _).symm.trans (H.catSide.mass_eq X).symm)⟩

namespace Ample

theorem attained [S.Attained] (h : M.Ample) : M.R.wireSys.Attained := by
  have : M.genericWire.wireSys.Attained := by
    have hs : M.emb.Surjective := fun _ x => h.full x
    apply (M.emb.inv hs).attained
    rw [Emb.surjective_iff.mp (M.emb.inv_surjective hs)]
    exact Sub.attainClosed_top
  exact h.compresses.attained h.dense

theorem wide (h : M.Ample) (Z : M.R.G) :
    ∃ (X : C) (A : M.R.G),
      0 < M.R.wireSys.mass A ∧ Nonempty (IsoA (Z ⊗ₒ A) (M.genericWire X)) := by
  have := h.compresses.neBot
  obtain ⟨W, hw, X, e⟩ :=
    ((batteryFilter.mass _).and (h.compresses.iso_some (h.dense Z))).exists
  refine ⟨X, M.genericWire W, ?_, e⟩
  rw [← M.catSide.mass_eq, hw]
  exact zero_lt_one

variable {G : Type} [Group G] [MeasurableSpace G] [StandardBorelSpace G]
  [MeasurableMul₂ G]
  {Z : M.R.G} {p : M.R.wireSys.Label (Z ⊗ₒ Z) G}

theorem cocycle_to_wire [S.Complete] (h : M.Ample) (hp : M.R.wireSys.IsCocycle Z p) :
    ∃ (X : C) (q : S.Label (X ⊗ₒ X) G),
      S.IsCocycle X q ∧ ∃ r, M.R.wireSys.Connects Z _ p (M.catSide.pairLabel q) r := by
  obtain ⟨X, A, ha, ⟨e⟩⟩ := h.wide Z
  exact ⟨X, hp.compress _ (fun _ x => h.full x) ha e⟩

variable [MeasurableInv G] [S'.Attained] {M' : S'.ArithModel}
  (h' : M'.Ample) (i : S.Emb S') (m : BasedMap M.F M'.F)
  (sq : ∀ {X} (x : S.pred X), m.cut (M.cut x) = M'.cut (i x))

include h' sq

theorem split_from_wire
    {X : C} {q : S.Label (X ⊗ₒ X) G} (hq : S.IsCocycle X q)
    {r} (hr : M.R.wireSys.Connects Z _ p (M.catSide.pairLabel q) r)
    (hu : S'.CanSplit X (i.label q)) :
    M'.R.wireSys.CanSplit _ (m.categoryEmb.pairLabel p) := by
  have := h'.attained
  have := M'.emb.independent
  exact CanSplit.decompress M.catSide i _ M'.catSide m.gTI
    (fun x => M.category_square M' m _ _ (sq x)) hr hq.pos hu

theorem classifies [S.Attained] (h : M.Ample)
    {K : Type} [Group K] [TopologicalSpace K] [TopologicalSpace G]
    {Deck : ∀ {X : C}, S'.Label X G → (K →ₜ* G) → Prop}
    (hc : i.Classifies Deck) :
    m.categoryEmb.toEmb.Classifies (i.AcrossDeck m.categoryEmb.toEmb (M.rightSide M' m) Deck) := by
  have := h.attained
  have := h'.attained
  have := M'.emb.independent
  exact hc.transfer i _ M.catSide _
    (fun x => M.category_square_strict M' m _ _ (sq x))
    (fun _ x => h.full x)
    (fun Y _ => h.wide Y)

end Ample

end OAI.NumberTheory.Langlands.WireSys.ArithModel
