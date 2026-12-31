module

public import OAI.NumberTheory.Langlands.WireSys.Cooling
public import OAI.NumberTheory.Langlands.WireSys.Shadow
public import OAI.NumberTheory.Langlands.WireSys.EmbOver.OverTensor
import OAI.NumberTheory.Langlands.WireSys.ULFee
import OAI.NumberTheory.Langlands.WireSys.ULExist
import OAI.NumberTheory.Langlands.WireSys.UL.ULAttained
import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.WireSys.PullAttained
import OAI.NumberTheory.Langlands.Over
import OAI.MeasureTheory.Langlands.LocallyCompactPolish
import OAI.NumberTheory.Langlands.RankUL.ULComplete
import OAI.NumberTheory.Langlands.RankQuotClosure

/-!
# Cooling from return shadows

Suppose tight sequences admit ultralimit shadows back in the ambient system
(over a change of wires), detecting freeness by membership in a clear
subsystem. Suppose the return can fix countably many parameters. Then the
cooling property holds provided we have ambient attainment and clear splitting.
-/

namespace OAI.NumberTheory.Langlands.WireSys.Tariff

open MeasureTheory.Langlands

open Filter MeasurableSpace
open scoped Ac

attribute [local instance 90] polishSpace_of_lc

variable {C : Ac} [Tensor C] {M : WireSys C}

/-- Return shadow property for a given clear subsystem W. -/
@[expose] public def Returns (P : M.Tariff) (W : M.Sub) : Prop :=
  ∀ (U : UFrame ℕ), U.f ≤ atTop →
  ∀ (X : C) (s : Set (M.pred (X ⊗ₒ X))), s.Countable →
    ∃ (F : TFun C C) (L : Shadow U (fun _ ↦ M) (M.pull F)) (e : IsoA X (F X)),
      (∀ {Y} (x : ℕ → M.pred Y), P.Tight U.f x → ∃ p, L.cut x p) ∧
      (∀ {Y} (x : ℕ → M.pred Y) (p), L.cut x p →
        (P.Free U.f x ↔ W.mem (M.pullEmb F p))) ∧
      (∀ x ∈ s, ∀ p, L.cut (fun _ ↦ x) p →
        (M.pullEmb F).pair X X p = M.map (e.tensor e).hom x)

variable [M.Independent] [M.Attained] {P : M.Tariff} {W : M.Sub} [W.sys.Attained]

public theorem Returns.canCool (h : P.Returns W) (hw : W.sys.AllSplit) :
    P.CanCool := by
  intro G _ _ _ _ _ X p U hU
  have : U.CI := ⟨id, tendsto_id'.mpr hU⟩
  obtain ⟨s,hs,hg⟩ := (inferInstance : MeasurableSpace.CountablyGenerated G).isCountablyGenerated
  obtain ⟨F,L,e,tot,free,fix⟩ := h U hU X _
    ((hs.image p.cell).union (hs.image (fun D ↦ p.cell Dᶜ)))
  obtain ⟨A,⟨Q⟩⟩ := (bdd_const U M).exists_ul
  have := Q.independent
  have := Q.toRankUL.complete
  have := Q.attained_of_complete (.of_forall fun _ ↦ inferInstance)
  obtain ⟨V,hV,hv⟩ := Q.exists_tight P
  have := hV.attained
  obtain ⟨g,sh⟩ := L.exists_emb Q V (fun x hx ↦ tot x ((hv x).mp hx))
  let l := W.incl.pull F
  have mem {Y} (y : (M.pull F).pred Y) :
      l.range.mem y ↔ W.mem (M.pullEmb F y) := by
    constructor
    · rintro ⟨z,rfl⟩
      exact z.property
    · exact fun hy ↦ ⟨⟨_,hy⟩,rfl⟩
  have := l.attainClosed_range.attained
  let K : Cooling P U := {
    A := A
    Q := Q
    V := V
    tight x hx := (hv x).mpr hx
    B := M.pull F
    W := l.range
    g := g
    split := (hw.pull F).transfer _ l.rangeRestrict_surjective
    free_test x y he := (free x (g y) ((sh x y he _).mpr rfl)).trans (mem _).symm
  }
  let f : M.Emb (M.pull F) := g.comp K.diag
  have hf (x) : L.cut (X := X ⊗ₒ X) (fun _ ↦ x) (f x) :=
    (sh _ (K.diag x) rfl _).mpr rfl
  have eq : (M.pullEmb F).pairLabel (f.label p) = p.iso (e.tensor e) :=
    Meter.ext_of_generateFrom hg.symm (fun D hD ↦
      ⟨fix _ (.inl ⟨_,hD,rfl⟩) _ (hf _), fix _ (.inr ⟨_,hD,rfl⟩) _ (hf _)⟩)
  exact ⟨K, canSplit_of_pull F f p e (fun D ↦ congrArg (·.cell D) eq)⟩

end OAI.NumberTheory.Langlands.WireSys.Tariff
