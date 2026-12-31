module

public import OAI.NumberTheory.Langlands.Stock.Tight
public import OAI.NumberTheory.Langlands.Stock.Step
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Stepping tight stock

If we have a tensor family at the limit taking sequences of
selected wires of common rank, then the step stock is tight with
respect to that family. For handles we need that a moved support
equality still holds after passage to the limit; for spread we also
need the converse for bank supports (Step.lift).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Stock.Step

open scoped Ac

open Filter
set_option autoImplicit false

variable {I : Type} {U : UFrame I} {H : I → Ac.{0}} [∀ i, Abel (H i)]
  [∀ i, Tensor (H i)] [∀ i, Measured (H i)] [∀ i, TensorMeasured (H i)]
  {S : I → Store.{0}} {W : ∀ i, Stock (H i) (S i)}
  [Serre.Available.{0}] {h : ∀ i, (W i).F.Scales 1}
  (R : Step U W h)

local notation "P" => U.ranked H
local notation "Q" => U.ranked fun i => C (W i)
local notation "G" => Step.functor U W h

theorem isHandle_map (t : ∀ i, (S i).Region) (E : (P).cat)
    (f : ∀ i, (W i).arr (E.rep i) (E.rep i))
    (hf : ∀ i, (W i).stored.IsHandle (t i) (f i)) :
    R.stock.stored.IsHandle (U.cls t) ((Q).map (G E) (G E) f) where
  supports := R.supports_map t _ _ f (.of_forall fun i => (hf i).supports)
  invol := by
    change (Q).map _ _ _ ≫ₐ (Q).map _ _ _ = aid (G E)
    rw [← (Q).map_aid, ← (Q).map_seq]
    exact (Q).map_congr _ _ fun i => (hf i).invol
  release {X Y} g := by
    obtain ⟨g,rfl⟩ := R.map_surjective (G X) (G Y) g
    change R.ctrl.stored.Supports (U.cls fun i => (t i)ᶜ)
      (R.port.active.wl X _ ≫ₐ R.port.active.wr _ E ≫ₐ R.port.active.wl Y _)
    rw [R.wl_map, R.wr_map, R.wl_map, ← (Q).map_seq, ← (Q).map_seq]
    exact R.supports_map _ (X ⊗ₒ E) (Y ⊗ₒ E) _ (.of_forall fun i => (hf i).release _)

lemma openR_map (E : (P).cat)
    (e : ∀ i, IsoA ((W i).F (tUnit (H i))) ((W i).F (E.rep i)))
    (X Y : (P).cat) (f : ∀ i, (W i).arr (X.rep i) (Y.rep i)) :
    R.stock.A.openR ((Q).iso (G (tUnit _)) (G E) e) ((Q).map (G X) (G Y) f) =
      (Q).map (G (X ⊗ₒ E)) (G (Y ⊗ₒ E)) (fun i => (W i).A.openR (e i) (f i)) := by
  rw [Active.openR_eq]
  change R.port.active.wl X ((Q).map _ _ _) ≫ₐ R.port.active.wr _ _ ≫ₐ
    R.port.active.wl Y ((Q).map _ _ _) = _
  rw [R.wl_map, R.wr_map, R.wl_map, ← (Q).map_seq, ← (Q).map_seq]
  exact (Q).map_congr _ _ fun i => ((W i).A.openR_eq (e i) (f i)).symm

variable [∀ i, (W i).Sound]

lemma rank_const_rep (X : (P).cat) (r : ℝ) (hx : ∀ i, (W i).rank (X.rep i) = r) :
    R.stock.rank X = r := by
  rw [← R.stock.len_eq]
  exact tendsto_nhds_unique (U.ranked_transfers _ (G X))
    (tendsto_const_nhds.congr' (.of_forall fun i => (((W i).len_eq _).trans (hx i)).symm))

omit [Serre.Available] in
private lemma liftBank {r} (hr : (U.store S).Bank r) :
    ∃ b, U.cls b = r ∧ ∀ i, (S i).Bank (b i) := by
  classical
  obtain ⟨b,rfl⟩ := U.cls_surjective r
  refine ⟨fun i => if (S i).Bank (b i) then b i else ⊤,
    U.cls_eq.mpr (((U.store_bank S b).mp hr).mono fun _ h => ite_eq_left h), fun i => ?_⟩
  dsimp only
  split
  · assumption
  · exact (S i).bank_top

variable {K : I → Ac.{0}} [∀ i, Tensor (K i)] {N : Ac.{0}} [Tensor N]

theorem tight (T : ∀ i, TFun (K i) (H i)) (k : ∀ i, (W i).Tight (T i))
    (D : TFun N (P).cat)
    (pick : ∀ (Y : ∀ i, K i) (r : ℝ), (∀ i, (W i).rank (T i (Y i)) = r) →
      ∃ X, (D X).rep = fun i => T i (Y i)) :
    R.stock.Tight D where
  faithful := R.scales.faithful_one
  has_rank r hr := by
    choose Y hY using fun i => (k i).has_rank r hr
    obtain ⟨X,hX⟩ := pick Y r hY
    exact ⟨X, R.rank_const_rep _ _ (hX.symm ▸ hY)⟩
  handles t ht := by
    obtain ⟨t,rfl,ht'⟩ := U.store_tiny_lift S ht
    choose Y hY hh using fun i => (k i).handles _ (ht' i)
    obtain ⟨X,hX⟩ := pick Y _ hY
    have a : ∀ i, ∃ f : (W i).arr ((D X).rep i) ((D X).rep i),
        (W i).stored.IsHandle (t i) f := by rw [hX]; exact hh
    choose f hf using a
    exact ⟨X, R.rank_const_rep _ _ (by rw [hX]; exact hY), _, R.isHandle_map t _ f hf⟩
  spread {ι _ X Y} f {b} hb hf := by
    obtain ⟨b,rfl,hb'⟩ := liftBank hb
    choose g hg hg' using fun j => R.lift b hb _ _ _ (hf j)
    choose Z e he he' he'' using fun i => (k i).spread (fun j => g j i) (hb' i) (fun j => hg j i)
    obtain ⟨B,hB⟩ := pick Z _ he
    have a : ∀ i, ∃ c : IsoA ((W i).F (tUnit _)) ((W i).F ((D B).rep i)),
        (W i).stored.Supports (b i) c.hom ∧
        ∀ j, ∃ u, (W i).F.map u = (W i).A.openR c (g j i) := by
      rw [hB]
      exact fun i => ⟨e i, he' i, he'' i⟩
    choose c hc l using a
    refine ⟨B, (Q).iso (G (tUnit _)) (G (D B)) c, R.rank_const_rep _ _ (by rw [hB]; exact he),
      R.supports_map b _ _ _ (.of_forall hc), fun j => ?_⟩
    choose u hu using fun i => l i j
    refine ⟨(P).map (X j ⊗ₒ D B) (Y j ⊗ₒ D B) u, ?_⟩
    rw [R.map, ← hg']
    refine Eq.trans ?_ (R.openR_map _ c (X j) (Y j) (g j)).symm
    exact (Q).map_congr _ _ hu

end OAI.NumberTheory.Langlands.Stock.Step
