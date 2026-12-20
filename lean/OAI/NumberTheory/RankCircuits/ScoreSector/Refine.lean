module

public import OAI.NumberTheory.RankCircuits.ScoreSector.Finite

/-! ## Formula on finer histogram trials, including under change of placement -/

@[expose] public section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector
variable {S S' I K X Y : Type} {W : Finset S → ℝ} {L : Layout S X} {M : Layout S Y}
  {w w' : X → ℝ} {T : X → K}

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

def histFiber (L : Layout S X) (x : I → X) : Set (I → X) :=
  {y | L.SameHist y x}

lemma rectangle_histFiber (L : Layout S X) (x : I → X) :
    (pi fun _ => L).Rectangle (L.histFiber x) :=
  fun _ y h s => by
    obtain ⟨z,hz,hyz⟩ := h s
    obtain ⟨σ,hσ⟩ := hz s
    exact ⟨σ, fun i => L.trans (hyz i) (hσ i)⟩

lemma finite_histFiber (hL : L.supp.Finite) [Finite I] (x : I → X) :
    (L.histFiber x).Finite := by
  have h : (pi fun _ : I => L).supp.Finite := hL.subset <|
    (supp_pi _).trans (Set.iUnion_subset fun _ => subset_rfl)
  exact finite_of_local_cover h (fun σ : Equiv.Perm I => fun i => x (σ i))
    (fun _ hy s => hy s)

end OAI.NumberTheory.Transcendence.Tensor.Layout

namespace OAI.NumberTheory.RankCircuits.ScoreSector.Trial

section
variable [Fintype I] [Nonempty I] (hL : L.supp.Finite) (x : I → X)

/-- Full sector at prescribed histograms. -/
def fiber : Trial L where
  I := I
  A := L.histFiber x
  finiteA := L.finite_histFiber hL x
  M := (L.rectangle_histFiber x).layout
  word := Subtype.val
  loc i _ _ _ h := h i

def fiberCenter : (fiber hL x).A := ⟨x, Layout.SameHist.refl L x⟩

lemma hist_fiber : (fiber hL x).Hist :=
  fun y z => Layout.SameHist.trans y.property (Layout.SameHist.symm z.property)

end

lemma supp_subset {t : Trial L} (ht : Function.Injective t.word) : t.M.supp ⊆ L.supp := by
  rintro s ⟨x,y,h⟩
  by_contra hs
  exact h ((t.local_word.rel_iff ht ..).mp fun _ => L.rel_of_notMem hs _ _)

lemma castLeg_bound {t : Trial L} (ht : Function.Injective t.word) (s : S)
    [Finite (L.Leg s)] :
    Nat.card (t.M.Leg s) ≤ Nat.card (L.Leg s) ^ t.len := by
  let f (a : t.M.Leg s) : t.I → L.Leg s := fun i => L.coord s (t.word a.out i)
  have hf : Function.Injective f := by
    intro a b h
    rw [← t.M.coord_out s a, ← t.M.coord_out s b, t.M.coord_eq_iff]
    exact (t.local_word.rel_iff ht ..).mp fun i => (L.coord_eq_iff ..).mp (congrFun h i)
  simpa [Nat.card_fun, len] using Nat.card_le_card_of_injective f hf

end OAI.NumberTheory.RankCircuits.ScoreSector.Trial

variable [Field K] {v : AbsoluteValue K ℝ} {N : Layout S' X} {z : EReal}

namespace OAI.NumberTheory.RankCircuits.ScoreSector.Trial

/-- Trial payoff at some placement. -/
def mPay (t : Trial N) (P : Price W v) (f : S' → S) (w : X → ℝ) (T : X → K)
    (a : t.A) : ℝ :=
  (P.real (t.M.map f) (t.read T) + t.score w a) / t.len

lemma mPay_id (t : Trial L) (P : Price W v) (w : X → ℝ) (T : X → K) (a : t.A) :
    t.mPay P id w T a = t.payoff P w T a := by rw [mPay, Layout.map_id]; rfl

end OAI.NumberTheory.RankCircuits.ScoreSector.Trial

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open Trial
variable (P : Price W v)

lemma mPay_le_sector {t : Trial N} {a : t.A} (f : S' → S) (ht : t.Flat w)
    (ha : t.read T a ≠ 0) :
    ↑(t.mPay P f w T a) ≤ P.sector (N.map f) w T :=
  P.payoff_le_sector (t := t.map f) (a := a) ht ha

lemma sector_map_le_of_fiber (hN : N.supp.Finite) (f : S' → S)
    (h : ∀ (I : Type) [Fintype I] [Nonempty I] (x : I → X), (∀ i, T (x i) ≠ 0) →
      ↑((fiber hN x).mPay P f w T (fiberCenter hN x)) ≤ z) :
    P.sector (N.map f) w T ≤ z := by
  refine P.sector_le_of_hist fun t ht a ha => ?_
  let x := t.word a
  let r := fiber hN x

  let g (b : t.A) : r.A := ⟨t.word b, (ht b a).of_map⟩
  have hg : t.M.Local (r.M.map f) g := fun s _ _ h s' e i => t.loc i s h s' e
  have hp := (P.val_le_of_pull (U := t.read T) (T := r.read T) hg (fun _ => rfl)).trans
    (P.val_le_real _ _)
  rw [P.val_eq_real _ (fun e => ha (congrFun e a)), WithBot.coe_le_coe] at hp
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (h _ x (read_ne_zero_iff.mp ha))
  exact div_le_div_of_nonneg_right (add_le_add hp le_rfl) t.cast_len_pos.le

lemma sector_le_of_fiber (hL : L.supp.Finite)
    (h : ∀ (I : Type) [Fintype I] [Nonempty I] (x : I → X), (∀ i, T (x i) ≠ 0) →
      ↑((fiber hL x).payoff P w T (fiberCenter hL x)) ≤ z) :
    P.sector L w T ≤ z := by
  rw [← L.map_id]
  exact P.sector_map_le_of_fiber hL id fun I _ _ x hx => by rw [mPay_id]; exact h I x hx

lemma sector_map_le_of_hist (hN : N.supp.Finite) (f : S' → S)
    (h : ∀ t : Trial N, t.Hist → Function.Injective t.word → ∀ a, t.read T a ≠ 0 →
      ↑(t.mPay P f w T a) ≤ z) :
    P.sector (N.map f) w T ≤ z :=
  P.sector_map_le_of_fiber hN f fun _ _ _ x hx =>
    h _ (hist_fiber hN x) Subtype.val_injective _ (read_ne_zero_iff.mpr hx)

lemma sector_le_of_hist_inj (hL : L.supp.Finite)
    (h : ∀ t : Trial L, t.Hist → Function.Injective t.word → ∀ a, t.read T a ≠ 0 →
      ↑(t.payoff P w T a) ≤ z) :
    P.sector L w T ≤ z := by
  rw [← L.map_id]
  exact P.sector_map_le_of_hist hL id fun t ht hi a ha => by
    rw [mPay_id]; exact h t ht hi a ha

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
