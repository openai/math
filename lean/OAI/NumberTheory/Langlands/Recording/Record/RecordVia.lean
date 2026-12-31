module

public import OAI.NumberTheory.Langlands.AF.Scales.BiproScore
public import OAI.NumberTheory.Langlands.Recording.Record.Transfer.RecordTransfer
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Ribbon.FoldSlot
public import OAI.NumberTheory.Langlands.CylinderScore
import OAI.NumberTheory.Langlands.DeskRun
import OAI.NumberTheory.Langlands.IsoA.MapNorm
import OAI.NumberTheory.Langlands.WidthTransport

import OAI.NumberTheory.Langlands.Recording.Room.Boost.RecordBoost
import OAI.NumberTheory.Langlands.Recording.Layers.LayersSum

/-! Record grading through a tensor-functor. Drift via boosted cheap signs. -/

@[expose] public section
noncomputable section

open OAI.CategoryTheory.Langlands

namespace OAI.NumberTheory.Langlands.Recording.Record

open scoped Ac
open FundamentalCurve.AlignCal Mount

variable {C D : Ac.{0}} [Tensor C] [Tensor D] (f : TFun C D)
  {I S L R : Type} [Finite I] [Finite S] {A : Room I C}

def viaTotal (X : S → C) (A : Room I C) :
    IsoA (f (bipro X ⊗ₒ A.slot)) (bipro (fun s => f (X s)) ⊗ₒ (A.via f).slot) :=
  (f.mul ..).symm.trans ((f.biproIso X).tensor (Ribbon.slot f A).symm)

def viaAtom (x : C) (y : I → C) : IsoA (f (x ⊗ₒ tAll y)) (f x ⊗ₒ tAll (f.obj ∘ y)) :=
  (f.mul ..).symm.trans ((IsoA.refl _).tensor (Ribbon.all f y).symm)

lemma carries_of_fits {x y : C} {z w : D} {i : IsoA (f x) z} {j : IsoA (f y) w}
    {a : Mor x y} {b : Mor z w} (h : Fits f.toAF i.inv j.inv b a) :
    f.Carries i j a b := by
  rw [AF.Carries, ← i.inv_isIso.cancel_left, ← Mor.seq_assoc, ← h]
  simp

variable (X : S → C) (p : S → Equiv.Perm I) (P : A.PairLayers L)

def viaTransfer :
    Transfer f.toAF X (fun s => f (X s)) p P (A.viaPairs P f) where
  total := viaTotal f X A
  pre a := viaAtom f (X a.1) (fun i => (P i (p a.1 i)).source (a.2 i))
  post a := viaAtom f (X a.1) (fun i => (P i (p a.1 i)).obj (a.2 i))
  inc a := by
    have h : Fits f.toAF (aid _) (f.biproIso X).inv
        (bipro.incl (fun s => f (X s)) a.1) (bipro.incl X a.1) := by simp [Fits]
    exact carries_of_fits f (Ribbon.tensor f h
      ((Ribbon.enters f (a := A.left) (b := A.right ∘ p a.1)
        (fun i => (P i (p a.1 i)).inc (a.2 i))).seq
        (Ribbon.inv f (Ribbon.pairUp f A (p a.1)))))
  read a := carries_of_fits f (Ribbon.tensor f (.refl (aid (f (X a.1))))
    (Ribbon.fits_map f (fun i => (P i (p a.1 i)).read (a.2 i))))

variable [Abel D] [Measured D] [LengthComplete D] [TensorMeasured D]

lemma via_total (G : Score (Sb (bipro fun s => f (X s)))) :
    (viaTotal f X A).score ((f.mul ..).score
      (((f.biproIso X).symm.score G).cylinder (f A.slot))) = propagate (A.via f) G := by
  rw [viaTotal, IsoA.trans_score, IsoA.symm_score_score, IsoA.tensor_score_cylinder,
    IsoA.score_symm_score]
  rfl

variable {X} [Abel C] [Measured C] [LengthComplete C] [TensorMeasured C] {d : ℝ}
  (hf : f.Scales d) (F : Score (Sb (bipro X)))

lemma via_propagate :
    (viaTotal f X A).score (hf.score (propagate A F)) =
      propagate (A.via f) (hf.biproScore F) := by
  rw [← via_total, hf.biproScore_eq, IsoA.symm_score_score]
  refine congrArg _ (Score.ext ?_)
  funext t
  exact (f.sub_cyl hf.exact (F.ge t) _).symm

lemma via_drift [Finite L] [LinearOrder L] [Fintype R] [LinearOrder R]
    {r : Label S I L R} (hr : Ordered r) (hp : ∀ i j, (P i j).Valid)
    (hd : 0 < d) (δ) :
    Drift p (A.viaPairs P f) hr (hf.biproScore F) δ ↔ Drift p P hr F δ := by
  refine (viaTransfer f X p P).drift_iff hf hp hr (via_propagate f hf F) hd ?_ δ
  funext o s
  rw [Score.headMean, Score.headMean, hf.head_biproScore]
  exact (hf.rankHom _).nmean_mapScore hd _

end OAI.NumberTheory.Langlands.Recording.Record

namespace OAI.NumberTheory.Langlands.Recording.Record

open scoped Ac

variable {C D : Ac.{0}} [Tensor C] [Abel C] [Tensor D] [Abel D]
  {I L S R : Type} [Finite L] [LinearOrder L] {A : Room I C} {P : A.PairLayers L}

lemma validViaPairs {f : TFun C D} (hf : f.Exact) (hp : ∀ i j, (P i j).Valid) (i j) :
    (A.viaPairs P f i j).Valid :=
  (Layers.link_move _ (f.mul (A.left i) (A.right j)).symm).valid ((hp i j).map hf)

variable [Measured C] [TensorMeasured C] [LengthComplete C] [QLinear C]
  [Finite S] [Fintype I] [Fintype R] [LinearOrder R]
  {X : S → C} {p : S → Equiv.Perm I} {F : Score (Sb (bipro X))}
  {r : Label S I L R} {K d B δ ε : ℝ}
  [HasLocalRecorder] [HasMatchMotion]

lemma drift_of_cheap
    (hf : F.L2) (hx : 0 < len C (bipro X)) (hl : EventLoss F p K)
    (ha : A.Pos) (hp : ∀ i j, (P i j).Valid) (hr : Ordered r)
    (hk : 0 ≤ K) (hd : 0 < d) (he : 0 ≤ ε)
    (hB : 2 * K * √(Fintype.card I) ≤ B * d)
    (hb : 2 * bitCost F p ≤ δ * d)
    (hc : ∀ m : Motion I C, m.Good B δ →
      ∃ b : A.Boost, b.extra.Pos ∧ Room.Cheap (b.pairs P) p r m ε) :
    Drift p P hr F (2 * ε * d) := by
  obtain ⟨b,hpos,hcheap⟩ := hc _ (HasMatchMotion.good hf hx hl hk hd hB hb)
  apply (b.drift_iff hpos hp hr ..).mp
  refine HasLocalRecorder.drift hf hx ?_ ?_ hr hd he hcheap
  · constructor
    · intro i; rw [(len C).iso (b.left i), len_tObj]; exact mul_pos (ha.1 _) (hpos.1 _)
    · intro j; rw [(len C).iso (b.right j), len_tObj]; exact mul_pos (ha.2 _) (hpos.2 _)
  · intro i j
    exact (Layers.link_move _ (b.pairIso i j).symm).valid ((hp i j).map (tRight_exact _))

end OAI.NumberTheory.Langlands.Recording.Record
