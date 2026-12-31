module

public import OAI.NumberTheory.Langlands.Recording.Record.RecordValid
public import OAI.NumberTheory.Langlands.RevealVia
public import OAI.NumberTheory.Langlands.Recording.RecorderAPI
import OAI.NumberTheory.Langlands.WidthTransport
import OAI.NumberTheory.Langlands.IsoA.MapNorm

/-! # Changing categories and adding boosters: generic descent -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Recording.Record

open scoped Ac

variable {C D : Ac.{0}} [Tensor C] [Tensor D]
  {I L R S : Type} [Finite I] [Finite S] {A : Room I C} {B : Room I D}

/-- Isomorphisms transporting the ingredients of a record grading. -/
structure Transfer (f : AF C D) (X : S → C) (Y : S → D) (p : S → Equiv.Perm I)
    (P : A.PairLayers L) (Q : B.PairLayers L) where
  total : IsoA (f (bipro X ⊗ₒ A.slot)) (bipro Y ⊗ₒ B.slot)
  pre a : IsoA (f (source X p P a)) (source Y p Q a)
  post a : IsoA (f (target X p P a)) (target Y p Q a)
  inc a : f.Carries (pre a) total (inc X p P a) (inc Y p Q a)
  read a : f.Carries (pre a) (post a) (read X p P a) (read Y p Q a)

namespace Transfer

variable {f : AF C D} {X : S → C} {Y : S → D} {p : S → Equiv.Perm I}
  {P : A.PairLayers L} {Q : B.PairLayers L}
  (T : Transfer f X Y p P Q) (r : Label S I L R) [Finite L]

abbrev sum (z) : IsoA (f (bipro (out X p P r z))) (bipro (out Y p Q r z)) :=
  f.biproVia (fun a => T.post a.1)

attribute [local instance_reducible] layers

lemma link :
    ((layers X p P r).map f).Link (layers Y p Q r) T.total (T.sum r) := by
  intro z
  let e (a : Fiber r z) := T.pre a.1
  refine ⟨f.biproVia e, ?_, ?_⟩
  · change f.Carries (f.biproVia e) T.total ((layers X p P r).inc z) _
    apply f.via_of_incl
    intro a
    rw [incl_layers_inc, incl_layers_inc]
    exact T.inc _
  · change f.Carries (f.biproVia e) (T.sum r z) ((layers X p P r).read z) _
    apply f.via_of_incl
    intro a
    rw [incl_layers_read, incl_layers_read]
    exact (T.read _).seq (f.biproVia_incl ..)

variable [Abel C] [Measured C] [Abel D] [Measured D] {d : ℝ} (hf : f.Scales d)

include T hf in
lemma weight_eq (hd : 0 < d) (z) : weight Y p Q r z = weight X p P r z := by
  rw [weight, weight, ← (len D).iso (T.sum r z), ← (len D).iso T.total,
    hf.len_mul, hf.len_mul, mul_div_mul_left _ _ hd.ne']

include T hf in
lemma share_eq (hd : 0 < d) (z) (a : Fiber r z) :
    bipro.share (out Y p Q r z) a = bipro.share (out X p P r z) a := by
  rw [bipro.share, bipro.share, ← (len D).iso (T.sum r z), ← (len D).iso (T.post a.1),
    hf.len_mul, hf.len_mul, mul_div_mul_left _ _ hd.ne']

variable [TensorMeasured C] [LengthComplete C] [TensorMeasured D] [LengthComplete D]
  [LinearOrder L] [Fintype R] [LinearOrder R] {r}
  (hp : ∀ i j, (P i j).Valid) (hr : Ordered r)
  {F : Score (Sb (bipro X))} {G : Score (Sb (bipro Y))}
  (he : T.total.score (hf.score (propagate A F)) = propagate B G)

include hp hr he

lemma grade_eq (z) :
    grade p Q r G z = (T.sum r z).score (hf.score (grade p P r F z)) := by
  have h := valid_layers X p P r hr hp
  apply Score.ext
  funext t
  erw [grade, grade, ((T.link r).valid (h.map hf.exact)).ge_score, IsoA.ge_score,
    hf.ge_score, h.ge_score, ← Layers.cut_map _ hf.exact, ← he]
  exact ((T.link r).cut z _).symm
lemma headMean_eq (hd : 0 < d) (z) (o : LinearOrder (Fiber r z)) (a) :
    (grade p Q r G z).headMean o a = (grade p P r F z).headMean o a := by
  rw [T.grade_eq hf hp hr he, sum, AF.biproVia, IsoA.trans_score,
    ← hf.biproScore_eq, Score.headMean, Score.headMean, bipro.head_iso_score,
    hf.head_biproScore, IsoA.nmean_score]
  exact (hf.rankHom _).nmean_mapScore hd _

lemma drift_iff (hd : 0 < d) (hm : G.headMean = F.headMean) (δ) :
    Drift p Q hr G δ ↔ Drift p P hr F δ := by
  simp only [Drift, error, T.weight_eq r hf hd, T.share_eq r hf hd,
    T.headMean_eq hf hp hr he hd, hm]

end Transfer
end OAI.NumberTheory.Langlands.Recording.Record
