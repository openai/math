module

public import OAI.NumberTheory.Langlands.LatticeModifications.Translate
public import OAI.NumberTheory.Langlands.LatticeModifications.Corr

/-! # Pairs and markings -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space

universe u
variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {σ : Equiv.Perm E}
variable {u v w : List (Step n E)} {T U : Space k}

lemma J.translateOn_mul {X : Space k} (a : Gr.Ac (ghostGauge p k n E) X)
    (i j : J p k n σ) :
    (i*j).translateOn a = j.translateOn a ≫ i.translateOn a := by
  refine Space.hom_ext fun A x => ?_
  change a.act (point A (i*j)) x = _
  rw [map_mul, a.mul_act]
  rfl

lemma J.translateOn_one {X : Space k} (a : Gr.Ac (ghostGauge p k n E) X) :
    (1 : J p k n σ).translateOn a = 𝟙 _ := by
  refine Space.hom_ext fun A x => ?_
  change a.act (point A (1 : J p k n σ)) x = _
  rw [map_one, a.one_act]
  rfl

namespace chain

lemma translate_inv (j : J p k n σ) :
    translate j w ≫ translate j⁻¹ w = 𝟙 _ := by
  unfold translate
  rw [← J.translateOn_mul, inv_mul_cancel, J.translateOn_one]

instance (j : J p k n σ) : IsIso (translate j w) :=
  ⟨_, translate_inv j, by simpa using translate_inv (w := w) j⁻¹⟩

@[reassoc]
lemma translate_src (j : J p k n σ) :
    translate j w ≫ src .. = src .. ≫ latSpace.translate j := rfl

@[reassoc]
lemma translate_tgt (j : J p k n σ) :
    translate j w ≫ tgt .. = tgt .. ≫ latSpace.translate j := rfl

end chain

namespace pair

def translate (j : J p k n σ) (u v : List (Step n E)) :
    pair p k u v ⟶ pair p k u v :=
  lift (fst .. ≫ chain.translate j u) (snd .. ≫ chain.translate j v)
    (by rw [Category.assoc, Category.assoc, chain.translate_src, chain.translate_src,
            condition_src_assoc])
    (by rw [Category.assoc, Category.assoc, chain.translate_tgt, chain.translate_tgt,
            condition_tgt_assoc])

lemma translate_inv (j : J p k n σ) :
    translate j u v ≫ translate j⁻¹ u v = 𝟙 _ := by
  apply hom_ext
  · change fst .. ≫ chain.translate j u ≫ chain.translate j⁻¹ u = _
    rw [chain.translate_inv]; rfl
  · change snd .. ≫ chain.translate j v ≫ chain.translate j⁻¹ v = _
    rw [chain.translate_inv]; rfl

instance (j : J p k n σ) : IsIso (translate j u v) :=
  ⟨_, translate_inv j, by simpa using translate_inv (u := u) (v := v) j⁻¹⟩

lemma isPullback_translate (j : J p k n σ) (u v : List (Step n E)) :
    IsPullback (translate j u v) (fst ..) (fst ..) (chain.translate j u) :=
  .of_horiz_isIso ⟨rfl⟩

end pair

namespace marked

def replace (f : T ⟶ marked p k σ u) (g : T ⟶ chain p k v)
    (hs : g ≫ chain.src .. = f ≫ forget .. ≫ chain.src ..)
    (ht : g ≫ chain.tgt .. = f ≫ forget .. ≫ chain.tgt ..) :
    T ⟶ marked p k σ v where
  app x := ⟨g.app x, show IsMarked _ _ from by
    have e₁ : (g.app x).src = (f.app x).val.src :=
      congrArg (fun h => Hom.app h x) hs
    have e₂ : (g.app x).tgt = (f.app x).val.tgt :=
      congrArg (fun h => Hom.app h x) ht
    constructor
    · rw [e₁, e₂, (isMarked _).equation]
    · rw [e₂]
      exact (isMarked _).finite⟩
  naturality φ x := Subtype.ext (g.naturality φ x)

def next (f : T ⟶ marked p k σ u) (v : List (Step n E)) :
    pb (pair.fst p k u v) (f ≫ forget ..) ⟶ marked p k σ v :=
  replace (pb.snd .. ≫ f) (pb.fst .. ≫ pair.snd ..)
    (by rw [Category.assoc, ← pair.condition_src, ← Category.assoc, pb.condition]
        rfl)
    (by rw [Category.assoc, ← pair.condition_tgt, ← Category.assoc, pb.condition]
        rfl)

@[reassoc]
lemma next_forget (f : T ⟶ marked p k σ u) (v : List (Step n E)) :
    next f v ≫ forget .. = pb.fst .. ≫ pair.snd .. := rfl

lemma ext {f g : T ⟶ marked p k σ w} (e : f ≫ forget .. = g ≫ forget ..) :
    f = g := (cancel_mono (forget ..)).mp e

end marked

variable (p k n E) [BM (Space k)] [Biv (Space k)]

/-- Geometric inputs to the marked action. -/
class MarkActionLaws : Prop where
  proper (u v : List (Step n E)) : BProper (pair.fst p k u v)
  translate {σ : Equiv.Perm E} (j : J p k n σ)
      {u v : List (Step n E)} (α : Corr p k u v) :
    α.base (pair.isPullback_translate j u v) = α

end OAI.NumberTheory.Langlands.LatticeModifications
