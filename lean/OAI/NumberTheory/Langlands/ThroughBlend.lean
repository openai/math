module

public import OAI.NumberTheory.Langlands.UFrame.BrewDiag
public import OAI.NumberTheory.Langlands.Cloud.EmbOver
public import OAI.NumberTheory.Langlands.FullSub.PiSub
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Reindexing and pointwise embeddings on Brew

Statement interface. `[Serre.Available.{0}] [Brew] [Blend]`.

* `r.mix P Q e` (general)
* `r.brook P` for reindexing along `r : V.Reindex U`
* `U.blend P Q e` for pointwise
* `U.tint B V` blend of diagonals, embeds
  `U.brew B → U.brew (V.brew B)` (constant families)

Objects of the underlying neutral functor given pointwise (defeq at
`.instances`); neutral morphisms and tensor comparisons also pointwise.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

open Filter

lemma Cloud.Emb.rank_on {A B : Cloud} (e : Emb A B) (X : A.N) :
    B.W.rank (e.F X) = A.W.rank X := by
  simpa [Wires.len_eval_one] using e.mat_rk (aid (A.W.wire X)) 1

open Cloud

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable (r : V.Reindex U) (P : I → Cloud) (Q : J → Cloud)
variable (e : ∀ j, Emb (P (r j)) (Q j))

namespace UFrame.Reindex

@[instance_reducible]
def mixF : TFun (U.Spool P) (V.Spool Q) :=
  (U.spoolSub P).piTFun (V.spoolSub Q) r (fun j => (e j).F) fun X => by
    obtain ⟨c,hc⟩ := U.pass_bdd P X
    exact ⟨c, (r.tendsto.eventually hc).mono fun j h =>
      ((e j).rank_on (U.pass P (r j) X)).trans_le h⟩

variable [Serre.Available.{0}] [Brew]

def MixOk (m : EmbOver (U.brew P) (V.brew Q) (r.mixF P Q e)) : Prop :=
  ∀ (X Y : (U.brew P).N) (f : ∀ i, (P i).W.Mat (U.pass P i X) (U.pass P i Y)),
    m.emb.mat (U.bmat P X Y f) =
      V.bmat Q (m.emb.F X) (m.emb.F Y) (fun j => (e j).mat (f (r j)))

end UFrame.Reindex

variable [Serre.Available.{0}] [Brew]

class Blend : Prop where
  exists_mix {I J : Type} {U : UFrame I} {V : UFrame J}
    (r : V.Reindex U) (P : I → Cloud) (Q : J → Cloud)
    (e : ∀ j, Emb (P (r j)) (Q j)) : ∃ m, r.MixOk P Q e m

namespace UFrame
variable [Blend]

namespace Reindex

def mixOver : EmbOver (U.brew P) (V.brew Q) (r.mixF P Q e) :=
  (Blend.exists_mix r P Q e).choose

@[instance_reducible]
def mix : Emb (U.brew P) (V.brew Q) :=
  (r.mixOver P Q e).emb

lemma pass_mix (X : (U.brew P).N) (j : J) :
    V.pass Q j ((r.mix P Q e).F X) = (e j).F (U.pass P (r j) X) := rfl

lemma pass_mix_map {X Y : (U.brew P).N} (f : Mor X Y) (j : J) :
    (V.pass Q j).map ((r.mix P Q e).F.map f) =
      (e j).F.map ((U.pass P (r j)).map f) := rfl

lemma pass_mix_mul (X Y : (U.brew P).N) (j : J) :
    (V.pass Q j).map ((r.mix P Q e).F.mul X Y).hom =
      ((e j).F.mul (U.pass P (r j) X) (U.pass P (r j) Y)).hom := rfl

lemma mix_bmat (X Y : (U.brew P).N)
    (f : ∀ i, (P i).W.Mat (U.pass P i X) (U.pass P i Y)) :
    (r.mix P Q e).mat (U.bmat P X Y f) =
      V.bmat Q ((r.mix P Q e).F X) ((r.mix P Q e).F Y)
        (fun j => (e j).mat (f (r j))) :=
  (Blend.exists_mix r P Q e).choose_spec X Y f

lemma mix_central [∀ i, (P i).Central] [∀ j, (Q j).Central]
    (he : ∀ j, (e j).Central) : (r.mix P Q e).Central := by
  intro s X
  rw [← bmat_scalar, mix_bmat, ← bmat_scalar]
  exact V.bmat_congr Q _ _ _ _ fun j => he j s (U.pass P (r j) X)

@[instance_reducible]
def brook : Emb (U.brew P) (V.brew fun j => P (r j)) :=
  r.mix P (fun j => P (r j)) (fun _ => .id _)

lemma brook_bmat (X Y : (U.brew P).N)
    (f : ∀ i, (P i).W.Mat (U.pass P i X) (U.pass P i Y)) :
    (r.brook P).mat (U.bmat P X Y f) =
      V.bmat _ ((r.brook P).F X) ((r.brook P).F Y) (fun j => f (r j)) :=
  r.mix_bmat P (fun j => P (r j)) (fun _ => .id _) X Y f

lemma brook_central [∀ i, (P i).Central] : (r.brook P).Central :=
  r.mix_central P (fun j => P (r j)) (fun _ => .id _) (fun _ => Emb.id_central)

end Reindex

section
variable (U) (R : I → Cloud) (b : ∀ i, Emb (P i) (R i))

@[instance_reducible]
def blend : Emb (U.brew P) (U.brew R) := (Reindex.id U).mix P R b

lemma blend_bmat (X Y : (U.brew P).N)
    (f : ∀ i, (P i).W.Mat (U.pass P i X) (U.pass P i Y)) :
    (U.blend P R b).mat (U.bmat P X Y f) =
      U.bmat R ((U.blend P R b).F X) ((U.blend P R b).F Y)
        (fun i => (b i).mat (f i)) :=
  (Reindex.id U).mix_bmat P R b X Y f

lemma blend_central [∀ i, (P i).Central] [∀ i, (R i).Central] (hb : ∀ i, (b i).Central) :
    (U.blend P R b).Central := (Reindex.id U).mix_central P R b hb

end

variable (U) (B : Cloud) (W : UFrame J)

@[instance_reducible]
def tint : Emb (U.brew fun _ => B) (U.brew fun _ => W.brew fun _ => B) :=
  U.blend _ _ (fun _ => W.bdiag B)

lemma tint_bmat (X Y : (U.brew fun _ => B).N)
    (f : ∀ i, B.W.Mat (U.pass _ i X) (U.pass _ i Y)) :
    (U.tint B W).mat (U.bmat _ X Y f) =
      U.bmat _ ((U.tint B W).F X) ((U.tint B W).F Y) (fun i => (W.bdiag B).mat (f i)) :=
  U.blend_bmat _ _ _ X Y f

lemma tint_central [B.Central] : (U.tint B W).Central :=
  U.blend_central _ _ _ fun _ => W.bdiag_central B

end UFrame
end OAI.NumberTheory.Langlands
