module

public import OAI.NumberTheory.Langlands.UFrame.Flatten
public import OAI.NumberTheory.Langlands.UFrame.BlendNat
public import OAI.NumberTheory.Langlands.UFrame.BlendWindow

/-!
Flattening commutes with blends along reindexing and componentwise embeddings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open scoped Ac

open Filter Cloud Wires
open scoped Topology

variable [Serre.Available.{0}] [Brew]
variable {I : Type} (U : UFrame I)
variable {J : I → Type} (V : ∀ i, UFrame (J i)) (P : ∀ i, J i → Cloud)

local notation "Q" => (fun i => brew (V i) (P i))
local notation "A" => U.brew Q
local notation "R" => (fun k : Sigma J => P (Sigma.fst k) (Sigma.snd k))
local notation "B" => brew (U.bind V) R
local notation "both" => U.bind V
local notation "hi" => U.pass Q

variable [ExtensionKit.{0,0}]

lemma flatten_carries (t : ∀ k, (R k).S.Region) :
    (U.flatten V P).Carries
      (U.cls (fun i => (V i).cls (fun j => t ⟨i,j⟩))) ((both).cls t) := by
  choose m n hm using fun k => (R k).S.exists_twins (t k)
  have h := U.twins_store_of_forall (fun i => (Q i).S)
    (fun i => (V i).twins_store_of_forall _ (fun j => hm ⟨i,j⟩))
  exact ⟨_, _, _, _, h.agree, (both).twins_store_of_forall _ hm,
    U.flatten_move V P m, U.flatten_move V P n⟩

variable [Blend]
variable {U} {I' : Type} {J' : I' → Type} {U' : UFrame I'}
variable (V' : ∀ i, UFrame (J' i)) (P' : ∀ i, J' i → Cloud)
variable (r : U'.Reindex U) (s : ∀ i, (V' i).Reindex (V (r i)))
variable (e : ∀ i j, Emb (P (r i) (s i j)) (P' i j))

variable {V V'} in
@[instance_reducible]
def Reindex.flatten : (U'.bind V').Reindex (U.bind V) where
  toFun k := ⟨r k.1, s k.1 k.2⟩
  tendsto' := by
    intro t ht
    change ∀ᶠ i in U.f, ∀ᶠ j in (V i).f, (⟨i,j⟩ : Sigma J) ∈ t at ht
    exact (r.tendsto.eventually ht).mono (fun i h => (s i).tendsto.eventually h)

local notation "Q'" => (fun i => brew (V' i) (P' i))
local notation "R'" => (fun k : Sigma J' => P' (Sigma.fst k) (Sigma.snd k))
local notation "inn" => (fun i => Reindex.mix (s i) (P (r i)) (P' i) (e i))
local notation "up" => r.mix Q Q' inn
local notation "down" => Reindex.mix (r.flatten s) R R' (fun k => e (Sigma.fst k) (Sigma.snd k))

open Flatten

private lemma nest_mix (d) (X : (A).N) (p : Raw U V P d X) :
    (up).sub (nest U V P d X p) =
      nest U' V' P' d ((up).F X)
        (fun k => (e k.1 k.2).sub (p (r.flatten s k))) := by
  rw [nest, Reindex.mix_bsub]
  exact congrArg _ (funext fun i => (s i).mix_bsub (P (r i)) (P' i) (e i)
    d (hi (r i) X) (fun j => p ⟨r i,j⟩))

lemma flatten_mix_sub (d) (X : (A).N) (p : Sb ((A).W.eval d X)) :
    (U'.flatten V' P').sub ((up).sub p) =
      (down).sub ((U.flatten V P).sub p) := by
  obtain ⟨p,rfl⟩ := nest_surjective U V P d X p
  rw [nest_mix, flatten_sub_nest, flatten_sub_nest]
  exact ((r.flatten s).mix_bsub R R' _ d (U.flattenF V P X) p).symm

lemma flatten_mix_mat {X Y} (f : (A).W.Mat X Y) :
    (U'.flatten V' P').mat ((up).mat f) =
      (down).mat ((U.flatten V P).mat f) := by
  apply coeff_ext
  intro d
  erw [← Emb.arr_coeff, ← Emb.arr_coeff, ← Emb.arr_coeff, ← Emb.arr_coeff]
  refine (((up).rel_arr _).then_spree ((U'.flatten V' P').rel_arr _)).unique ?_
  rw [Spree.Rel, Spree.seq_sp, Emb.spree_sp, Emb.spree_sp, flatten_mix_sub]
  exact ((U.flatten V P).rel_arr _).then_spree ((down).rel_arr _)

variable (U) (C : I → Cloud)
local notation "dig" => U.blend C (fun i => brew (V i) (fun _ => C i))
  (fun i => bdiag (V i) (C i))
local notation "fl" => U.flatten V (fun i _ => C i)
local notation "fstB" => Reindex.brook (U.bindFst V) C

lemma flatten_diag_sub (d) (X : (U.brew C).N) (p : Sb ((U.brew C).W.eval d X)) :
    (fl).sub ((dig).sub p) = (fstB).sub p := by
  obtain ⟨p,rfl⟩ := U.bsub_surjective C d X p
  have hp :
      (dig).sub (U.bsub C d X p) =
        nest U V (fun i _ => C i) d ((dig).F X) (fun k => p k.1) := by
    rw [blend_bsub]
    exact congrArg _ (funext fun i => (V i).bdiag_sub (C i) d (U.pass C i X) (p i))
  rw [hp,flatten_sub_nest]
  exact ((U.bindFst V).brook_bsub C d X p).symm

lemma flatten_diag_mat {X Y} (f : (U.brew C).W.Mat X Y) :
    (fl).mat ((dig).mat f) = (fstB).mat f := by
  apply coeff_ext
  intro d
  erw [← Emb.arr_coeff, ← Emb.arr_coeff, ← Emb.arr_coeff]
  refine (((dig).rel_arr _).then_spree ((fl).rel_arr _)).unique ?_
  rw [Spree.Rel, Spree.seq_sp, Emb.spree_sp, Emb.spree_sp, flatten_diag_sub]
  exact (fstB).rel_arr _

end OAI.NumberTheory.Langlands.UFrame
