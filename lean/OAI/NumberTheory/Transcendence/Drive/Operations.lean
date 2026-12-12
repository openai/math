module

public import OAI.NumberTheory.Transcendence.Drive.Defs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Block
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Vertex operations: scalar base change and finite sums

Ready closure API. `Closure` is an assembly point, so that other modules can
use Gate constructors without waiting for the construction proof.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive

open Matrix Groups

variable {Q : Prop} {K L : IntermediateField ℚ ℂ} {ι J : Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
variable {δ : ι → Type} [∀ i, DecidableEq (δ i)] [∀ i, Fintype (δ i)]

instance [IsEmpty ι] : Subsingleton (Vertex K ι) :=
  ⟨fun _ _ => Vertex.ext (Subsingleton.elim ..) (MonoidHom.ext fun _ => Subsingleton.elim ..)⟩

lemma Vertex.continuous_galMod (V : Vertex K ι) (hv : Continuous V.gal) (n : ℕ) [NeZero n] :
    Continuous (V.galMod n) :=
  (ZHat.continuous_mod n).generalLinearGroup_map.comp hv

/-- Restrict to the smaller Galois group. -/
def Vertex.baseChange (V : Vertex K ι) (h : K ≤ L) : Vertex L ι where
  P := V.P
  gal := V.gal.comp (Subgroup.inclusion (GK_antitone h))

@[simp]
lemma Vertex.baseChange_P (V : Vertex K ι) (h : K ≤ L) :
    (V.baseChange h).P = V.P := rfl

@[simp]
lemma Vertex.baseChange_gal (V : Vertex K ι) (h : K ≤ L) (σ : GK L) :
    (V.baseChange h).gal σ = V.gal (Subgroup.inclusion (GK_antitone h) σ) := rfl

lemma Vertex.continuous_gal_baseChange {V : Vertex K ι} (hv : Continuous V.gal) (h : K ≤ L) :
    Continuous (V.baseChange h).gal :=
  hv.comp (continuous_subtype_val.subtype_mk _)

def Deck.baseChange {n : ℕ} (D : Deck K ι n) (h : K ≤ L) : Deck L ι n :=
  { D with gal := D.gal.comp (Subgroup.inclusion (GK_antitone h)) }

lemma Vertex.HasDecks.baseChange {V : Vertex K ι} {k c : ℕ}
    (hv : V.HasDecks Q k c) (h : K ≤ L) :
    (V.baseChange h).HasDecks Q k c := by
  intro n A _ hn hA
  obtain ⟨D, hd⟩ := hv hn hA
  refine ⟨D.baseChange h, {
    quant := hd.quant
    card := hd.card
    small := hd.small
    frame_gal := fun σ => hd.frame_gal (Subgroup.inclusion (GK_antitone h) σ)
    frame_move := hd.frame_move
    move_add := hd.move_add
    gate := ?_
  }⟩
  intro J _ _ d m ρ hd' hm ht hρ
  obtain ⟨G⟩ := hd.gate hd' hm ht hρ
  exact ⟨{ G with invariant := fun a σ => G.invariant a (Subgroup.inclusion (GK_antitone h) σ) }⟩

lemma Vertex.Ready.baseChange {V : Vertex K ι} (hv : V.Ready Q) (h : K ≤ L) :
    (V.baseChange h).Ready Q := by
  intro k
  obtain ⟨c,hc,hv'⟩ := hv k
  exact ⟨c,hc,hv'.baseChange h⟩

namespace Vertex

def unit (K : IntermediateField ℚ ℂ) (ι : Type) [DecidableEq ι] [Fintype ι] :
    Vertex K ι where
  P := 1
  gal := 1

@[simp] lemma unit_P : (unit K ι).P = 1 := rfl
@[simp] lemma unit_gal (σ : GK K) : (unit K ι).gal σ = 1 := rfl

def reindex (V : Vertex K ι) (e : ι ≃ J) : Vertex K J where
  P := glReindex e V.P
  gal := (glReindex e).toMonoidHom.comp V.gal

def sum (V : Vertex K ι) (W : Vertex K J) : Vertex K (ι ⊕ J) where
  P := glSum (V.P, W.P)
  gal := glSum.comp (V.gal.prod W.gal)

def sigma (V : ∀ i, Vertex K (δ i)) : Vertex K (Σ i, δ i) where
  P := glBlock fun i => (V i).P
  gal := glBlock.comp (MonoidHom.pi fun i => (V i).gal)

def copies (J : Type) [DecidableEq J] [Fintype J] (V : Vertex K ι) : Vertex K (J × ι) where
  P := glCopies J V.P
  gal := (glCopies J).comp V.gal

section
variable (V : Vertex K ι) (W : Vertex K J)

@[simp] lemma sum_P :
    (V.sum W).P = glSum (V.P, W.P) := rfl

@[simp] lemma sum_gal (σ : GK K) :
    (V.sum W).gal σ = glSum (V.gal σ, W.gal σ) := rfl

@[simp] lemma sum_galMod (n : ℕ) [NeZero n] (σ : GK K) :
    (V.sum W).galMod n σ = glSum (V.galMod n σ, W.galMod n σ) :=
  map_glSum _ _ _

end

section
variable (V : ∀ i, Vertex K (δ i))

@[simp] lemma sigma_P :
    (sigma V).P = glBlock (fun i => (V i).P) := rfl

@[simp] lemma sigma_gal (σ : GK K) :
    (sigma V).gal σ = glBlock (fun i => (V i).gal σ) := rfl

@[simp] lemma sigma_galMod (n : ℕ) [NeZero n] (σ : GK K) :
    (sigma V).galMod n σ = glBlock (fun i => (V i).galMod n σ) :=
  map_glBlock _ _

end

section
variable (V : Vertex K ι)

@[simp] lemma copies_P :
    (V.copies J).P = glCopies J (V.P) := rfl

@[simp] lemma copies_gal (σ : GK K) :
    (V.copies J).gal σ = glCopies J (V.gal σ) := rfl

@[simp] lemma copies_galMod (n : ℕ) [NeZero n] (σ : GK K) :
    (V.copies J).galMod n σ = glCopies J (V.galMod n σ) :=
  map_glCopies _ _ _

end

section
variable (V : Vertex K ι) (e : ι ≃ J)

@[simp] lemma reindex_P :
    (V.reindex e).P = glReindex e (V.P) := rfl

@[simp] lemma reindex_gal (σ : GK K) :
    (V.reindex e).gal σ = glReindex e (V.gal σ) := rfl

@[simp] lemma reindex_galMod (n : ℕ) [NeZero n] (σ : GK K) :
    (V.reindex e).galMod n σ = glReindex e (V.galMod n σ) :=
  rfl

end

lemma continuous_gal_reindex {V : Vertex K ι} (hv : Continuous V.gal) (e : ι ≃ J) :
    Continuous (V.reindex e).gal :=
  (continuous_glReindex e).comp hv

lemma continuous_gal_sum {V : Vertex K ι} {W : Vertex K J}
    (hv : Continuous V.gal) (hw : Continuous W.gal) :
    Continuous (V.sum W).gal :=
  continuous_glSum.comp (hv.prodMk hw)

lemma continuous_gal_sigma {V : ∀ i, Vertex K (δ i)} (hv : ∀ i, Continuous (V i).gal) :
    Continuous (sigma V).gal :=
  continuous_glBlock.comp (continuous_pi hv)

lemma continuous_gal_copies {V : Vertex K ι} (hv : Continuous V.gal) :
    Continuous (V.copies J).gal :=
  (continuous_glCopies J).comp hv

lemma sigma_split (V : ∀ i, Vertex K (δ i)) (i : ι) :
    (sigma V).reindex (blockSplit δ i) =
      (V i).sum (sigma (fun j : {j // j ≠ i} => V j)) :=
  Vertex.ext (glBlock_split _ _) (MonoidHom.ext fun _ => glBlock_split _ _)

lemma copies_eq_sigma (V : Vertex K ι) :
    V.copies J = (sigma fun _ : J => V).reindex (Equiv.sigmaEquivProd J ι) :=
  Vertex.ext (glCopies_eq_block _ _) (MonoidHom.ext fun _ => glCopies_eq_block _ _)

@[simp]
lemma reindex_symm_reindex (V : Vertex K ι) (e : ι ≃ J) :
    (V.reindex e).reindex e.symm = V :=
  Vertex.ext ((glReindex _).symm_apply_apply _) (MonoidHom.ext fun _ => (glReindex _).symm_apply_apply _)

end Vertex

/-- Assembly point for the finite-direct-sum lemmas. -/
class Closure : Prop where
  empty {Q : Prop} {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
      [IsEmpty ι] (V : Vertex K ι) : V.Ready Q
  sum {Q : Prop} {K : IntermediateField ℚ ℂ} {ι J : Type}
      [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
      {V : Vertex K ι} {W : Vertex K J} :
      V.Ready Q → W.Ready Q → (V.sum W).Ready Q
  reindex {Q : Prop} {K : IntermediateField ℚ ℂ} {ι J : Type}
      [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
      {V : Vertex K ι} :
      V.Ready Q → ∀ e : ι ≃ J, (V.reindex e).Ready Q

namespace Vertex.Ready

variable [Closure]

lemma sum {V : Vertex K ι} {W : Vertex K J} (hv : V.Ready Q) (hw : W.Ready Q) :
    (V.sum W).Ready Q := Closure.sum hv hw

lemma reindex {V : Vertex K ι} (hv : V.Ready Q) (e : ι ≃ J) :
    (V.reindex e).Ready Q := Closure.reindex hv e

lemma sigma {V : ∀ i, Vertex K (δ i)} (hv : ∀ i, (V i).Ready Q) :
    (Vertex.sigma V).Ready Q := by
  induction h : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    cases isEmpty_or_nonempty ι
    · exact Closure.empty _
    · obtain ⟨i⟩ := ‹Nonempty ι›
      rw [← Vertex.reindex_symm_reindex (Vertex.sigma V) (blockSplit δ i), Vertex.sigma_split]
      apply reindex
      apply sum (hv i)
      refine ih _ ?_ (fun j => hv j) rfl
      rw [← h]
      exact Fintype.card_subtype_lt (x := i) (by simp)

variable (J) in
lemma copies {V : Vertex K ι} (hv : V.Ready Q) :
    (V.copies J).Ready Q := by
  rw [Vertex.copies_eq_sigma]
  exact reindex (sigma (fun _ => hv)) _

end Vertex.Ready
end OAI.NumberTheory.Transcendence.Drive
