module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NPD

/-! # Characterizations of algebraic classes -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back

open Betti Function

variable {X Y : SP} {i j : ℤ}

/-- Pulled-back projective class -/
def Hyper (L : X.H ℚ 2) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι)
    (f : X.alg ⟶ (projectiveSpace ι).alg), ∃ h, L = pb f h

lemma Hyper.pull {L : Y.H ℚ 2} (hl : Hyper L) (f : X.alg ⟶ Y.alg) :
    Hyper (pb f L) := by
  obtain ⟨ι,a,b,g,h,rfl⟩ := hl
  exact ⟨ι,a,b,f ≫ g,h,(pb_comp ..).symm⟩

lemma Hyper.of_polarity {e : X.Emb} {L : X.H ℚ 2} (hl : e.Polarity L) : Hyper L := by
  obtain ⟨h,-,he⟩ := hl
  exact ⟨_,_,_,e.map,h,he⟩

def Pushes (X : SP) (i : ℤ) : Set (X.H ℚ i) :=
  {x | ∃ (Y : SP) (f : Y.alg ⟶ X.alg), IsPush f (one Y) x}

class AlgKit : Prop where
  classes : CycleBettiBase
  support (X : SP) (a : ℕ) (x : X.H ℚ (2*a)) :
    x ∈ X.algebraic (2*a) ↔
      ∃ Z, X.alg.CodimGE a Z ∧ pullH ℚ ((X.alg.complImm Z).an qc) (2*a) x = 0
  pushes (X : SP) (i : ℤ) : X.algebraic i = Submodule.span ℚ (Pushes X i)
  hyper {X : SP} {L : X.H ℚ 2} : Hyper L → L ∈ X.algebraic 2

variable [Kit] [AlgKit]

lemma alg_le {A : Submodule ℚ (X.H ℚ i)}
    (h : ∀ (Y : SP) (f : Y.alg ⟶ X.alg) (e), pf f e (one Y) ∈ A) :
    X.algebraic i ≤ A := by
  rw [AlgKit.pushes, Submodule.span_le]
  rintro x ⟨Y,f,hx⟩
  obtain ⟨e,r,rfl⟩ := exists_of_push hx
  exact A.smul_mem _ (h Y f e)

lemma alg_push (f : X.alg ⟶ Y.alg) (e) :
    pf f e (one X) ∈ Y.algebraic i := by
  rw [AlgKit.pushes]
  exact Submodule.subset_span ⟨X,f,pf_isPush ..⟩

lemma alg_unit (X : SP) : one X ∈ X.algebraic 0 := by
  rw [← pf_id (one X)]
  exact alg_push _ _

lemma alg_pf (f : X.alg ⟶ Y.alg) (e) {x : X.H ℚ i} (hx : x ∈ X.algebraic i) :
    pf f e x ∈ Y.algebraic j := by
  change x ∈ (Y.algebraic j).comap (pf f e)
  refine alg_le ?_ hx
  intro Z g d
  rw [Submodule.mem_comap, pf_pf]
  exact alg_push _ _

lemma alg_cup {L : X.H ℚ 2} (hl : Hyper L) (h : 2+i = j)
    {x : X.H ℚ i} (hx : x ∈ X.algebraic i) : cupH h L x ∈ X.algebraic j := by
  change x ∈ (X.algebraic j).comap (cupH h L)
  refine alg_le ?_ hx
  intro Y f e
  rw [Submodule.mem_comap, even_comm (by simp), projection _ _ _ (zero_add _), one_cup]
  exact alg_pf _ _ (AlgKit.hyper (hl.pull f))

lemma alg_pw {L : X.H ℚ 2} (hl : Hyper L) (n : ℕ) (h : n*2+i = j)
    {x : X.H ℚ i} (hx : x ∈ X.algebraic i) : pw L n h x ∈ X.algebraic j := by
  induction n generalizing j with
  | zero =>
    obtain rfl : j = i := by omega
    rwa [pw_zero]
  | succ n ih => rw [pw_succ _ _ _ rfl]; exact alg_cup hl _ (ih rfl)

end OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back
