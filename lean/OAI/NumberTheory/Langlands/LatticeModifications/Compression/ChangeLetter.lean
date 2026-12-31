module

public import OAI.NumberTheory.Langlands.EN.PredictionAPI
public import OAI.NumberTheory.Langlands.EN.LowAll
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Good
import OAI.NumberTheory.Langlands.EN.HeatSolar
import OAI.NumberTheory.Langlands.EN.HeatOps
import OAI.NumberTheory.Langlands.EntropyTensorBasic
import OAI.NumberTheory.Langlands.EN.CapBasic
import OAI.NumberTheory.Langlands.EN.FinitePiece
import OAI.NumberTheory.Langlands.FinLaw.MutualInfo

/-!
# Changing a letter

Using prediction bounds at infinity we bound distances between heated states,
and prove the displacement bound of `heat:gate`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN Lab
open FinLaw (unif)


variable {A B C : Lab finiteKit} {D : ALab finiteKit}

section Entropy

variable {Ω X Y Z : Type*} (P : FinLaw Ω) {x : Ω → X} {y : Ω → Y}

lemma entropy_piece (p : Piece A B) :
    (unif A).entropy p = Real.log (Nat.card B) := by
  rw [FinLaw.entropy, p.map_unif, FinLaw.shannon_unif]

lemma entropy_piece_comp (p : Piece A B) (z : B → Z) :
    (unif A).entropy (fun a => z (p a)) = (unif B).entropy z := by
  rw [← p.map_unif, FinLaw.entropy_map]

lemma entropy_gate (e : Gate A B) (z : B → Z) :
    (unif A).entropy (fun a => z (e a)) = (unif B).entropy z := by
  rw [← map_unif_gate e, FinLaw.entropy_map]

lemma ent_le (h : ∀ a b, y a = y b → x a = x b) :
    P.entropy x ≤ P.entropy y :=
  FinLaw.Refines.entropy_le fun a _ b _ => h a b

lemma predicts (z : Ω → Z)
    (h : ∀ a b, y a = y b → z a = z b → x a = x b) :
    P.condEntropy x y ≤ P.entropy z := by
  refine sub_le_iff_le_add.mpr (le_trans (ent_le P ?_) (P.entropy_pair_le z y))
  intro a b e
  obtain ⟨e, d⟩ := Prod.mk.inj e
  exact Prod.ext (h a b d e) d


lemma flip_cond (p : Piece A B) (q : Piece A C) :
    (unif A).condEntropy q p = (unif A).condEntropy p q +
      (Real.log (Nat.card C) - Real.log (Nat.card B)) := by
  rw [FinLaw.condEntropy, FinLaw.condEntropy, entropy_piece, entropy_piece,
    FinLaw.entropy_pair_comm]
  ring

end Entropy

namespace Good
variable [ReadingComparisonResults]
  {H : Geo finiteKit} {w T : ℝ} (h : Good H w)
include h

lemma read_dist (p : Piece A B) (q : Piece A C) :
    dist (readDir H p) (readDir H q) ≤ √(w * (unif A).condEntropy p q)
      + √(w * (unif A).condEntropy q p) := by
  obtain ⟨H₀, h₀, _, _, f, _⟩ := h.source
  rw [← f.dir_tag, ← f.dir_tag]
  exact (f.dist_dir_le ..).trans (dist_tag_le h₀.rate p q)

lemma readings (hT : 0 ≤ T) (x : State H A) (p : Piece A B) (q : Piece A C)
    {r : ℝ} (a : (unif A).condEntropy p q ≤ r) (b : (unif A).condEntropy q p ≤ r) :
    dist (heat p x T) (heat q x T) ≤ 2 * √r * T * √w := by
  refine (Tits.dist_ray_le _ _ x hT).trans ?_
  rw [show 2 * √r * T * √w = T * (√w * √r + √w * √r) by ring,
    ← Real.sqrt_mul h.pos.le]
  apply mul_le_mul_of_nonneg_left _ hT
  refine (h.read_dist ..).trans (add_le_add ?_ ?_) <;>
    apply Real.sqrt_le_sqrt <;> apply mul_le_mul_of_nonneg_left _ h.pos.le <;> assumption


lemma reading_displacement (hT : 0 ≤ T) {x : State H A} (e : Gate A A)
    (hx : push e x = x) (p : Piece A B) {Z : Type*} (z : A → Z)
    (pred : ∀ a b, p a = p b → z a = z b → p (e a) = p (e b)) :
    displacement e (heat p x T) ≤ 2 * √((unif A).entropy z) * T * √w := by
  have hp : (unif A).condEntropy (p.pull e) p ≤ _ :=
    predicts _ z pred
  have he := heat_push e p x T
  rw [hx] at he
  unfold displacement
  conv_lhs => rhs; rw [he]
  rw [dist_push, dist_comm]
  apply h.readings hT _ _ _ hp
  rwa [flip_cond, sub_self, add_zero]

/-- Move a fresh anchor at cost given by predictability. -/
lemma fresh (hT : 0 ≤ T) {x : State H A} (hx : LowAll x 0)
    (e : Gate (A.prod B) (A.prod B)) (fst : ∀ a, (e a).1 = a.1)
    {Z : Type*} (z : A.prod B → Z)
    (pred : ∀ a b, a.2 = b.2 → z a = z b → (e a).2 = (e b).2) :
    displacement e (x ⊗ₑ anchor H B T) ≤ 2 * √((unif (A.prod B)).entropy z) * T * √w := by
  let := h.control
  have hc := hx.control_self e fst
  have hh := h.reading_displacement hT e hc (Piece.snd ..) z pred
  rwa [heat_snd _ _ hT, anchor_zero] at hh


/-- Change a letter (`heat:gate`, displacement). Even if the increment
depends on the letter itself, so long as the whole operation is bijective. -/
lemma change (hT : 0 ≤ T) {x : State H A} (hx : LowAll x 0)
    {s : Shift A D} (hi : High s x T)
    (e : Gate A A) (δ : A → D) (he : ∀ a, e a = s a (δ a)) :
    displacement e x ≤ 4 * √((unif A).entropy δ) * T * √w := by
  let σ := Gate.swap A D.lab
  let g := σ.trans (s.gate.trans σ.symm)
  let p := e.prod (Gate.refl D.lab)
  let f := shear D ⟨δ, trivial⟩
  let u := f.trans g
  let r := u.symm.trans (p.trans g)
  let y := anchor H D.lab T
  let X := x ⊗ₑ y
  have hg : push g X = X := by
    unfold g X σ y
    rw [push_trans, push_trans, push_swap, hi, ← push_swap x (anchor ..), push_symm_push]
  let d := 2 * √((unif A).entropy δ) * T * √w
  let z : A.prod D.lab → D := fun a => δ a.1
  have hz : (unif _).entropy z = _ := entropy_piece_comp (Piece.fst ..) δ
  have hf : displacement f X ≤ d := by
    unfold d
    rw [← hz]
    exact h.fresh hT hx f (fun _ => rfl) z
      (fun _ _ => congrArg₂ (fun i j : D => i + j))
  have hr' a : r (u a) = (s (e a.1) a.2, a.2) := by
    change p.trans g (u.symm (u a)) = _
    rw [u.symm_apply_apply]; rfl

  have hr : displacement r X ≤ d := by
    unfold d
    rw [← hz, ← entropy_gate u.symm z]
    refine h.fresh hT hx r ?_ _ ?_
    · intro a
      obtain ⟨a, rfl⟩ := u.surjective a
      rw [hr', he]
      change s (s a.1 (δ a.1)) a.2 = s a.1 ((a.2 : D) + δ a.1)
      rw [← s.add, add_comm]
    · intro a b
      obtain ⟨a, rfl⟩ := u.surjective a
      obtain ⟨b, rfl⟩ := u.surjective b
      rw [hr', hr', u.symm_apply_apply, u.symm_apply_apply]
      intro (hh : (a.2 : D) + z a = (b.2 : D) + z b) hz
      rw [hz] at hh
      exact add_right_cancel hh
  have hg' (k) : displacement (k.trans g) X = displacement k X := by
    unfold displacement
    rw [push_trans]
    exact (congrArg _ hg.symm).trans (dist_push ..)
  rw [← displacement_prod_refl _ _ y]
  change displacement p X ≤ _
  rw [← hg', show p.trans g = u.trans r from Gate.ext fun a => (hr' a).symm]
  refine (displacement_trans_le ..).trans ?_
  unfold u
  rw [hg']
  exact (add_le_add hf hr).trans (by unfold d; ring_nf; exact le_rfl)


end Good

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
