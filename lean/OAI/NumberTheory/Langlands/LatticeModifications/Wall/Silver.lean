module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AmberFlare

/-!
# Silver: bare Amber WT pricing even at some *finite* precision

Use clipped traits; threshold can depend on clip depth (and chronicle!) and trait.
One panel must be exact as an anchor for the common-tag reading, unless
the tags can't agree to precision (or a different common-tag argument).
This is to obtain fees uniformly over *all* occurrences in a sufficiently
small neighborhood of an input meeting the clipping criterion.

Also includes an anchor criterion via residue reduction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space
variable {R : Roster} {S : Shape R}

/-- Anchored means exact on equal-tag scenes. -/
def Ordnance.Anchor (A : Ordnance S) :=
  ∀ {F : FieldOver R.toGround} {C : Scene S F} {t},
    A.Active C t → ∀ σ, (∀ i, C.tag i = σ) → C.At (A.T.eval t)

namespace Shape.Flare
variable [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)] [Orientation R.k]
  [MarkActionLaws R.p R.k R.n R.E]
  [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]
  [WTProgram R] (f : S.Flare) (k : f.base.Chronicle) (A : Ordnance S) (n : ℕ+)

/-- Bare WT issuance at an approved actuation, use even for nonexact precisions. -/
structure Luster : Prop where
  trade : k.market.Trade A () n
  issues {σ : Type} [Finite σ] (d : Dial S σ) : d.Valid →
    k.market.Issues A d () f.m (f.base.ermine.weave f.graph) f.base.i f.made n

def Silver :=
  ∀ (T : Trait S) (n : ℕ+), T.Clips n →
    ∃ M : ℕ+, ∀ A : Ordnance S, A.T = T →
      (∀ i l, A.N i = some l → M ≤ l) →
      A.Anchor → A.D.Portrait → A.Epoch → f.Luster k A n

end Shape.Flare

open Polynomial

lemma FieldOver.dvd_poly {G : Ground} (F : FieldOver G) {t : unitBall F.K}
    (ht : t ≠ 0) (ht' : ‖t‖ < 1)
    {p : G.k[X]} {m : ℕ} (h : t ^ m ∣ aeval t p) : X ^ m ∣ p := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    have hx : X ∣ p := by
      have h' := map_dvd F.residue h
      rw [map_pow, ← aeval_algHom_apply, (F.residue_eq_zero).mpr ht', zero_pow m.succ_ne_zero,
        zero_dvd_iff] at h'
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]
      simpa using h'
    obtain ⟨p, rfl⟩ := hx
    rw [map_mul, aeval_X, pow_succ', mul_dvd_mul_iff_left ht] at h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih h)

namespace Ordnance
variable {A : Ordnance S} {F : FieldOver R.toGround} {C : Scene S F} {t}

lemma Active.dvd_poly_sub (ha : A.Active C t)
    {i j} (h : C.tag i = C.tag j)
    {m : ℕ} (hm : ∀ k l, A.N k = some l → m ≤ l.val) :
    X ^ m ∣ (A.T.q i - A.T.q j) := by
  obtain ⟨e, he⟩ := ha.compatible
  have h' := congrArg Tag.α h
  rw [he, he, sub_right_inj] at h'
  replace h' := congrArg (fun x => WittVector.coeff x 0) h'
  simp only [WittVector.teichmuller_coeff_zero, Trait.offset, Trait.eval] at h'
  apply F.dvd_poly ha.nonzero ha.small
  rw [map_sub, sub_eq_sub_iff_add_eq_add.mpr (h'.trans (add_comm ..))]
  have hpow k : t ^ m ∣ Precision.power t (A.N k) := by
    cases hk : A.N k with
    | none => exact dvd_zero _
    | some l => exact pow_dvd_pow t (hm k l hk)
  exact dvd_sub (dvd_mul_of_dvd_left (hpow _) _) (dvd_mul_of_dvd_left (hpow _) _)

lemma Anchor.of_separation (hm : ∀ k l, A.N k = some l →
      ∀ i j, (A.T.q i - A.T.q j).natDegree < l.val)
    (h : A.T.Solid → ∃ i, A.N i = none) : A.Anchor := by
  intro F C t ha σ hc
  have hq i j : A.T.q i = A.T.q j := by
    by_contra hd
    have h' := ha.dvd_poly_sub ((hc i).trans (hc j).symm) (fun k l hl => hm k l hl i j)
    simpa using natDegree_le_of_dvd h' (sub_ne_zero.mpr hd)
  obtain ⟨e, he⟩ := ha.compatible
  obtain ⟨i, hi⟩ := h hq
  intro j
  rw [hc, ← hc i, he i, Trait.offset, Trait.eval, Trait.eval,
    hi, Precision.power, zero_mul, add_zero, hq i j]

lemma Anchor.exactOnly (h : A.N = .exactOnly S) : A.Anchor := by
  intro F C t ha _ _ i
  obtain ⟨e, he⟩ := ha.compatible
  rw [he, Trait.offset, h]
  simp only [Precision.exactOnly, Precision.power, zero_mul, add_zero]

end Ordnance

namespace Shape.Flare
variable [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)] [Orientation R.k]
  [MarkActionLaws R.p R.k R.n R.E]
  [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]
  [WTProgram R] {f : S.Flare} {k : f.base.Chronicle}

lemma Silver.anchored (h : f.Silver k) {T : Trait S} {n : ℕ+} (hc : T.Clips n) :
    ∃ M : ℕ+, ∀ A : Ordnance S, A.T = T →
      (∀ i l, A.N i = some l → M ≤ l) →
      (T.Solid → ∃ i, A.N i = none) → A.D.Portrait → A.Epoch → f.Luster k A n := by
  obtain ⟨M, hm⟩ := h T n hc
  let d (ij : S.Panel × S.Panel) : ℕ+ :=
    ⟨(T.q ij.1 - T.q ij.2).natDegree+1, Nat.zero_lt_succ _⟩
  obtain ⟨m, hd⟩ := Finite.exists_le d
  refine ⟨max M m, fun A t deep ex => hm A t
    (fun i l e => (le_max_left ..).trans (deep i l e)) ?_⟩
  subst T
  exact Ordnance.Anchor.of_separation (fun i l e j k => (hd (j,k)).trans <|
    (le_max_right ..).trans (deep i l e)) ex

end Shape.Flare

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
