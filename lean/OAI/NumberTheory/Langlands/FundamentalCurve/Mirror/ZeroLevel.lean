module

public import OAI.NumberTheory.Langlands.MirrorRecovery

/-! Descent criterion for a tape on the n-cover. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space


variable {C : Ac.{0}} [Abel C] {X : C}

def Tape.relab {σ τ : Type} (T : Tape σ X) (e : σ ≃ τ) : Tape τ X where
  src := T.src
  val := T.val ∘ e.symm
  detect := by
    classical
    obtain ⟨d,hd⟩ := T.detect
    refine ⟨d.image e, fun x y h => hd x y (fun i hi => ?_)⟩
    simpa using h (e i) (Finset.mem_image_of_mem e hi)

lemma Tape.mem_relab {σ τ : Type} (T : Tape σ X) (e : σ ≃ τ) (f : τ → El X) :
    f ∈ T.relab e ↔ (fun x => f (e x)) ∈ T := by
  constructor
  · rintro ⟨x,rfl⟩; exact ⟨x, funext fun i => by simp [relab,read]⟩
  · rintro ⟨x,h⟩; exact ⟨x,funext fun i => by simpa [relab,read] using congrFun h (e.symm i)⟩

variable {ι : Type}

def byInt (n : ℤ) [NeZero n] : Equiv.Perm (ι → P) where
  toFun x := n • x
  invFun x := fun i => x i / n
  left_inv _ := funext fun _ => by
    dsimp only
    rw [Pi.smul_apply, zsmul_eq_mul,mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne n)]
  right_inv _ := funext fun _ => by
    dsimp only
    rw [Pi.smul_apply, zsmul_eq_mul,mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n)]

lemma exists_zsmul (n : ℤ) [NeZero n] (x : ι → P) : ∃ y, n • y = x :=
  (byInt n).surjective x

lemma mp_smul (n : ℤ) (B : Matrix ι ι ℤ) : mp (n • B) = n • mp B := by
  ext i j : 1
  simp

variable [Fintype ι] [Space C] [Phases] [PhaseLaws]

lemma deck_scale (n : ℤ) (B : Matrix ι ι ℤ) (u) {l} (hl : Periods l) x :
    deck B u (n • l) (n • x) = deck (n^2 • B) (n • u) l x := by
  classical
  simpa only [mp_smul,mp_one,smul_mulVec,one_mulVec,transpose_smul,transpose_one,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,sq,mul_smul] using
      deck_pull B (n • (1 : Matrix ι ι ℤ)) u hl x

lemma pairing_z (n : ℤ) (x y : ι → P) : pairing (n • x) y = pairing x (n • y) := by
  simp only [pairing,Pi.smul_apply,phase_zsmul_left,phase_zsmul_right]

namespace Tape

structure Fine (T : Tape (ι → P) X) (B : Matrix ι ι ℤ) (u : ι → P) : Prop where
  obeys {f} : f ∈ T → obeys B u f
  move {f} : f ∈ T → ∀ t, Periods (mp B *ᵥ t) → bend B t f ∈ T

namespace Fine

variable {T : Tape (ι → P) X} {B : Matrix ι ι ℤ} {u : ι → P}
variable {n : ℤ} [NeZero n] (hs : B.IsSymm) (h : T.Fine (n^2 • B) (n • u))

include hs h

lemma coarse : (T.relab (byInt n)).Coarse B u n where
  symm := hs
  move {f} hf t ht := by
    obtain ⟨s,rfl⟩ := exists_zsmul n t
    rw [mem_relab] at hf ⊢
    have e : mp (n^2 • B) *ᵥ s = n • (mp B *ᵥ (n • s)) := by
      rw [mp_smul,smul_mulVec,mulVec_smul,sq,mul_smul]
    convert h.move hf s (by rwa [e]) using 1
    funext x
    simp only [byInt, Equiv.coe_fn_mk, bend,e,pairing_z,smul_add]
  period {f} hf l hl := by
    funext x
    obtain ⟨x,rfl⟩ := exists_zsmul n x
    rw [mem_relab] at hf
    have : f (n • (x+l)) = _ • f (n • x) := h.obeys hf x hl
    rw [jump,← smul_add,this,deck_scale n B u hl,inv_smul_smul₀ (deck_ne _ _ _ _)]

lemma descend : ∃ S : Tape (ι → P) X, ∀ f,
    f ∈ S ↔ (fun x => f (n • x)) ∈ T ∧ Mirror.obeys B u f := by
  classical
  obtain ⟨S,hS⟩ := (h.coarse hs).recover
  simp_rw [mem_relab] at hS
  exact ⟨S,hS⟩

lemma mass [Division] [TorsionData] [UnaryLaws] [Measured C] (onto : Function.Surjective (mp B).mulVec)
    (S : Tape (ι → P) X) (hS : ∀ f, (fun x => f (n • x)) ∈ T → Mirror.obeys B u f → f ∈ S) :
    T.mass ≤ ((n:ℝ)^2)^(Fintype.card ι) * S.mass := by
  classical
  exact (h.coarse hs).mass onto S (fun f hf => hS f ((mem_relab ..).mp hf))

end Fine
end Tape

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
