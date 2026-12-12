module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtOpPull
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Empty
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtCross
import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix

/-! # Naturality of étale operators -/

@[expose] public section
noncomputable section

open AlgebraicGeometry Matrix CategoryTheory MonoidalCategory

namespace OAI.NumberTheory.Transcendence
open MumfordTate Groups Cell

variable [ArtinKit] (p : Nat.Primes)

lemma Cell.etTransC_cross {k : Type} [Field k] {s t : k →+* ℂ}
    {X Y : Cell (SchFT k)} {i j d : ℤ}
    {l m n : Type} [DecidableEq l] [Fintype l] [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
    (hs : LandsIn s qbar) (ht : LandsIn t qbar)
    {σ : GQ} (h : ∀ a, σ (hs.lift a) = ht.lift a)
    (e : i + j = d)
    (a : X.BBasis s i l) (b : Y.BBasis s j m) (c : (X ⊗ Y).BBasis s d n)
    (a' : X.BBasis t i l) (b' : Y.BBasis t j m) (c' : (X ⊗ Y).BBasis t d n) :
    crossMat t e a' b' c' * (glTens (X.etTransC p σ a a', Y.etTransC p σ b b')).val =
      ((X ⊗ Y).etTransC p σ c c').val * crossMat s e a b c := by
  unfold etTransC
  rw [← map_glTens]
  exact etTransC_stdEmb (etTrans_cross p e hs ht h a b c a' b' c')

namespace MumfordTate

variable {K : IntermediateField ℚ ℂ}

omit [ArtinKit] in
lemma LandsIn.gal_apply {k : Type*} [Field k] {s : k →+* ℂ} (hs : LandsIn s K)
    (e : K ≤ qbar) (σ : GK K) (a) :
    σ.val ((hs.mono e).lift a) = (hs.mono e).lift a :=
  (mem_GK K).mp σ.2 _ (hs.mem a)

lemma FrameOp.et_natural (e : K ≤ qbar) (σ : GK K) :
    (et p σ.val).Natural K where
  along ht f h a b := etTransC_along p _ _ (ht.gal_apply e σ) f h h a.b b.b a.b b.b
  shift hs h a b := etTransC_shift p _ _ (hs.gal_apply e σ) h a.b b.b a.b b.b
  cross hs h a b c := etTransC_cross p _ _ (hs.gal_apply e σ) h a.b b.b c.b a.b b.b c.b

variable [Frames.Existence] [EmptyNatural]
variable {k : Type} [Field k] {s : k →+* ℂ} {X : Cell (SchFT k)} {i : ℤ}
    {n : Type} [DecidableEq n] [Fintype n]

omit [ArtinKit] in
lemma FrameOp.Natural.gl {A : FrameOp} (h : A.Natural K)
    (hs : LandsIn s K) (r : X.Frames s i n) :
    (A.gauge s).gl X i r.b = A.mat r :=
  let R : FrameRule K Unit := ⟨fun _ => A⟩
  (FrameRule.Natural.of_slot (R := R) (fun _ => h)).slot hs () r

lemma etGauge_gl (hs : LandsIn s qbar) {σ : GQ}
    (h : ∀ x, σ (hs.lift x) = hs.lift x)
    (b : X.BBasis s i n) :
    (etGauge s p σ).gl X i b = X.etTransC p σ b b := by
  have : CharZero k := s.charZero
  let u : k →ₐ[ℚ] ℂ := { s with
    commutes' := DFunLike.congr_fun (Subsingleton.elim
      (s.comp (algebraMap ℚ k)) (algebraMap ℚ ℂ)) }
  let L := u.fieldRange
  have e : L ≤ qbar := by rintro _ ⟨x,rfl⟩; exact hs.mem x
  have hsL : LandsIn s L := fun x => ⟨x,rfl⟩
  have hσ : σ ∈ GK L := by
    refine (mem_GK L).mpr fun y hy => ?_
    obtain ⟨x,hx⟩ := hy
    rw [← show hs.lift x = y from Subtype.ext hx]
    exact h x
  exact (FrameOp.et_natural p e ⟨σ,hσ⟩).gl hsL (Frames.ofB b)

lemma etGauge_gl_rat {s : ℚ →+* ℂ} {X : Cell (SchFT ℚ)} (σ : GQ)
    (b : X.BBasis s i n) :
    (etGauge s p σ).gl X i b = X.etTransC p σ b b :=
  etGauge_gl p .rat (fun x => DFunLike.congr_fun (Subsingleton.elim
    (σ.toRingHom.comp (LandsIn.rat (s := s)).lift) (LandsIn.rat (s := s)).lift) x) b

end MumfordTate
end OAI.NumberTheory.Transcendence
