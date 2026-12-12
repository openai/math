module

public import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Align
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action

/-!
# TMatrix alignment on frames and a weight bound
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open AlgebraicGeometry Groups MumfordTate Matrix

/-- Upper weight bound from upper bounds on the decreasing filtrations. -/
lemma Groups.IsOpposed.topW_of_bot
    {V : Type*} [AddCommGroup V] [Module ℂ V] {W F G : ℤ → Submodule ℂ V}
    (h : IsOpposed W F G)
    {p q : ℤ} (hF : F (p+1) = ⊥) (hG : G (q+1) = ⊥) :
    W (p + q) = ⊤ := by
  have stable (n) (hn : p + q ≤ n) : W n ≤ W (p + q) := by
    induction n, hn using Int.leInduction with
    | base => exact le_rfl
    | succ n hn ih =>
      have e := h.spanning (n+1) (p+1) (n-p+1) (by omega)
      have g : G (n-p+1) = ⊥ := bot_unique ((h.antiG (by omega)).trans hG.le)
      exact le_trans (by simpa [g,hF] using e) ih
  obtain ⟨n,hn⟩ := h.topW
  exact top_unique ((hn.ge.trans (h.monoW (le_max_left _ _))).trans (stable _ (le_max_right _ _)))

variable {k : Type} [Field k]

/-- If F is bounded above by p, W is bounded above by 2p. -/
lemma Cell.W_top_of_F_bot [FrameMixed]
    (X : Cell (SchFT k)) (s : k →+* ℂ) (i p : ℤ)
    (h : X.F s i (p+1) = ⊥) :
    X.W s ℂ i (2*p) = ⊤ := by
  obtain ⟨n,⟨r⟩⟩ := X.exists_frames s i
  have hF : r.F (p+1) = ⊥ := by
    ext x
    rw [Frames.mem_F, h, Submodule.mem_bot, Submodule.mem_bot,
      map_eq_zero_iff _ r.bijective_B.injective]
  have hW : r.W (2*p) = ⊤ := by
    rw [two_mul]
    refine r.opposed.topW_of_bot hF ?_
    ext
    rw [mem_conjSub, hF, Submodule.mem_bot, Submodule.mem_bot]
    simp
  refine top_unique fun x _ => ?_
  obtain ⟨y,rfl⟩ := r.bijective_B.surjective x
  rw [← Frames.mem_W, hW]
  exact Submodule.mem_top

lemma Cell.W_twice_degree [FrameMixed]
    (X : Cell (SchFT k)) (s : k →+* ℂ) (i p : ℤ)
    (h : ∀ a, i - X.deg a ≤ p) :
    X.W s ℂ i (2*p) = ⊤ :=
  X.W_top_of_F_bot s i p (X.F_eq_bot_of_lt s i (fun a => by have := h a; omega))

variable {X : Cell (SchFT k)} {s : k →+* ℂ} {i : ℤ} {n : Type} [Fintype n] [DecidableEq n]

lemma Cell.Frames.mem_hsys_dRSub [FrameMixed] (r : X.Frames s i n)
    (S : Submodule ℂ (X.HB (Sp.pt s) ℂ i)) (v : n → ℂ) :
    v ∈ r.hsys.dRSub (S.comap r.B) ↔ r.D v ∈ S := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    rw [mulVecLin_apply, hsys_P, D_period]
    exact hw
  · intro hv
    exact ⟨r.period⁻¹.val *ᵥ v, by rwa [SetLike.mem_coe, Submodule.mem_comap, B_period_inv],
      by simp [hsys_P,mulVec_mulVec]⟩

lemma Cell.Frames.piece_eq [FrameMixed] (r : X.Frames s i n) :
    r.mhs.piece = r.hsys.hodgePiece id :=
  (r.arch_hasMHS .top).hodgePiece_eq.symm

lemma MixedTate.TMatrix.align_frames_dual [FrameMixed]
    (p : TMatrix n) (r : X.Frames s i n)
    (hP : glDual r.period = p.P)
    (hW : ∀ a, X.period s i (r.d a) ∈ X.W s ℂ i (2 * p.deg a))
    (hF : ∀ a, X.period s i (r.d a) ∈ X.F s i (p.deg a)) :
    r.hsys.dual = p.toSys := by
  refine p.align_dual r.hsys r.mhs (fun a => (congrFun r.piece_eq a).le) hP
    (fun a => (r.mem_hsys_dRSub _ _).mpr ?_) (fun a => (r.mem_hsys_dRSub _ _).mpr ?_)
  · rw [r.D_single]; exact hW a
  · rw [r.D_single]; exact hF a

end OAI.NumberTheory.Transcendence
