module

public import OAI.NumberTheory.Transcendence.Curves.Cobar.ArchSpec
public import OAI.NumberTheory.Transcendence.Curves.Cobar.Classes
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchMatch
import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Align
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightBounds

/-!
# Hodge criterion for paths on punctured lines

The log simplex classes (Hodge filtration via logarithmic forms) have
also the right weight bound by truncation. The resulting one-sided
inclusions suffice for alignment of the Hodge realization.
-/

public section

open Matrix CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Groups MixedTate MumfordTate

namespace Cell.Frames

lemma dual_align_of_basis [FrameMixed] {k : Type} [Field k] {s : k →+* ℂ}
    {X : Cell (SchFT k)} {i : ℤ} {n : Type} [Fintype n] [DecidableEq n]
    (r : X.Frames s i n) (p : TMatrix n)
    (h : glDual r.period = p.P)
    (hw : ∀ j, X.period s i (r.d j) ∈ X.W s ℂ i (2 * p.deg j))
    (hf : ∀ j, r.d j ∈ X.FD i (p.deg j)) :
    r.hsys.dual = p.toSys := by
  apply p.align_dual r.hsys r.mhs _ h
  · intro j
    refine ⟨(r.period⁻¹).val *ᵥ (Pi.single j 1), (r.mem_W ..).mpr ?_, ?_⟩
    · rw [B_period_inv, D_single]
      exact hw j
    · rw [mulVecLin_apply, hsys_P, mulVec_mulVec, Units.mul_inv, one_mulVec]
  · intro j
    refine ⟨(r.period⁻¹).val *ᵥ (Pi.single j 1), (r.mem_F ..).mpr ?_, ?_⟩
    · rw [B_period_inv, D_single]
      exact X.period_mem_F _ _ (hf j)
    · rw [mulVecLin_apply, hsys_P, mulVec_mulVec, Units.mul_inv, one_mulVec]
  · intro a v hv
    exact RSys.mem_hodgePiece.mpr fun t => r.mhs.action_mulVec t hv

end Cell.Frames

namespace Curves

open Cobar Cobar.Curve Cell

section
variable {k A α : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
  {x y : Sol (.id k) A} {n : ℕ}

lemma weight_pullClasses [Geo.Mixed] (s : k →+* ℂ) (d : Candidates x y α n) (w : Word α n) :
    (bar x y n).period s 0 (inBar (pullClasses d) w) ∈
      (bar x y n).W s ℂ 0 (2 * w.val.length) := by
  rw [inBar, pullClasses, period_pullD, period_pullD]
  apply pullB_mem_W
  apply pullB_mem_W
  rw [W_top_of_amp _ _ _ _ _ w.val.length _ le_rfl]
  · trivial
  · intro i
    rw [Raw.cell_deg, sub_neg_eq_add, zero_add, Int.ofNat_le]
    exact i.2.down

lemma poleEquiv_extend [Finite α] (p : α ↪ k) (x : k) (hx) (s : k →+* ℂ) :
    poleEquiv p s ((poleSol p x hx).extend s) = poleAt p x hx s :=
  Subtype.ext (congrArg s (polePt_t ..))

end

theorem ArchPathRealization.assemblyStep [ArchTheory] [Geo.Mixed] [CurveTopo]
    [IteratedComparison] [FreeLine] [CurveVanish] [KunB]
    (h : LogSimplexClasses) : ArchPathRealization := by
  intro k α _ _ _ hs p x y hx hy n _
  let a := poleSol p x hx
  let b := poleSol p y hy
  choose c hc ht using fun (w : Word α n) =>
    h a b (poleDlog p ∘ w.val.get) (fun i => ⟨_, poleDlog_eq p _⟩)
  let d := inBar (pullClasses c)
  have aux (s : k →+* ℂ) (P)
      (hp : IsPathMatrix (poleMap p s) (poleAt p x hx s) (poleAt p y hy s) n P) :
      ∃ r : (bar a b n).Frames s 0 (Word α n),
        (∀ w, r.d w = d w) ∧ r.hsys.dual = P.toSys := by
    obtain ⟨z, -⟩ := poleLine_normal p s
    obtain ⟨r, rd, rP⟩ := (integrates_pullClasses ht).exists_frames z P.P (fun j => by
      rw [← ordinaryRat_poleEquiv]
      erw [poleEquiv_extend, poleEquiv_extend]
      exact hp.column_mem j)
    refine ⟨r, rd, r.dual_align_of_basis _ rP (fun w => ?_) (fun w => ?_)⟩
    · rw [hp.deg, rd]
      exact weight_pullClasses s c w
    · rw [hp.deg, rd]
      exact pullD_mem_FD _ (pullD_mem_FD _ (hc w))
  obtain ⟨s⟩ := hs
  obtain ⟨Q, hQ⟩ := exists_path_matrix _ (poleAt p x hx s) (poleAt p y hy s) n
  obtain ⟨r, rd, -⟩ := aux s Q hQ
  refine ⟨r.d, fun t P hp => ?_⟩
  obtain ⟨r', rd', hP⟩ := aux t P hp
  exact ⟨r', DFunLike.ext _ _ (fun j => (rd' j).trans (rd j).symm), hP⟩

theorem PathConjugates.assemblyStep [ArchTheory] [FreeLine] (h : ArchPathRealization) :
    PathConjugates := by
  intro σ α _ _ p x y hp hx hy hx' hy' _ n
  let s := algebraMap qbar ℂ
  let t := σ.toRingHom.comp s
  let q : α ↪ qbar := ⟨fun i => ⟨_, hp i⟩, fun _ _ e => p.injective (congrArg Subtype.val e)⟩
  let a : qbar := ⟨x.1, hx.1⟩
  let b : qbar := ⟨y.1, hy.1⟩
  have ha (i) : a ≠ q i := fun e => (mem_poleDomain ..).mp hx' i (congrArg s e)
  have hb (i) : b ≠ q i := fun e => (mem_poleDomain ..).mp hy' i (congrArg s e)
  obtain ⟨d, hd⟩ := h ⟨s⟩ q a b ha hb n
  obtain ⟨r, rd, e⟩ := hd s (pathMatrix p x y n)
    (pathMatrix_isPathMatrix (p := p) (x := x) (y := y) hx' hy' n)
  obtain ⟨r', rd', e'⟩ := hd t
    (pathMatrix (poleMap p σ.toRingHom) (Endpoint.map σ.toRingHom x) (Endpoint.map σ.toRingHom y) n)
    (pathMatrix_isPathMatrix (p := poleMap p σ.toRingHom) (x := Endpoint.map σ.toRingHom x)
      (y := Endpoint.map σ.toRingHom y) (poleAt q a ha t).property (poleAt q b hb t).property n)
  dsimp only [PathPair]
  rw [← e, ← e']
  exact (r.hsys_conjugate r' .val rfl (rd.trans rd'.symm)).dual

end Curves
end OAI.NumberTheory.Transcendence
