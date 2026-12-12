module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysBase
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysFacts
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.HConjugate
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtOpPull
import OAI.NumberTheory.Transcendence.Groups.RSys.Match

/-! # Matched conjugation for full systems -/

public section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence
open Groups MumfordTate

variable {K L : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
variable {σ : GalC}

theorem MumfordTate.SysConjugate.hConjugate {pp : Deep.PP} {X : Sys K n} {Y : Sys L n} {c}
    (h : SysConjugate (Geometric pp) σ X Y c) (hK : K ≤ qbar) (hL : L ≤ qbar) :
    HConjugate σ (X.restrict qbar RI.hod) (Y.restrict qbar RI.hod) := by
  refine .of_matches (RSys.Matches.restrict h hK hL _ _ Empty.elim ?_)
  rintro _ _ _ _ _ _ ⟨Z,hz,rfl,rfl,_⟩
  exact .of ⟨_, GeometricAt.arch hz le_rfl, rfl, rfl⟩

namespace Cell.Frames

variable [RealizationKit] (pp : Deep.PP) [SysFacts pp]

/-- With common de Rham frame and conjugate embeddings of the
field of geometry, systems are matched conjugates including the
transport on geometric étale cohomology. -/
theorem sys_conjugate {k : Type} [Field k] {s t : k →+* ℂ}
    {X : Cell (SchFT k)} {i : ℤ} (r : X.Frames s i n) (r' : X.Frames t i n)
    (hK : K ≤ qbar) (hL : L ≤ qbar) (hs : LandsIn s K) (ht : LandsIn t L)
    (h : σ.toRingHom.comp s = t) (hd : r.d = r'.d) :
    SysConjugate (Geometric pp) σ (r.sys pp K) (r'.sys pp L)
      (fun p => X.etTransC p (galCRes σ) r.b r'.b) := by
  have : CharZero k := s.charZero
  have : Algebra.IsAlgebraic ℚ k := (hs.mono hK).isAlgebraic
  obtain ⟨Y,f,hf⟩ := ForgetToQ.exists_surj X
  obtain ⟨m,⟨a⟩⟩ := Y.exists_frames (algebraMap ℚ ℂ) i
  have ha : SysConjugate (Geometric pp) σ (a.sys pp K) (a.sys pp L)
      (fun p => Y.etTransC p (galCRes σ) a.b a.b) :=
    .of ⟨_, (sysRule pp ⊥).geometric_rat a, (a.base_sys pp _).symm,
      (a.base_sys pp _).symm, fun _ => rfl⟩
  refine ha.epi'
    ⟨(sysRule_natural pp hK).along hs f (Subsingleton.elim ..) a r,
     (sysRule_natural pp hL).along ht f (Subsingleton.elim ..) a r', ?_, ?_⟩
    ((LinearMap.surjective_toMatrixOver_mulVec ..).mpr (hf _ _ _ _))
  · simp only [sys, FrameRule.dR_along, ← hd, ← h]
    rfl
  · intro p
    symm
    apply etTransC_along p (hs.mono hK) (ht.mono hL)
    intro x
    apply Subtype.ext
    rw [galCRes_coe]
    exact DFunLike.congr_fun h x

end Cell.Frames
end OAI.NumberTheory.Transcendence
