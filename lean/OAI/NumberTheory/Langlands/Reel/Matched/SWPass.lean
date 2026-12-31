module

public import OAI.NumberTheory.Langlands.Reel.Director
public import OAI.NumberTheory.Langlands.Reel.ConnectedPrint
public import OAI.NumberTheory.Langlands.Reel.Chorus.Spotlight
import OAI.NumberTheory.Langlands.Reel.Well
import OAI.NumberTheory.Langlands.Reel.Stage.Recovery
import OAI.NumberTheory.Langlands.Reel.Axis

/-!
# SW producer given a sufficiently extended field
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.Reel
open _root_.Filter
variable [PeriodRings]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    {ℓ : ℕ} [Fact ℓ.Prime] {D : Hub} {ι : QpBar ℓ ≃+* ℂ} {j : Port D ι}
    {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}

open BlochKato

variable [GeoAPI] [StabProjection K] [PrimeDistribution K]

theorem Matched.sw_movie (stk : Stock K) (st : Studio)
    {M : GField} (me : M.U = fieldMask e) (qi : GField.qi ≤ M)
    {X : FRep (QpBar ℓ) (AbsGal F)} {w : ℤ} {n : ℕ}
    {P : Param (galMask K (fieldMask e))}
    (h : Matched ι w (fieldMask.view e X) P) (wx : w ≤ 0)
    (zero : w = 0 → (∃ g, P.char g ≠ P.char 1) ∧ Linked P.char)
    (dim : X.dim = n) (ge : X.Geometric) (s : X.Simple) (ne : ¬ X.Iso 1)
    (c : X.Z1) (ex : c.extension.Geometric) (nz : X.mkH1 c ≠ 0)
    (O : Origins K) :
    ∃ B : Movie K n 1, B.SW ∧ B.Produced O ∧ B.D.ℓ.val = ℓ ∧ B.τ.w = w := by
  obtain ⟨water⟩ := water ι
  have li : LinearIndependent (QpBar ℓ) (X.mkH1 ∘ fun _ : Fin 1 => c) := by
    refine Fintype.linearIndependent_iff.mpr (fun a ha i => ?_)
    simpa [nz,Subsingleton.elim i 0] using ha
  obtain ⟨u,q,b,g,d⟩ :=
    ((h.screens stk st water dim Nat.one_pos O M me).and
      (Chorus.sw water _ ge (fun _ => ex) li dim s ne)).exists
  obtain ⟨C,f,τ,Y,d₀,enc,sound,prod,sh,_,p,mask,hue⟩ := q b g 0
  let B : Movie K n 1 := ⟨C,_,f,τ,Y,d₀,enc⟩
  have t : τ.Valid d₀ := sound.tint
  obtain ⟨a,r⟩ := connected_print sh.reads t.toArch p.char
  refine ⟨B,{
    toSound := sound
    weight := p.wt.le.trans wx
    mask := show C.hue ≤ C.mask from by rw [hue, mask]; exact qi
    nontrivial := fun hw => a (zero (p.wt.symm.trans hw)).1
    connected := fun hw => r (zero (p.wt.symm.trans hw)).2
    recovers := sh.recovers (d.comp (fieldMask.toAbs e).surjective)
    positive := fun hw _ hp => splits_nonzero t sound.hidden hw.ne hp
  },prod,u.2.res,p.wt⟩

end OAI.NumberTheory.Langlands.Reel
