module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Vox.Panel
public import OAI.ArithmeticGeometry.Langlands.AinfBrackets

/-!
# From windows to panels: scalar interface

The construction up to this point handles all optical input,
separate from algebraic amplification, fibre/contact calculations,
and folding.

Reed is at scalar level (no number field yet):
* Stacked W5 panel has all the basic rules, costs, Frobenius sliding,
  exactness of precision, and length on a narrow integral probe.
* Ordinary W3 voxels on Whole, at least for narrow images, show up
  inside W5 by restriction along θ.

On the proof side one will also know exactly how the W5 voxels are
computed via auxiliary stacks, used separately in the motion calculation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open ArithmeticGeometry.Langlands

open EN MT Analysis.Langlands.Square Vox AddGroup

/-- Narrow frame, any position. -/
structure Strip (p : ℕ) (f : Image) : Prop extends Frame f where
  band : ∃ I, Narrow (Real.log p) I ∧ InBand f I

variable {p : ℕ} [Fact p.Prime] {B : Bank} {mode : Mode}

structure Reed (O : Optic B p mode) where
  /-- Literal W5 windows. -/
  tone : ℕ → Image → Vox B.geo (AinfC p)
  panel n : Panel B (tone n) n
  seen n {f} : Strip p f → (tone n f).Seen (Int.castAddHom _)
  shift n m {f} : Frame f → (p ^ n : AinfC p) • tone (n+m) f = tone m f
  spend n {f} : Frame f → ∀ r : ℚ, 0 < r →
    boxBracket p r • tone n f = tone n (spend mode p r f)
  slide n {f} : Frame f → ∀ j : ℤ,
    tone n (MT.slide (j * Real.log p) f) = (tone n f).pull (boxPhi p j).toAddMonoidHom
  /-- Stack evaluation formula at any fitted ghost. -/
  pilot (n) {f} : Frame f → ∀ (A : Sample p 1) (j : ℤ),
    WFit mode A n (MT.slide (j * Real.log p) f) →
    ∀ {X : Type} [AddCommGroup X] [FG X] (i : X →+ AinfC p) (r : X →+ Stack p n A),
      (∀ x l, A.embed ((r x).coeff l) = Ball.proj p 1
          (Tilt.sharpInt ((AG.pfrobEquiv _ p ^ (-j)) ((i x).coeff l)))) →
      (tone n f).run i = Echo.test r (O.stack A n (MT.slide (j * Real.log p) f))
  /-- Literal W3 windows; used only for narrow frames. -/
  note : Image → Vox B.geo (Whole p)
  stable {f} : Strip p f → (note f).Stable
  read {f} : Strip p f → ∀ {n} (A : Sample p n), OFit mode A f →
    ∀ {X : Type} [AddCommGroup X] [FG X] (i : X →+ Whole p) (r : X →+ A),
    (∀ x, Ball.proj p n (i x) = A.embed (r x)) →
    (note f).run i = Echo.test r (O.plain A f)
  listen {f} : Strip p f →
    ∃ n, (note f).pull (Ainf.theta p (Cp p)).toAddMonoidHom ≤ tone n f

namespace Strip

variable {f g : Image}

omit [Fact p.Prime] in
lemma smaller (s : Strip p f) (hg : Frame g) (le : g ≤ᵐ[rays] f) : Strip p g :=
  let ⟨_,n,b⟩ := s.band; ⟨hg,_,n,b.weaken hg.nonneg le⟩

omit [Fact p.Prime] in
lemma of_mask {I : Set ℝ} (h : Mask f I) (n : Narrow (Real.log p) I) : Strip p f :=
  ⟨h.toFrame, _, n, h.band⟩

lemma fit (s : Strip p f) {n} (A : Sample p n)
    (h : mode = .base → EnergyLE f (depthBudget p n)) :
    OFit mode A f :=
  let ⟨_,w,b⟩ := s.band; ⟨s.toFrame, ⟨_,w.mono A.log_le_width,b⟩, h⟩

end Strip
end OAI.NumberTheory.Langlands.WeightMonodromy
