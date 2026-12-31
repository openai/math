module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Sample
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Stack
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Frames
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Bank

/-!
# Finite ghost maps

For m ≥ l > 0, the m-th ghost descends to a map from length l
with mod p coefficients to mod p^l.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.Stack

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime] {l m : ℕ}

private lemma ghost_small (hl : 0 < l) (hm : l ≤ m) (x : WittVector p (Whole p))
    (h : map p l (Ball.proj p 1) (of p l x) = 0) :
    Ball.proj p l (WittVector.ghostComponent m x) = 0 := by
  rw [Ball.zero_iff hl,WittVector.ghostComponent_apply,aeval_wittPolynomial]
  refine deep_sum (fun i _ => ?_)
  have hpow : Deep p ((p : Whole p)^i) i := by simpa using (Ball.depth_prime.pow i).deep
  rcases lt_or_ge i l with hi|hi
  · have hx : Deep p (x.coeff i) 1 := by
      have e := congrArg (·.coeff ⟨i,hi⟩) h
      rwa [coeff_map,coeff_of,coeff_zero,Ball.zero_iff Nat.zero_lt_one,Nat.cast_one] at e
    refine (hpow.mul (hx.pow (p^(m-i)))).mono ?_
    rw [mul_one]
    have h1 : m-i < p^(m-i) := Nat.lt_pow_self (Nat.Prime.one_lt Fact.out)
    exact_mod_cast (show l ≤ i+p^(m-i) from by omega)
  · exact (hpow.mono (Nat.cast_le.mpr hi)).mul_of_zero (deep_zero_iff.mpr (unitBall.norm_le_one _))

public section

/-- Descended ghost. -/
def ghost (hl : 0 < l) (hm : l ≤ m) :
    Stack p l (Ball p 1) →+* Ball p l :=
  ((map p l (Ball.proj p 1)).comp (of p l)).liftOfSurjective
    ((map_surjective p l (Ball.surj p 1)).comp (surj p l))
    ⟨(Ball.proj p l).comp (WittVector.ghostComponent m),fun x h => ghost_small hl hm x h⟩

variable (hl : 0 < l) (hm : l ≤ m)

lemma ghost_proj (x : WittVector p (Whole p)) :
    ghost hl hm (map p l (Ball.proj p 1) (of p l x)) =
      Ball.proj p l (WittVector.ghostComponent m x) := by
  rw [ghost,← RingHom.comp_apply (map p l (Ball.proj p 1)),RingHom.liftOfSurjective_comp_apply]
  rfl

lemma ghost_teich (x : Whole p) :
    ghost hl hm (teich p l (Ball.proj p 1 x)) = Ball.proj p l (x^(p^m)) := by
  rw [← map_teich,← of_teichmuller,ghost_proj,WittVector.ghostComponent_teichmuller]

lemma reduce_ghost {k : ℕ} (hk : 0 < k) (h : k ≤ l) (x : Stack p l (Ball p 1)) :
    Ball.reduce p h (ghost hl hm x) = ghost hk (h.trans hm) (trunc h x) := by
  obtain ⟨x,rfl⟩ := map_surjective p l (Ball.surj p 1) x
  obtain ⟨_,rfl⟩ := surj p l x
  rw [trunc_map,trunc_of,ghost_proj,ghost_proj,Ball.reduce_proj]

end
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.Stack
end

/-!
# Conditions for using an optical window

Width is in negative log radius. Budget is in energy units. Zoom windows
have the same width constraints as finite windows, but no budget constraint.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open Analysis.Langlands.Square Filter Set

inductive Mode
  | base
  | zoom

/-- Valid image (width constraint and, at base, energy constraint). -/
structure Fits (m : Mode) (w b : ℝ) (f : Image) : Prop extends Frame f where
  narrow : ∃ I, Narrow w I ∧ InBand f I
  energy : m = .base → EnergyLE f b

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- Ordinary budget at precision n. -/
def depthBudget (p n : ℕ) := n * Real.log p

/-- Stack budget at precision 1 for length l. -/
def stackBudget (p l : ℕ) := (p * Real.log p) / (p:ℝ)^l

abbrev OFit (m : Mode) (A : Sample p n) :=
  Fits m A.width (depthBudget p n)

abbrev WFit (m : Mode) (A : Sample p 1) (l : ℕ) :=
  Fits m A.width (stackBudget p l)

variable {m : Mode} {w b : ℝ} {f g : Image}

lemma Fits.of_mask {I} (h : Mask f I) (hn : Narrow w I)
    (he : m = .base → EnergyLE f b) : Fits m w b f :=
  ⟨h.toFrame, ⟨_,hn,h.band⟩, he⟩

lemma fits_zero (hb : 0 ≤ b) : Fits m w b 0 :=
  .of_mask (mask_zero ∅) ⟨0,empty_subset _⟩ (fun _ => energyLE_zero hb)

lemma Fits.of_le (h : Fits m w b f) (hg : Frame g) (he : g ≤ᵐ[rays] f) : Fits m w b g := by
  obtain ⟨_,hn,hb⟩ := h.narrow
  exact ⟨hg, ⟨_, hn, hb.weaken hg.nonneg he⟩, fun u => (h.energy u).weaken he⟩

lemma Fits.congr (h : Fits m w b f) (he : f =ᵐ[rays] g) : Fits m w b g :=
  h.of_le (h.toFrame.congr he) he.symm.le

lemma Fits.mono (h : Fits m w b f) {w' b'} (hw : w ≤ w') (hb : b ≤ b') :
    Fits m w' b' f := by
  obtain ⟨_, hn, hi⟩ := h.narrow
  exact ⟨h.toFrame,⟨_, hn.mono hw, hi⟩, fun u => (h.energy u).mono (fun _ h => h.trans hb)⟩

lemma Fits.inf (h : Fits m w b f) (hg : Frame g) : Fits m w b (f ⊓ g) :=
  h.of_le (h.toFrame.inf hg) (Eventually.of_forall fun _ => inf_le_left)

lemma Fits.sup (h : Fits m w b f) (hg : Fits m w b g)
    {I} (hn : Narrow w I) (hi : InBand f I) (hj : InBand g I) :
    Fits m w b (f ⊔ g) :=
  ⟨h.toFrame.sup hg.toFrame, ⟨_, hn, hi.sup hj⟩, fun u => (h.energy u).sup (hg.energy u)⟩

lemma Fits.indicator (h : Fits m w b f) {s : Set Xi} (hs : MeasurableSet s) :
    Fits m w b (s.indicator f) := by
  refine h.of_le (h.toFrame.indicator hs) ?_
  filter_upwards [h.nonneg] with x hx
  by_cases e : x ∈ s <;> simp [e,hx]

/-- Translate image to the right (increase negative log radius). -/
def slide (d : ℝ) (f : Image) : Image :=
  fun x => f (x.1,x.2-d)

/-- Drop the lowest t units of temperature. -/
def peel (t : ℝ) (f : Image) : Image :=
  fun x => max (f x - t) 0

/-- Drop the lowest d units of energy. -/
def fade (d : ℝ) (f : Image) : Image :=
  fun x => max (f x - d / radius x) 0

/-- Image transformation for a nonzero lift of depth d in base p units. -/
def spend (m : Mode) (p : ℕ) (d : ℝ) (f : Image) : Image :=
  match m with
  | .base => fade (d * Real.log p) f
  | .zoom => if d = 0 then f else 0

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
end
end

/-!
# Optical data

Paper 7 W3, W5: windows. Data only; see `OpticAPI` for laws.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN

/-- Windows in a finite bank at the prime p. Base or zoom. -/
structure Optic (B : Bank) (p : ℕ) [Fact p.Prime] (m : Mode) where
  /-- Ordinary window at any precision; use on `OFit` images. -/
  plain {n : ℕ} (A : Sample p n) : Image → Probe B A
  /-- Stacked window at precision 1; use on `WFit` images. -/
  stack (A : Sample p 1) (l : ℕ) : Image → Probe B (Stack p l A)

/-- x is the pull of y (along f; based at zero). Stated by its reading
criterion, rather than a particular construction of the pull. -/
def Pulls {G : Geo finiteKit} {A C : AL} (x : Em G A) (y : Em G C) (f : A → C) : Prop :=
  ∀ ⦃X : L⦄ (z : State G X) (v : X → A),
    Sees x z v ↔ Sees (Em.c G A 0) z v ∧ Sees y z (fun a => f (v a))

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
