module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Spread
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Reed

/-!
# Availability of active motions on short bands
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open ArithmeticIntersections

variable {X : Type} [Lattice X] [Ranked X] [BT X]
         {Y : Type} [Lattice Y] [Ranked Y] [BT Y]
         {Z : Type} [Lattice Z] [Ranked Z] [BT Z]

variable {R : Arith} [R.Coherent] {p : Nat.Primes} {K : GField} {b : ℝ}

/-- Voltage movement for a given age range `2*c`, using the lower slope. -/
def volts (J : FBand b) (d c : ℝ) := d * (J.lower * (2*c))

/-- Product of voltage and active mass. -/
def cash (K : GField) (J : FBand b) (d c : ℝ) :=
  (2*c * (J.len / K.d)) * volts J d c

/-- Availability of active motions. The Fan is fixed across bands and age ranges. -/
def Launches (C : Crown p K.G) (I : Ink p X)
    (A : R.Bundle) {o : X} (Qx : Prism A.Cut o) (slot : Profile K.G → A.Cut)
    (B : FBand b) (i : K.G) : Prop :=
  ∀ h : ℝ, ∃ (d : ℝ) (f : Fan p), h < d ∧ f.OK d (C.root i) ∧
    ∀ ⦃c δ : ℝ⦄, 0 < c → 0 < δ → ∀ᶠ J in mesh B,
      ∃ r g, Fronts A Qx slot J c r ∧ Roll C I o r g ∧
        Spread f o (fun y t => g y (d*t)) (volts J d c) (cash K J d c) δ

def Matches (C : Crown p K.G) (k : K.G → ℝ) : Prop :=
  ∀ i ∈ C.tips, ∀ j, C.depths (C.root i) j = k (i⁻¹ * j)

lemma cash_eq (K : GField) (J : FBand b) (d c : ℝ) :
    cash K J d c = ((2*c)^2*d) * (tile J / Nat.card K.G) := by
  rw [K.card_G,cash,volts,tile]; ring

variable {C : Crown p K.G} {k : K.G → ℝ} {i : K.G}

lemma Matches.self (h : Matches C k) : k 1 = 0 := by
  obtain ⟨i,hi⟩ := C.nonempty
  simpa using (h i hi i).symm

lemma Matches.leaf (h : Matches C k) (hi : i ∈ C.tips) (d : ℝ) :
    C.leaf i d = orbitTip k i d := by
  ext j
  by_cases he : j = i
  · subst j; rw [orbitTip_self h.self,Crown.leaf,ite_eq_left rfl]
  · rw [orbitTip_ne _ _ he,Crown.leaf,ite_eq_right he,h i hi j]

lemma Matches.span (h : Matches C k) (hi : i ∈ C.tips) :
    C.span (C.root i) = ∑ j, k j := by
  simpa [h.leaf hi, sum_orbitTip] using (C.sum_leaf i 0).symm

lemma Matches.light (h : Matches C k) :
    C.Light (∑ j, k j) :=
  fun _ hi => (h.span hi).le

lemma bank [ShadeAPI] [SpreadAPI] [MetricSpace Y] [BTMetric Y] [BT.Flat Y] [BT.Charted Z]
    {P : BT.Product X Y Z} {I : Ink p X} {T : Ink p Y}
    {A V : R.Bundle} {o : X} {q : Y}
    {Qx : Prism A.Cut o} {Qy : Prism V.Cut q}
    {slot : Profile K.G → A.Cut} {M : K.G → Score2 V.Cut} {L} {B : FBand b}
    (hp : Partner P I T) (hok : InkOK I) (hL : 0 < L)
    (h : ∀ i, ∃ (C : Crown p K.G) (D : ℝ), i ∈ C.tips ∧ Matches C k ∧
      Launches C I A Qx slot B i ∧ Shade C T q (tones V Qy M) L D) :
    ReedBank A V P Qx Qy slot M k L B := by
  intro i
  obtain ⟨C,D,hi,hk,active,passive⟩ := h i
  obtain ⟨d,f,hdf,hf,launch⟩ := active (max (∑ j, k j) D)
  have hd := (le_max_left ..).trans_lt hdf
  have hd' := (le_max_right ..).trans hdf.le
  refine ⟨d,hf.pos,hd.le,?_⟩
  intro c hc ε hε
  let F := (2*c)^2*d
  have hF : 0 < F := mul_pos (by positivity) hf.pos
  obtain ⟨δ,hδ,recover⟩ := SpreadAPI.recover hi hf (ε/F) (div_pos hε hF)
  filter_upwards [launch hc hδ] with J hJ
  obtain ⟨r,g,hr,hg,hfg⟩ := hJ
  refine ⟨r,probes p g (C.root i) d,hr,?_,?_⟩
  · rw [← hk.leaf hi]
    exact ShadeAPI.shield hp hg passive hL hk.light hi hd hd'
      (mul_nonneg J.lower_pos.le hc.le)
  · have hh := recover hok hg hfg
    rw [cash_eq,mul_right_comm, mul_div_cancel₀ ε hF.ne'] at hh
    exact hh

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
