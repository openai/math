module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Arena
public import OAI.NumberTheory.Langlands.Charge

/-!
# External loss charge certificate

For one offset. Generic block cuts (the hulls) in the tensor.
Each is either

* clean: read on one passive score and jointly carried with the common
  marker. Terminal triangle credit exact up to clipped covariance tolerance.
* mixed: terminal triangle flat-core credit. Needs tiny terminal slope.

Credits pay for need. No joint law of all block markers is used.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open MeasureTheory

variable {J : Type} [Fintype J]

namespace Book

/-- Covariance of marker values using one clip f. -/
def cov {L : Type*} [CompleteLattice L] [Ranked L] (f : ℝ → ℝ)
    (S Z : Score L) := ∫ p, f p.1 * f p.2 ∂(S.pairLaw Z)

section

variable (b : Book J) (a : Arena)
variable (f : ℝ → ℝ) (S : Score a.B)
variable (r : J → ℝ → a.A)

/-- Clean hull, with local marker Z giving actual slit age. -/
structure Clean (θ m V η : ℝ) (j : J) (Y : a.C) (Z : Score a.B) : Prop where
  watt : Watt Z.law f m
  meets : a.Q.Carries (S.pairGrid Z)
  heat : b.bonus j ≠ 0 → b.hit j ≤ 2 * cov f S Z - b.load j * V + η
  read : (a.I.reader Z.grid).Reads (fun t => r j (b.width j * (θ + f t))) Y

/-- Mixed hull (coefficient prime), no marker. -/
structure Dirty (u θ Q ε : ℝ) (j : J) (Y : a.C) : Prop where
  mild : b.Mild Q ε
  dry : b.bonus j = 0
  rank : rk Y = u * b.center θ j
  le : Y ≤ a.I.left (r j (b.width j * Q))


/-- Rails for the capped tree. -/
structure Rails (C u : ℝ) : Prop where
  room : 0 ≤ C
  unit : 0 ≤ u
  rail j : Rail (r j) C u
  cross i j : Cross a.H (r i) (r j) C (b.d i j)

/-- External charge context at one center. -/
structure Charge (δ C u Q θ m V η ε : ℝ) : Prop extends
    Center b δ C Q θ, Rails b a r C u where
  warm : b.Warm η ε
  slack : 0 ≤ ε
  variance : 0 ≤ m
  mono : Monotone f
  bounds t : f t ∈ Set.Icc (-θ) (Q-θ)
  watt : Watt S.law f V

abbrev roofs (w : PosReal) : J → ℝ → a.act w :=
  fun j t => a.H.rect w (r j t)

def stone (C θ : ℝ) (w : PosReal) (j : J) (t : ℝ) : a.act w :=
  b.capstone (BTWin.pref 0 w) (roofs a r w) C θ j (f t)

def peak (C θ : ℝ) (w : PosReal) (j : J) : a.mix w :=
  a.P.pane a.origin a.Q S (b.stone a f r C θ w j)

end

variable {b : Book J} {a : Arena}
variable {f : ℝ → ℝ} {S : Score a.B} {r : J → ℝ → a.A}
variable {δ C u Q θ m V η ε : ℝ} {w : PosReal}

namespace Charge

variable (h : Charge b a f S r δ C u Q θ m V η ε)
variable (hw : ∀ j, b.d j j * C ≤ (w:ℝ))
include h hw

lemma banks : Banks (BTWin.pref 0 w) (roofs a r w) w C (u/w) b.d where
  cap := h.cap
  bank j := (h.rail j).bank a.H h.room h.unit w
  fits := hw
  cross i j := (h.cross i j).bank w

lemma stone_mono (j) : Monotone (b.stone a f r C θ w j) :=
  (h.capstone_mono (h.banks hw) j).comp h.mono

lemma reads (j) : (a.single S w).Reads (b.stone a f r C θ w j)
    (b.peak a f S r C θ w j) :=
  a.P.reads_pane a.origin _ _ S.realizes (h.stone_mono hw j)

omit hw in
lemma k₀ (w : PosReal) : 0 ≤ u / w := div_nonneg h.unit w.property.le

lemma cost : rk (⨆ j, b.peak a f S r C θ w j) ≤ u/w/2 * ∑ j, b.cost θ V j := by
  have : IsProbabilityMeasure (a.single S w).law := a.prob_room ..
  exact h.energy (R := a.single S w) (h.banks hw) (h.k₀ w) h.watt h.bounds (h.reads hw)

variable {j : J} {Y : a.C}

lemma dirty_credit (hd : Dirty b a r u θ Q ε j Y) :
    u/w * b.need θ m ε j ≤
      2 * rk (a.D.rect w Y ⊓ b.peak a f S r C θ w j) - u/w * b.cost θ V j := by
  have est := h.crude_need (V := V) (θ := θ) hd.mild h.variance j hd.dry
  refine le_trans (mul_le_mul_of_nonneg_left est (h.k₀ w)) ?_
  rw [mul_sub]
  refine sub_le_sub (h.crude_credit (R := a.single S w)
    (h.banks hw) j hd.dry (h.reads hw j) ?_ ?_) le_rfl
  · exact (a.D.rect_mono _ hd.le).trans_eq (a.wall_rect ..).symm
  · intro t ht
    change rk (_ ⊓ a.P.wall a.origin (BTWin.pref _ _ _)) = _
    apply mul_left_cancel₀ w.property.ne'
    rw [a.P.wall_pref, gate_len _ _ _ ht, hd.rank,
      ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ w.property.ne']

lemma clean_credit {Z} (hc : Clean b a f S r θ m V η j Y Z) :
    u/w * b.need θ m ε j ≤
      2 * rk (a.D.rect w Y ⊓ b.peak a f S r C θ w j) - u/w * b.cost θ V j := by
  have est : b.need θ m ε j ≤ b.clean θ m (cov f S Z) j - b.cost θ V j := by
    by_cases hz : b.bonus j = 0
    · exact h.dry_need h.slack j hz
    exact h.clean_need h.warm j (hc.heat hz)
  refine le_trans (mul_le_mul_of_nonneg_left est (h.k₀ w)) ?_
  rw [mul_sub]
  refine sub_le_sub ?_ le_rfl
  let R := a.room hc.meets w
  have : IsProbabilityMeasure R.law := a.prob_room ..
  have vs : Watt R.law (fun p => f p.1) V := h.watt.comp
    ⟨measurable_fst, (S.realizes_fst Z).law.symm⟩
  have vz : Watt R.law (fun p => f p.2) m := hc.watt.comp
    ⟨measurable_snd, (S.realizes_snd Z).law.symm⟩
  refine h.toCenter.clean_credit (R := R) (h.banks hw) j vs vz
    (fun _ => h.bounds _) (fun _ => h.bounds _) ?_ ?_ ?_
  · rw [cov, ← S.law_pairGrid]
    exact vs.product vz
  · exact a.P.reads_pane a.origin _ _ (S.realizes_fst Z) (h.stone_mono hw j)
  · exact a.reads hc.meets (hc.read.expand_grid (S.realizes_snd Z)) w

/-- External deficit bound at any sufficient width.
For independent Y the right side is twice the prism deficit on Y. -/
theorem external (Y : J → a.C)
    (hy : ∀ j, (∃ Z, Clean b a f S r θ m V η j (Y j) Z) ∨ Dirty b a r u θ Q ε j (Y j)) :
    u * ∑ j, b.need θ m ε j ≤
      2 * (w.val * ((∑ j, rk (Y j)) - rk (⨆ j, a.D.rect w (Y j)))) := by
  have e := deficit (Y := fun j => a.D.rect w (Y j)) (m := m) (ε := ε)
    (h.cost hw) fun j => by
      rcases hy j with ⟨_,hc⟩|hd
      · exact h.clean_credit hw hc
      exact h.dirty_credit hw hd
  simp only [Prism.rk_rect] at e
  rw [mul_left_comm 2]
  exact (show u * _ = w.val * (u/w * ∑ j, b.need θ m ε j) by
    rw [← mul_assoc, mul_div_cancel₀ _ w.property.ne']).trans_le
      (mul_le_mul_of_nonneg_left e w.property.le)

end Charge
end Book

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
