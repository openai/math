/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.Bank
public import OAI.NumberTheory.RankCircuits.Harp.PatternDrift
public import OAI.NumberTheory.RankCircuits.Harp.Ladder
public import OAI.NumberTheory.RankCircuits.Harp.Cable

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Cache

open NSA Growth ScaleSeq EC Igneous

variable {E : Env} {I C : Obj.{0}} {D : ℕˢ}
open Pattern

@[internal] def Slots (E : Env) (I : Obj.{0}) (D : ℕˢ) : Obj :=
  ★[ℓ := radix E, N := depthN E](Spectral.Bank.Slots I ℓ N D)

@[internal] def weight : Weight (Slots E I D) :=
  ★[B := tiltEnd](Spectral.Bank.weight B)

@[internal] def limit (D : ℕˢ) : ℕˢ :=
  ★[B := tiltEnd](Spectral.Bank.limit B D)

@[internal] def reserve (p : Weight I) (s : I ⟶ᵢ Rod E) (D : ℕˢ) :
    Book E (Slots E I D) :=
  ★[J := job E, ℓ := radix E, N := depthN E, B := tiltEnd](
    Spectral.Bank.reserve J ℓ N B D p s)

@[internal] def last (s : Rod E) (p : ℕˢ) : Line E :=
  ★[J := job E, ℓ := radix E](Spectral.Bank.last J ℓ p s)

theorem last_eq (s : Rod E) (p : ℕˢ) :
    last s p = probeLine (up s p) (basicPick E (std false)) := by
  standardize; simp [Spectral.Bank.last]; rfl

theorem reserve_cases (p : Weight I) (s : I ⟶ᵢ Rod E)
    (i : Slots E I D) :
    (weight i = 0 ∧ ∃ a j b, j ≤ p a ∧
      reserve p s D i = probeLine (up (s a) j) (basicPick E b)) ∨
    (D ≠ 0 ∧ ∃ a b, weight i = checkPower b ∧
      reserve p s D i = tiltLine (s a) ^ checkPower b) := by
  standardize
  rcases i with ⟨a,b|⟨j,k⟩⟩ | ⟨a,j⟩
  · refine .inl ⟨rfl,a,0,b,Nat.zero_le _,?_⟩
    simp; rfl
  · refine .inl ⟨rfl,a,min j.val (p a),false,min_le_right ..,?_⟩
    change Spectral.Bank.last _ _ _ (s a) = _
    simp [Spectral.Bank.last]; rfl
  · exact .inr ⟨(Fin.pos j).ne',a,⟨min j.val _,Nat.lt_succ_of_le (min_le_right ..)⟩,
      rfl,rfl⟩

/-- Choose number of dew bits. Need both degrees to fit. -/
lemma capacity {m n : ℕˢ}
    (mild : gS.Mod (m / tiltBudget)) (mild' : gS.Mod (n / tiltBudget)) :
    ∃ D : ℕˢ, gS.Mod D ∧ m ≤ limit D ∧ n ≤ limit D := by
  let a := hnceil ((m+n : ℝˢ) / 2 ^ tiltEnd)
  have ceil : m + (n:ℝˢ) ≤ a * 2 ^ tiltEnd ∧
      (a:ℝˢ) ≤ (m + (n:ℝˢ)) / 2 ^ tiltEnd + 1 := by
    unfold a
    standardize
    exact ⟨(div_le_iff₀ (by positivity)).mp (Nat.le_ceil _),
      (Nat.ceil_lt_add_one (by positivity)).le⟩
  refine ⟨tiltEnd + a, ?_, ?_⟩
  · have : (tiltEnd + a : ℕˢ) ≤ tiltLen + a ∧
        (((tiltEnd+a : ℕˢ) : ℝˢ) ≤ tiltLen + (a:ℝˢ)) := by
      unfold tiltLen
      standardize
      constructor
      · omega
      · push_cast; linarith
    trop [tiltEnd_bounds, tiltLen_bound]
  · have l : m+n ≤ a * 2 ^ tiltEnd := by
      generalize a = b at *
      standardize with ceil
      exact_mod_cast ceil.1
    generalize a = b at *
    standardize with l
    have := l.trans (Spectral.Bank.limit_high ..)
    omega

theorem slots_small [s : gS.Small I] (m : gS.Mod D) : gS.Small (Slots E I D) := by
  have h := s.finite
  constructor
  · standardize with h
    unfold Spectral.Bank.Slots Spectral.Bank.Shelves Spectral.Bank.Flat
    infer_instance
  · rw [show ((hcard (Slots E I D) : ℝˢ)) =
        (hcard I : ℝˢ) * (2 + depthN E * (primeBase E)^2) + hcard I * (D:ℝˢ) by
      standardize with h
      let := Fintype.ofFinite I
      simp [Spectral.Bank.Slots, Spectral.Bank.Shelves, Spectral.Bank.Flat,
        Nat.card_eq_fintype_card]]
    trop [s.mod]

@[internal] def peaks (E : Env) (q : I ⟶ᵢ ℝˢ) : Weight I :=
  opack fun i => peak E (q i) 0

lemma peaks_at (E : Env) (q : I ⟶ᵢ ℝˢ) (i) :
    peaks E q i = peak E (q i) 0 := by standardize; rfl

lemma peaks_le (E : Env) (q : I ⟶ᵢ ℝˢ) (i) :
    peaks E q i ≤ depthN E := by rw [peaks_at]; exact peak_le ..

abbrev pages (c : ToneSpace E ⟶ᵢ C) {H : Obj.{0}} (h : Book E H)
    (p : Weight I) (s : I ⟶ᵢ Rod E) (D m : ℕˢ) :=
  score c h (reserve p s D) (permit weight m)

/-- Two-axis pages. Index `true` for first axis. -/
theorem claim {c : ToneSpace E ⟶ᵢ C} (p : Weight (fixed Bool))
    (s : fixed Bool ⟶ᵢ Rod E)
    {u : Line E} {d e m n k l : ℕˢ}
    (draw : Voucher c (s (std true)) (s (std false)) d e m n u)
    (hp : ∀ i, p i ≤ depthN E)
    (ld : d ≤ (k+1)*(2 * octave E (p (std true)) ^ 2))
    (le : e ≤ (l+1)*(2 * octave E (p (std false)) ^ 2))
    (lm : m ≤ limit D) (ln : n ≤ limit D) :
    let line (b) := last (s (std b)) (p (std b))
    let h := cable (line true) (line false) k l
    Buys (oneBook u) (pages c h p s D m) (pages c h p s D n) := by
  have pos : 0 < primeBase E := by trop
  dsimp only [pages]
  standardize with draw hp ld le lm ln pos
  exact Spectral.Bank.redeem p s draw (by exact_mod_cast pos) hp ld le lm ln

end OAI.NumberTheory.RankCircuits.Harp.Cache
