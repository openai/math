/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Cache
public import OAI.NumberTheory.RankCircuits.Harp.Buffered
public import OAI.NumberTheory.RankCircuits.Harp.Mouthpiece

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Arena Harp Harp.Pattern Harp.Cache ScaleSeq
set_option synthInstance.maxSize 4096
variable {z : Archive} [z.Ukulele]
  {I : NSA.Obj.{0}} {D : ℕˢ} {X : z.Z.Pt}

lemma bool_two (b : fixed Bool) : b = std false ∨ b = std true := by
  standardize; cases b <;> simp

theorem cache_tuned [sm : gS.Small I] (size : gS.Mod D)
    (q : I ⟶ᵢ ℝˢ) (s : I ⟶ᵢ Rod z.E)
    (pay : ∀ i, z.PaidTap X (s i) (q i))
    (dew : D ≠ 0 → ∀ i, gS.Tiny (z.leash (s i) X).val) :
    z.Buffered X (reserve (peaks z.E q) s D) weight := by
  refine ⟨slots_small size, ?_, ?_, ?_⟩
  · intro i
    rcases reserve_cases (peaks z.E q) s i with ⟨_,a,j,b,_,h⟩ | ⟨_,a,b,_,h⟩ <;> rw [h]
    · exact (basic_blue _ _).vivid _
    · exact (Vivid.tilt _).pow (mod_checkPower b)
  · intro i
    rcases reserve_cases (peaks z.E q) s i with ⟨e,_⟩ | ⟨_,a,b,e,_⟩ <;> rw [e]
    · trop [show ((0:ℕˢ):ℝˢ) = 0 by standardize; simp]
    · trop [checkPower_bound b]
  intro i
  rcases reserve_cases (peaks z.E q) s i with
    ⟨e,a,j,b,le,h⟩ | ⟨d,a,b,e,h⟩ <;> rw [e,h]
  · rw [show ((0:ℕˢ):ℝˢ) = 0 by standardize; simp,zero_div,Scale.res_zero,Pt.shift_zero]
    rw [peaks_at] at le
    have cheap (c) : gS.Tiny (z.bite (up (s a) j) c X).val := by
      have bnd := (pay a).bite_mod c (le.trans (peak_le ..))
        (emit_prefix (pay a).fine.1 le (emit_peak ..))
      trop [bnd,(pay a).fine.total]
    rcases bool_two b with rfl|rfl
    · exact cheap false
    · exact cheap true
  · rw [← clickAt, ← note_tilt_noise]
    rtrop [dew d a, (z.part_leash (s a) b).le X]

lemma last_vivid {E : EC.Env} (s : Rod E) (p) : Vivid (last s p) := by
  rw [last_eq]
  exact (basic_blue _ _).vivid _

private lemma floor_budget (E : EC.Env) (d p : ℕˢ) {q : ℝˢ} (pos : 0 < q) :
    ∃ k : ℕˢ, d ≤ (k+1) * (2 * octave E p ^ 2) ∧
      k * ((2:ℝˢ) * octaveRate E q p) ≤ d * q := by
  have pp := octave_pos E p
  unfold octaveRate
  generalize octave E p = c at *
  standardize with pos pp
  have : 0 < 2 * c ^ 2 := by norm_cast at pp; positivity
  refine ⟨d / (2*c^2), ((Nat.div_lt_iff_lt_mul this).mp (by omega)).le, ?_⟩
  norm_num
  rw [mul_left_comm 2 q, mul_comm q, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self d (2*c^2)) pos.le

private lemma bulk_bill {k y c : ℝˢ} {u : topS.R} (pos : 0 < y)
    (mk : topS.Mod k) (my : topS.Mod y⁻¹) (mc : topS.Mod c)
    (price : k * y ≤ c) (nn : 0 ≤ u) :
    k * u.val ≤ₐ[gS.v] c * (topS.res y⁻¹ * u).val := by
  have le : k ≤ c * y⁻¹ := by rwa [← div_eq_mul_inv,le_div_iff₀ pos]
  have g : topS.res k * u ≤ topS.res c * (topS.res y⁻¹ * u) := by
    rw [← mul_assoc, ← Scale.res_mul mc my]
    exact mul_le_mul_of_nonneg_right (by rtrop) nn
  xrtrop

/-- Number `k` of extra copies needed of the high variable
for coverage through degree `d`, and cost bound for them at
`X` (paying per degree). -/
theorem PaidTap.bulk {s : Rod z.E} {q : ℝˢ}
    (t : z.PaidTap X s q) {d : ℕˢ} (dm : gS.Mod (d * q)) {p}
    (peak_eq : p = peak z.E q 0) :
    ∃ k : ℕˢ, topS.Mod k ∧ d ≤ (k+1) * (2 * octave z.E p ^ 2) ∧
      k * (z.noise (last s p) X X).val ≤ₐ[gS.v] d*q*z.toot X s q := by
  subst p
  obtain ⟨k,reach,cost⟩ := floor_budget z.E d (peak z.E q 0) t.fine.1
  have lit := literal_peak z.E t.fine.floor 0
  refine ⟨k,by trop,reach,?_⟩
  rw [last_eq, toot,bite_price _ _ _ _ lit,bite]
  exact bulk_bill (by trop) (by trop) (by trop) (by trop) cost (by rtrop)

private lemma doublet (x y : I) :
    ∃ f : fixed Bool ⟶ᵢ I, x = f (std true) ∧ y = f (std false) := by
  standardize; exact ⟨fun b => if b then x else y,rfl,rfl⟩

variable (z)

theorem cache_erosion : z.SharpErosion := by
  intro C c X s t q r d e m n u mild fits t₁ t₂ fees draw vivid md me mm mn
  obtain ⟨S,rfl,rfl⟩ := doublet s t
  obtain ⟨Q,rfl,rfl⟩ := doublet q r
  have pay (i) : z.PaidTap X (S i) (Q i) := by
    rcases bool_two i with rfl|rfl
    · exact t₂
    · exact t₁
  obtain ⟨D,size,lm,ln,dew⟩ : ∃ D : ℕˢ, gS.Mod D ∧ m ≤ limit D ∧ n ≤ limit D ∧
      (D ≠ 0 → ∀ i, gS.Tiny (z.leash (S i) X).val) := by
    rcases fees with ⟨rfl,rfl⟩ | ⟨a,b⟩
    · have le : (0 : ℕˢ) ≤ limit 0 := by standardize; omega
      exact ⟨0,by trop [show ((0:ℕˢ):ℝˢ) = 0 by standardize; simp],
        le,le,fun ne => absurd rfl ne⟩
    obtain ⟨D,size,lm,ln⟩ := capacity (m:=m) (by trop) mn
    refine ⟨D,size,lm,ln,fun _ i => ?_⟩
    rcases bool_two i with rfl|rfl
    · exact b
    · exact a
  obtain ⟨k,mk,dk,cost⟩ := t₁.bulk md (peaks_at z.E Q (std true))
  obtain ⟨l,ml,el,cost'⟩ := t₂.bulk me (peaks_at z.E Q (std false))
  have budget := claim _ S draw (peaks_le z.E Q) dk el lm ln
  have offset : (topS.res ((n - (m : ℝˢ)) / tiltBudget)).val =ₐ[gS.v] n / tiltBudget := by
    rw [sub_div]; rtrop
  have fare := (cache_tuned size Q S pay dew).fare mild fits
    (last_vivid _ _) (last_vivid _ _) vivid.soft mk ml budget (by trop) mn offset
  trop only [fare,cost,cost',mm,t₂.price,me,t₂.fine]

end OAI.NumberTheory.RankCircuits.Archive
