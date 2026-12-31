module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.Overtones
import OAI.NumberTheory.Langlands.Witt.FrameZPow
import OAI.NumberTheory.Langlands.Fr.FramedBasic

/-! Contact stability of ledger trajectories. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger
open Tori Fr

variable {p : Nat.Primes}
local notation "U" => (FrameC p)ˣ

/-- Same up to integral unit through Fr-depth D. -/
def chord (D : ℝ) (x y : U) : Prop :=
  IsInt D (y⁻¹ * x).val ∧ IsInt D (x⁻¹ * y).val

variable {d e : ℝ}

namespace chord

@[refl]
lemma refl (x : U) : chord d x x := by simp [chord]

@[symm]
lemma symm {x y : U} (h : chord d x y) : chord d y x := ⟨h.2, h.1⟩

lemma mul {x y x' y' : U} (h : chord d x y) (h' : chord d x' y') :
    chord d (x*x') (y*y') := by
  rw [chord, mul_inv, mul_inv, mul_mul_mul_comm, mul_mul_mul_comm x⁻¹ x'⁻¹]
  exact ⟨h.1.mul h'.1, h.2.mul h'.2⟩

lemma inv {x y : U} (h : chord d x y) : chord d x⁻¹ y⁻¹ := by
  rw [chord, inv_inv, inv_inv, mul_comm y, mul_comm x]
  exact h.symm

lemma mono {x y : U} (h : chord d x y) (he : e ≤ d) : chord e x y :=
  ⟨h.1.mono he, h.2.mono he⟩

lemma trans {x y z : U} (h : chord d x y) (k : chord d y z) : chord d x z := by
  have h₀ : chord d (y⁻¹*(x*y)) (y⁻¹*(y*z)) := (refl _).mul (h.mul k)
  rwa [mul_comm x, inv_mul_cancel_left, inv_mul_cancel_left] at h₀

lemma of_trim {x y : U}
    (h : trim (d / Digit.logP p) x = trim (d / Digit.logP p) y) :
    chord d x y := by
  have aux (u v : U) (hh : trim (d / Digit.logP p) u = trim (d / Digit.logP p) v) :
      IsInt d (v⁻¹ * u).val := by
    have hh' : trim (d / Digit.logP p) (v⁻¹ * u) = trim (d / Digit.logP p) 1 := by
      rw [map_mul, map_inv, hh, inv_mul_cancel, map_one]
    exact ⟨1, by rw [map_one]; exact trim_iff.mp hh'⟩
  exact ⟨aux _ _ h, aux _ _ h.symm⟩

lemma of_unit {x y : U} (u : (AinfC p)ˣ)
    (h : x.val - y.val * algebraMap _ _ u.val ∈ ideal p d) :
    chord d x y := by
  let v := Units.map (algebraMap (AinfC p) (FrameC p)).toMonoidHom u
  have h₀ : chord d x (y*v) := of_trim (trim_iff.mpr h)
  apply h₀.trans
  rw [chord, inv_mul_cancel_left, mul_inv_rev, inv_mul_cancel_right]
  exact ⟨isInt_algebraMap _, isInt_algebraMap _⟩

lemma ff (k : ℤ) {x y : U} (h : chord d x y) :
    chord ((p.val : ℝ) ^ k * d) ((FF ^ k) x) ((FF ^ k) y) := by
  have aux {z : U} (hz : IsInt d z.val) :
      IsInt ((p.val : ℝ) ^ k * d) ((FF ^ k) z).val := by
    obtain ⟨a,ha⟩ := hz
    refine ⟨(Witt.frob ^ k) a, ?_⟩
    rw [FF_ft]
    change (Witt.Frame.frob ^ k) z.val - _ ∈ _
    rw [← Witt.Frame.frob_zpow_algebraMap, ←map_sub, ideal, mul_div_assoc,
      Witt.Frame.frob_zpow_mem_ideal]
    exact ha
  rw [chord, ←map_inv, ←map_mul, ←map_inv, ←map_mul]
  exact ⟨aux h.1, aux h.2⟩

end chord

def duet (p : Nat.Primes) (d : ℝ) : Subgroup (Bool → (FrameC p)ˣ) where
  carrier := {x | chord d (x false) (x true)}
  one_mem' := chord.refl _
  mul_mem' := chord.mul
  inv_mem' := chord.inv

lemma duet_sustains : Sustains (duet p d) where
  fixed _ := chord.refl _
  closed x h := by
    obtain ⟨y,hy,he⟩ := h (d / Digit.logP p)
    exact (chord.of_trim (he false)).trans (chord.trans hy <| chord.of_trim (he true).symm)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

def Soft (z : S.Leg → U) : Prop := ∃ e > 0, ∀ i, pale e (z i)

lemma Soft.clean {z : S.Leg → U} (h : Soft z) : Clean z := by
  obtain ⟨_,he,hp⟩ := h
  exact fun i => pale.red he (hp i)

lemma duet_notes {z : Bool → S.Leg → U} {b : ℤ}
    (hz : ∀ s, Soft (z s)) (hd : 0 ≤ d)
    (hc : ∀ i, chord d (z false i) (z true i))
    (he : e ≤ (p.val : ℝ) ^ b * d) :
    Notes (duet p e) b z where
  pale := by
    obtain ⟨r,hr,hp⟩ := hz false
    obtain ⟨s,hs,hq⟩ := hz true
    refine ⟨min r s, lt_min hr hs, ?_⟩
    rintro (_|_) i
    · exact trim_antitone (min_le_left ..) (hp i)
    · exact trim_antitone (min_le_right ..) (hq i)
  high i k hk := by
    have hp : 1 ≤ (p.val : ℝ) := by exact_mod_cast p.property.one_lt.le
    exact ((hc i).ff k).mono (he.trans
      (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ hp hk) hd))

variable {l : S.Scope p} {J : Type} {L : S.Ledger J} (T : l.Stop J)
variable {B : Finset Nat.Primes} {P : PlaceTower}
variable [DiagLaw] [DiagApprox]

theorem track_contact (hp : S.Pristine p)
    (X : P.Lens S.split l.v) (hl : l.τ = P.cast S.split l.v)
    (hok : L.OK B) (ht : Tuned p) (a a' : S.Dial) (j : ℝ) :
    ∃ C > 0, ∀ z z' : S.Leg → U, Soft z → Soft z' → ∀ D : ℝ, 0 ≤ D →
      (∀ i, chord (C * D) (z i) (z' i)) →
      SubTo D ((L.track T a a' z).shift j).M ((L.track T a a' z').shift j).M := by
  obtain ⟨b,hb⟩ := bass_below p a' j
  have hb0 : 0 < (p.val : ℝ) ^ b := zpow_pos (by exact_mod_cast p.property.pos) _
  refine ⟨Real.exp (Digit.logP p) / (p.val : ℝ) ^ b, by positivity, ?_⟩
  intro z z' hz hz' D hD hc u hu
  simp only [Traj.shift, track]
  apply SubAt.left
  rw [SubAt, ←map_inv, ←map_mul]
  apply Scope.stripes_int X hl hp
  have h : Notes (duet p (D * Real.exp (-u))) b (cond · z' z) := by
    apply duet_notes _ _ hc
    · rw [←mul_assoc, mul_div_cancel₀ _ hb0.ne', mul_comm _ D]
      gcongr
      exact neg_le.mpr hu.1.le
    · rintro (_|_)
      · exact hz
      · exact hz'
    · positivity
  intro i
  exact (tone_heard duet_sustains T h ht hok
    (hb (u+j) (by simpa using hu.2)) i).1

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger
