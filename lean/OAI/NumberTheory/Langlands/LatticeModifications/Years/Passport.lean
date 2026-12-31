module

public import OAI.NumberTheory.Langlands.LatticeModifications.GlassDuet
public import OAI.NumberTheory.Langlands.LatticeModifications.Walk
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxTent
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Call

/-!
# Passports for a release journey
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Years

set_option autoImplicit false

open FieldSetup MGL Filter Crystal Glass
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

/- A permitted rack, over an abstract filter; includes selected interior walk,
compatible with every fastest badge. Restriction to yoke factors. -/

variable {X : Role U r} {P : Reserve} {B : ℕ → ℝ}
  {T : BoxTent S} {L : Filter J}

def Path (X : Role U r) (z : Glass.Depth S Z) : Prop :=
  ∀ (k : Z) f, r.Fast U X.A k f → Function.curry z k = r.walk f

lemma path_exists (e : X.A.slots = Z) : ∃ z : Glass.Depth S Z, Path X z := by
  choose f h using fun k : Z => X.valid.flight.fastest (e.ge k.2)
  refine ⟨fun i => r.walk (f i.1) i.2, ?_⟩
  intro k g hg
  rw [hg.unique (h k)]
  rfl

lemma accepts {N : Stand r.v Z} (s : X.Stall N) (k : Z) {f} (hf : r.Fast U X.A k f) :
    (y k).Accepts (N.atSlot k).reading (r.s0.side f.col) := by
  obtain ⟨g,hg,a⟩ := s.staff.2 k
  rwa [hf.unique hg]

lemma Path.mem {z : Glass.Depth S Z} (h : Path X z) {N : Stand r.v Z} (s : X.Stall N) :
    z ∈ N.cone := by
  intro k
  obtain ⟨g,hg,a⟩ := s.staff.2 k
  rw [h k g hg]
  exact X.valid.walk hg.1 a

structure Passport (T : BoxTent S) (B : ℕ → ℝ) (P : Reserve) (L : Filter J)
    (X : Role U r) (Z : Finset ℕ) where
  plain : X.t = []
  slots : X.A.slots = Z
  accepted (k : Z) (f) : r.Fast U X.A k f →
    ‖r.s0.color f.col‖ < B k ∧ ∃ n, P f n = true
  z : Glass.Depth S Z
  path : Path X z
  R : J → ℝ
  pos (j) : 0 < R j
  N : J → Stand r.v Z
  n : J → ℕ → ℕ
  stall (j) : X.Stall (N j)
  faint (j) (k : Z) :
    ((N j).atSlot k).Faint U (n j k) (T.Ω (y k) (B k) (n j k))
  deep (k : Z) (δ : ℕ → ℝ) (h : ∀ m, 0 < δ m) :
    ∀ᶠ j in L, (δ (n j k))⁻¹ ≤ R j ∧ ‖((N j).atSlot k).base‖ ≤ δ (n j k) * R j

namespace Passport

variable (W : Passport T B P L X Z)

def restrict {Y : Role U r} {Z' : Finset ℕ} (e : Z' ⊆ Z)
    (hp : Y.t = []) (s : Y.A.slots = Z')
    (a : ∀ k ∈ Y.A.slots, X.A.atSlot k = Y.A.atSlot k)
    (s' : ∀ j, Y.Stall ((W.N j).restrict e)) :
    Passport T B P L Y Z' where
  plain := hp
  slots := s
  accepted k f hf := W.accepted ⟨k, e k.2⟩ f (by
    change r.Fast U X.A k f
    rwa [Station.Fast, a k (s.ge k.2)])
  z := proj e W.z
  path := fun k f hf => W.path ⟨k, e k.2⟩ f (by
    change r.Fast U X.A k f
    rwa [Station.Fast, a k (s.ge k.2)])
  R := W.R
  pos := W.pos
  N j := (W.N j).restrict e
  n := W.n
  stall := s'
  faint j k := W.faint j ⟨k, e k.2⟩
  deep k := W.deep ⟨k, e k.2⟩

def left (s : Yoke X Z) : Passport T B P L s.c.left s.L :=
  W.restrict s.lmem (by
    have H : ∀ t : X.d.Tape X.A, t = [] → ∀ h, Drum.west s.c.west t h = [] := by
      rintro t rfl
      exact fun _ => rfl
    exact H _ W.plain _) s.west (fun _ => s.c.cat.slotLeft s.apart)
    (fun j => s.stall_left (W.stall j))

def right (s : Yoke X Z) : Passport T B P L s.c.right s.R :=
  W.restrict s.rmem rfl s.east (fun _ => s.c.cat.symm.slotLeft s.apart.symm)
    (fun j => s.stall_right (W.stall j))

def point (j) := W.R j • W.z

lemma wing (j) : W.point j ∈ wing (W.N j).cone :=
  (W.N j).goodCone.toWing ((W.N j).goodCone.smul_mem (W.pos j) (W.path.mem (W.stall j)))

def song (j) := X.model (W.wing j)

def fee (j : J) : ℝ := X.amount (W.N j) / W.R j ^ dim S Z

lemma free (j) : 0 ≤ W.fee j :=
  div_nonneg Role.amount_nonneg (pow_nonneg (W.pos j).le _)

lemma tune (j t) :
    (W.song j).tune t = W.fee j * simplexCall W.z t := by
  have h := Lucent.call_scale W.z t (W.pos j) zero_lt_one
  rw [one_mul, one_mul, one_div, inv_pow] at h
  rw [song, Role.model, Melody.boxTune, point, h, ← mul_assoc, ← div_eq_mul_inv]
  rfl

lemma pitch (j t) :
    (W.song j).pitch t = W.fee j * simplexVol W.z t := by
  have h := Lucent.vol_scale W.z t (W.pos j) zero_lt_one
  rw [one_mul, one_div, inv_pow] at h
  rw [song, Role.model, Melody.boxPitch, point, h, ← mul_assoc, ← div_eq_mul_inv]
  rfl

lemma mul (s : Yoke X Z) (j) : W.fee j = (W.left s).fee j * (W.right s).fee j := by
  unfold fee
  rw [s.amount, dim_add s.eq s.dis, pow_add, ← div_mul_div_comm]
  rfl

lemma duo (s : Yoke X Z) (j t) :
    (W.song j).tune t = ((W.left s).song j).duo ((W.right s).song j) t :=
  s.model_tune (W.wing j) t

lemma ready (k : Z) {Q : ℕ → ℝ → ℝ → Prop}
    (h : ∀ m, ∃ δ > (0 : ℝ), ∀ᶠ R : ℝ in atTop, Q m δ R) :
    ∀ᶠ j in L, ∃ δ : ℝ, Q (W.n j k) δ (W.R j) ∧
      ‖((W.N j).atSlot k).base‖ ≤ δ * W.R j := by
  choose δ pos h using h
  choose a ha using fun m => eventually_atTop.1 (h m)
  let A m := max (a m) 1
  have hp m : 0 < A m := zero_lt_one.trans_le (le_max_right ..)

  filter_upwards [W.deep k δ pos, W.deep k (fun m => (A m)⁻¹) (fun m => inv_pos.mpr (hp m))]
    with j h₁ h₂
  have e : A (W.n j k) ≤ W.R j := by simpa using h₂.1
  exact ⟨_, ha _ _ ((le_max_left ..).trans e), h₁.2⟩

end Passport

end OAI.NumberTheory.Langlands.LatticeModifications.Years
