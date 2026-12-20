module
public import OAI.NumberTheory.RankCircuits.LT.Whit.Act
public import OAI.NumberTheory.RankCircuits.LT.Whit.Bessel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

namespace Verse

def zen : Spot ℚ none := default

def crown : GL2 ℝ →* GL2 (Ade ℚ) :=
  zen.place.postG.comp (GL2.map (algebraMap ℝ zen.F))

def crest : ℝˣ →* (Ade ℚ)ˣ :=
  zen.place.postU.comp (Units.map (algebraMap ℝ zen.F))

abbrev liftU : ℚˣ →* ℝˣ := Units.map (Rat.castHom ℝ)

lemma crown_diagA (u) : crown (diagA u) = diagA (crest u) := by simp [crown, crest]

lemma arch_unique {w : Place ℚ} (e : w.row = none) : w = zen.place := by
  rcases w with ⟨_, v⟩; cases e
  exact congrArg Spot.place (Subsingleton.elim v zen)

lemma crown_root (x) : Rooted (sky ℚ) (crown x) := by
  intro w hw
  exact Place.readG_postG_of_ne (show w ≠ zen.place by rintro rfl; exact hw rfl) _

lemma real_alg (x : ℝ) : (zen.real zen.deg_rat).symm x = algebraMap ℝ _ x := by
  rw [Spot.real_def]; exact Spot.ground_symm ..

lemma alg_real (x) : algebraMap ℝ _ (zen.real zen.deg_rat x) = x := by
  rw [← real_alg, RingEquiv.symm_apply_apply]

lemma crown_full {g} (h : Rooted (sky ℚ) g) : ∃ x, crown x = g := by
  let y := zen.place.readG g
  refine ⟨GL2.map (zen.real zen.deg_rat).toRingHom y, Ade.ext_readG fun w => ?_⟩
  by_cases hw : w ∈ sky ℚ
  · rw [arch_unique hw, crown, MonoidHom.comp_apply, Place.readG_postG]
    apply GL2.ext <;> exact alg_real _
  · exact (crown_root _ w hw).trans (h w hw).symm

@[fun_prop] lemma continuous_crown : Continuous crown :=
  zen.place.continuous_postG.comp (GL2.continuous_map (continuous_algebraMap ℝ _))

def staff : ℚˣ →* (Ade ℚ)ˣ := Ade.diagU / crest.comp liftU

lemma split (a : ℚˣ) : Ade.diagU a = staff a * crest (liftU a) := by simp [staff]

lemma crest_zen (u) :
    (zen.place.readU (crest u)).val = algebraMap ℝ zen.F u.val := by
  simp [crest]

lemma staff_zen (a) : zen.place.readU (staff a) = 1 := by
  simp [staff, crest, liftU, div_eq_one]
  ext; simp

lemma not_zen {p} (v : Spot ℚ (some p)) : v.place ≠ zen.place :=
  fun h => by cases congrArg Place.row h

lemma staff_fin {p : Primes} (v : Spot ℚ (some p)) (a) :
    (v.place.readU (staff a)).val = (a.val : v.F) := by
  simp [staff, crest, Place.read_post_of_ne (not_zen v)]

def chime (x : ℝ) := zen.place.send (algebraMap ℝ _ x)

lemma chime_full (y : B ℚ none) : ∃ x, Ade.send none y = chime x := by
  refine ⟨zen.real zen.deg_rat (zen.read y), ?_⟩
  rw [chime, alg_real, Place.send_def]
  congr 1
  refine B.ext_spot (fun v => ?_)
  rw [Subsingleton.elim v zen]
  exact (zen.read_send _).symm

lemma crown_upper (x) : crown (upper x) = upper (chime x) := by simp [crown, chime]

lemma mode_chime (x) (n : ℕ) :
    VoiceScale.mode (K := ℚ) n (chime x) =
      Complex.exp (2*Real.pi*Complex.I*n*x) := by
  rw [VoiceScale.mode, chime, map_natCast, ← nsmul_eq_mul, ← map_nsmul, ← map_nsmul,
    Place.ψ_send]
  have := zen.ψ_scalar (n • x)
  rw [zen.deg_rat, Nat.cast_one, one_mul, Ground.ψ_none] at this
  refine this.trans ?_
  push_cast
  ring_nf

def note (f : GL2 (Ade ℚ) → ℂ) (a : ℚˣ) (g) :=
  voice f (diagA (staff a) * crown g)

lemma note_coeff {f : GL2 (Ade ℚ) → ℂ} (hf : Continuous f) (rf : LyricRoot f) (a) (g) :
    note f a (diagA (liftU a) * g) =
      VoiceScale.coeff a.val (fun y => f (upper y * crown g)) := by
  rw [← VoiceScale.diagonal hf rf, note, split, map_mul, map_mul, crown_diagA, mul_assoc]

lemma note_one (f) (g) : note f 1 g = voice f (crown g) := by simp [note]

lemma staff_crown (a : ℚˣ) (g) : Commute (diagA (staff a)) (crown g) := by
  apply Rooted.commute (S := (sky ℚ)ᶜ) _ (crown_root _) disjoint_compl_left
  intro w hw
  rw [arch_unique (Classical.byContradiction hw), map_diagA]
  change diagA (zen.place.readU (staff a)) = 1
  rw [staff_zen, map_one]
