module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationSeparation
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TemperedBases
public import OAI.NumberTheory.Transcendence.Schanuel.Register.RoundingLaws
import OAI.NumberTheory.Transcendence.CurvePeriods.Key

/-!
# Tempered frames and conjugate flags

 Including using MovingFlags.germConj. Compare Groups.RSys.twistSub_map over ℂ.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

variable {Ω I : Type} {u : Ultrafilter Ω} {N : ℕ} {K : LogScale u}
variable {F G : Tape (UltraGerm u ℂ) I}

lemma reflect_fuse [Finite I] {F G : Ω → Tape ℂ I}
    (h : ∀ᶠ ω in u, ∀ p x, x ∈ F ω p ↔ star x ∈ G ω p) :
    Reflect (fuse u F) (fuse u G) := by
  intro p v
  obtain ⟨v,rfl⟩ := fuseVec_surjective u v
  change _ ↔ fuseVec u (fun ω => star (v ω)) ∈ _
  unfold fuse
  rw [fuseVec_mem, fuseVec_mem]
  exact eventually_congr (h.mono fun ω e => e p _)

variable [Fintype I] [DecidableEq I]
variable {g h : Matrix I I (UltraGerm u ℂ)} {d : I → ℤ}

lemma Shows.reflect (a : Shows F d g) (r : Reflect F G) : Shows G d (g.map (germConj u)) := by
  have b : Shows (FlagInterpolation.push (g.map (germConj u)) (std d)) d (g.map (germConj u)) :=
    ⟨a.unit.map (germConj u).mapMatrix, rfl⟩
  refine ⟨b.unit, ?_⟩
  change ∀ p x, x ∈ F p ↔ germConj u ∘ x ∈ G p at r
  ext p v
  obtain ⟨w,rfl⟩ : ∃ w, germConj u ∘ w = v :=
    ⟨germConj u ∘ v, funext fun _ => germConj_involutive _⟩
  rw [← r, a.mem,b.mem,← CurvePeriods.map_matrix_inv]
  simp only [← RingHom.map_mulVec, map_eq_zero]

lemma Clear.bar (c : Clear K g) : Clear K (g.map (germConj u)) :=
  ⟨c.unit.map (germConj u).mapMatrix, c.small.germConj, by
    rw [← CurvePeriods.map_matrix_inv]; exact c.rev.germConj⟩

lemma Clear.one : Clear K (1 : Matrix I I _) :=
  ⟨isUnit_one, .sub_one, by rw [inv_one]; exact .sub_one⟩

lemma Clear.mul (a : Clear K g) (b : Clear K h) : Clear K (g * h) :=
  ⟨a.unit.mul b.unit, a.small.mul b.small, by rw [Matrix.mul_inv_rev]; exact b.rev.mul a.rev⟩

lemma Clear.inv (a : Clear K g) : Clear K g⁻¹ :=
  ⟨isUnit_iff_exists_inv.mpr ⟨_,matL a.unit⟩, a.rev,
    by rw [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp a.unit)]; exact a.small⟩

lemma Fits.clear (hf : Fits N F) (K : LogScale u) : ∃ d A, Shows F d A ∧ Clear K A :=
  let ⟨d,A,a,l,r⟩ := hf.temper K.log
  ⟨d,A,a,a.unit,l,r⟩

lemma Clear.of_bounded {g : Ω → Matrix I I ℂ} (hg : ∀ᶠ ω in u, IsUnit (g ω))
    (C : ℝ) (h : ∀ᶠ ω in u, ∀ i j, ‖g ω i j‖ ≤ C ∧ ‖(g ω)⁻¹ i j‖ ≤ C) :
    Clear K (matrixGerm u g) :=
  ⟨isUnit_flicker.mpr hg, fun i j => K.log.sub_of_bounded C (h.mono fun ω e => (e i j).1), by
    rw [← flicker_inv]; exact fun i j => K.log.sub_of_bounded C (h.mono fun ω e => (e i j).2)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
