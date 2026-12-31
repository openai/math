module

import OAI.NumberTheory.Langlands.LatticeModifications.CrownTwilight
public import OAI.NumberTheory.Langlands.LatticeModifications.Opera.Root

/-!
# Common parameters

Move to a sufficiently high monomial root from the start;
also applies partway through a fixed tower of roots.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

namespace Opera

open FieldSetup Scope.Quake
open Supply

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p}

open Filter Polynomial

lemma sunset_exists (l : S.Scope p) (m : ℕ) : ∃ s : Sunset l, s.floor = m := by
  obtain ⟨t,h,j⟩ := NormedField.exists_norm_lt l.field.K (show (0:ℝ) < 1 by norm_num)
  exact ⟨⟨⟨t,j.le⟩, norm_pos_iff.mp h, j, m⟩,rfl⟩

lemma root_exists (s : Sunset l) (n : ℕ+) (m : ℕ) (h : m ≤ s.floor) :
    ∃ v : Sunset l, v.floor = m ∧ Root s v n := by
  obtain ⟨t,e⟩ := IsAlgClosed.exists_pow_nat_eq s.t.val n.pos
  have sm : ‖t‖ < 1 := by
    by_contra! hn
    have a : ‖t‖ ^ n.val < 1 := by rw [← norm_pow, e]; exact s.small
    exact a.not_ge (one_le_pow₀ hn)
  let b : unitBall l.field.K := ⟨t,sm.le⟩
  have f : s.t = b ^ n.val := Subtype.ext e.symm
  have nz : b ≠ 0 := fun eq => s.nonzero (by rw [f, eq, zero_pow n.pos.ne'])
  exact ⟨⟨b,nz,sm,m⟩, rfl, f,h⟩

lemma eventual_window (s : Sunset l) {q : l.Quake} (a : q.Standard) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : Sunset l), s.t = v.t ^ n →
      (Cue.Window v q).Nonempty := by
  have e : ∀ᶠ n : ℕ in atTop, ∀ i (v : Sunset l), s.t = v.t ^ n →
      (Pin.pale l).Fits v (q.tag i) := by
    rw [eventually_all]
    intro i
    obtain ⟨x,hx,eq⟩ := a i
    have g : ∀ᶠ n : ℕ in atTop, ‖x‖ ^ n < ‖s.t‖ :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hx).eventually
        (gt_mem_nhds (norm_pos_iff.mpr s.nonzero))
    filter_upwards [g,eventually_gt_atTop 0] with n le hn v root
    rw [Pin.fits_pale, eq]
    rw [root,norm_pow] at le
    exact ⟨x,rfl, le_of_pow_le_pow_left₀ hn.ne' (norm_nonneg _) le.le⟩
  filter_upwards [e] with n le v root
  rw [Cue.window_nonempty,Cue.fits_iff]
  exact fun i => le i v root

lemma eventual_windows (s : Sunset l) {I : Type} [Finite I] (q : I → l.Quake)
    (a : ∀ i, (q i).Standard) :
    ∀ᶠ n : ℕ in atTop, ∀ i (v : Sunset l), s.t = v.t ^ n →
      (Cue.Window v (q i)).Nonempty :=
  eventually_all.mpr fun i => eventual_window s (a i)

/-- Actual exchanged tag, with zero or a positive power of the parameter. -/
def Beam (s : Sunset l) (z : StringTag p) (x : unitBall l.field.K) : Prop :=
  z.α = p - WittVector.teichmuller p x ∧ (x = 0 ∨ ∃ n : ℕ+, x = s.t ^ n.val)

variable {s : Sunset l} {q : l.Quake} {b : q.shape.Pivot} {x y : unitBall l.field.K}

lemma evalAt_pow {G : Ground} (K : FieldOver G) (t : unitBall K.K) (n : ℕ) :
    K.evalAt t (X ^ n) = t ^ n :=
  (map_pow ..).trans (by rw [evalAt_X])

lemma Beam.taggable {z} (a : Beam s z x) : s.Taggable z := by
  rcases a with ⟨eq,rfl|⟨n,rfl⟩⟩
  · exact ⟨0, by rw [eval_zero], by rw [map_zero, eq]⟩
  · refine ⟨X ^ n.val, ?_, by rw [evalAt_pow, eq]⟩
    rw [eval_pow,eval_X,zero_pow n.pos.ne']

lemma illuminates (a : Beam s (q.tag (.inl b.x)) x)
    (d : Beam s (q.tag (.inl b.y)) y) (ne : ‖x‖ ≠ ‖y‖) :
    Cue.Illuminates s q b := by
  refine ⟨a.taggable, d.taggable, Or.inr ⟨_,_,b.adjacent,?_⟩⟩
  have f : (q.tag (.inl b.x)).α.coeff 0 = -x := by
    rw [a.1]; exact l.field.coeff0_adjust x
  have g : (q.tag (.inl b.y)).α.coeff 0 = -y := by
    rw [d.1]; exact l.field.coeff0_adjust y
  rwa [f,g,norm_neg,norm_neg]

end Opera
end OAI.NumberTheory.Langlands.LatticeModifications
