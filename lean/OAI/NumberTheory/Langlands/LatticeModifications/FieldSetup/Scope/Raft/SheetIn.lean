module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft.Yacht

/-!
# Tightening all depths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft

open Wall Gale _root_.OAI.NumberTheory.Langlands.Witt Escape
open Rig (WI WR dep iDep Band voice)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} (a : l.Raft) (z : S.Timbre p) (b : l.Turn)

open scoped AtSea

local notation "Sea" => l.field.osc

open Tags.String
open Gauge (Beat)

variable {a z} {x : a.String z}
  {k : l.Tack} {G : Rows l l.field.osc.WB} {u : a.Jibs l.field.osc.WB} {s d : ℝ}

private lemma cuff_one : ∀ r, cuff Sea k 1 r = 1 := by simp [cuff]

private lemma pilot_one (a : l.Raft) : ∀ r, a.pilot Sea k 1 r = 1 := by simp [pilot]

private lemma at_rest (pos : 0 < d) (hx : Synch d (a.root z) x)
    (le : s ≤ d) (k : l.Tack) :
    ∃ G u, a.Echo k 1 G u s x ∧ (∀ r, Beat 1 (G r) d) ∧
      ∀ i j, ‖u i j‖ ≤ Real.exp (-d) := by
  have tide : Tide (fun _ : l.Tack => d) :=
    ⟨fun _ => pos, fun _ => le_mul_of_one_le_left pos.le
      (one_le_pow₀ (by exact_mod_cast p.prop.pos))⟩
  obtain ⟨G, u, J, spin, pairs, lines, seam, small, -⟩ :=
    a.onboard (a.box_uniform.mpr hx) tide pos k
  exact ⟨G, u, ⟨J, spin, fun r => by rw [pilot_one]; exact (lines r).mono le, pairs⟩,
    seam, small⟩

private lemma haul
    (pos : 0 < s) (le : s ≤ d)
    (echo : a.Echo k 1 G u s x) (seams : ∀ r, Beat 1 (G r) d)
    (aux : ∀ i j, ‖u i j‖ ≤ Real.exp (-d)) :
    Synch d (a.root z) x := by
  let I : Rows l (Sea).MF := fun _ => 1
  have dpos := pos.trans_le le
  have signal (r) : Beat (I r) (a.spun z Sea G I r) d := by
    have h := (seams r).map MF.ofWB (fun _ => (MF.norm_ofWB _).le)
    let w := a.oak z Sea r (a.lo r)
    simp only [spent, inwind, I, map_one, one_mul]
    simpa only [w, map_one, mul_one, mul_inv_cancel] using
      (h.mul_left (a.oak_clean z Sea r (a.lo r)).pole dpos.le (by simp)).mul_right w⁻¹
  obtain ⟨J, spin, full⟩ := spin_solve dpos signal
  obtain ⟨J', spin', near, pair⟩ := echo
  cases spin.rigid spin' pos fun r =>
    ((full r).mono le).symm.trans (by simpa only [pilot_one, I] using near r)
  apply a.box_uniform.mp
  constructor
  · intro r v on
    refine Coset.beat_close (Coset.toMer_mk _).symm (pair.lines r v on).symm ?_
    rw [← oak_field]
    simpa only [I, one_mul] using (full r).mul_right (a.oak z Sea r v)
  · intro i
    refine Coset.beat_close (Coset.toMer_mk _).symm (pair.aux i).symm ?_
    simpa using ((beat_yard dpos aux i).map
      MF.ofWB (fun _ => (MF.norm_ofWB _).le)).mul_right (Gauge.map MF.of (a.spare z i))

private lemma rest_sound (pos : 0 < s) (le : s ≤ d) (clear : Clear z s)
    (seams : ∀ r, Beat 1 (G r) d)
    (aux : ∀ i j, ‖u i j‖ ≤ Real.exp (-d)) :
    a.Sound z Sea k 1 G u s 0 where
  pos := le_rfl
  coat := Gauge.Pole.one.clean
  clear := by simpa using clear
  small r := by simpa [cuff_one] using (seams r).mono le
  aux i := by simpa using (beat_yard (pos.trans_le le) aux i).clean Gauge.Pole.one.clean

variable {X : Sheet p}
local notation "Bay" => Band l X
local notation "ev" => voice l X

/-- Scale to varying requested depths. -/
theorem sheet_in [MatchAPI] {N} (hull : a.Hull N)
    (pos : 0 < s) (le : s ≤ d) (clear : Clear z s)
    (hx : Synch d (a.root z) x)
    (w : (Bay).B) (o) (one : (ev o).app w = 1)
    (δ : X.Pt → ℝ) (low : ∀ t, s ≤ δ t)
    (bnd : ∀ t, ‖(ev t).app w‖ ≤ Real.exp (d-δ t)) :
    ∃ y : X.Pt → a.String z, Ride X y o 0 N ∧ y o = x ∧
      ∀ t, a.Moored N (y t) ∧ Synch (δ t) (a.root z) (y t) := by
  obtain ⟨k⟩ := (inferInstance : Nonempty l.Tack)
  obtain ⟨G₀, u₀, start, seams, aux⟩ := at_rest (pos.trans_le le) hx le k
  choose G eqG gs using fun r => load_seam
    (c := 1) (x := G₀ r) (by rw [map_one]; exact seams r) one bnd pos low
  simp only [map_one] at gs
  have same : rows (ev o).wb G = G₀ := funext eqG
  let u : a.Jibs (Bay).WB := fun i j => ease w (u₀ i j)
  have equ : a.jibs (ev o).wb u = u₀ := funext fun i => funext fun j => ease_one _ one
  have gain (t i j) : ‖a.jibs (ev t).wb u i j‖ ≤ Real.exp (-δ t) :=
    ease_bound (aux i j) (bnd t)
  have atPts (t) : a.Sound z Sea k (Gauge.map (ev t).wb 1)
      (rows (ev t).wb G) (a.jibs (ev t).wb u) s 0 := by
    rw [map_one]
    exact rest_sound pos (low t) clear (fun r => gs r t) (gain t)
  obtain ⟨r, hbj, size, out⟩ := receive (b := 0) (M := 0) hull pos le_rfl (by simp)
    (by simpa using clear) _ (fun _ => le_rfl) atPts
  simp only [map_one] at out
  rw [←same, ←equ] at start
  refine ⟨_, ⟨r, fun _ => rfl, hbj, size, (out o).2.2 trivial⟩, (out o).1.unique start pos, ?_⟩
  exact fun t => ⟨(out t).2.1, haul pos (low t) (out t).1 (fun r => gs r t) (gain t)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft
