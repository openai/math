module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cased
public import OAI.NumberTheory.Langlands.LatticeModifications.Staff
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Ahead
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Same

/-!
# The single-plinth stand of a point job

We use the shell readings for a native direction at the center specified
by the `Fleck`. The plinth only needs ordinariness to be defined; typing
it as good uses the compact-tier bound, and matching its jobs with the
point `Lease` uses the native next-to-input shell theorem (`Ahead`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup Scope Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

namespace FieldSetup.Scope.Quake

theorem Ahead.shell_contact {q : l.Quake} (ha : q.Ahead) {w : S.clock.Panel → ℝ}
    (nw : S.clock.Native p (q.shape.order false) w) {t} (ht : 0 < t)
    (X : q.Loupe (fun _ => false)) (y) :
    y ∈ X.shell (t • S.clock.spreadAxes w) ↔
      q.Contact w t (X.center.string false) (y.string false) := by
  let d := fun i => (q.arr false).boxSpeed p w i * t
  have hd := (((q.arr false).boxSpeed_fast p.2.pos nw).scale ht).toNative
  have e : t • S.clock.spreadAxes w = q.outDepth false d := by
    funext i
    simp [ClockData.spreadAxes, outDepth, d, mul_comm]
  rw [e]
  exact ha.native _ _ _ hd

end FieldSetup.Scope.Quake

variable {I : Type} {U : UFrame I} {k : ℕ} {v : I → Venue l y}

namespace Fleck

variable (f : Fleck v k) (o : (y k).Ordinary)

def loupe {i : I} (z : ((v i).quake k).String false) :
    ((v i).quake k).Loupe (fun _ => false) :=
  (((Quake.ordinary_complete (q := (v i).quake k) o).proj false).symm ⟨z, f.blot.d⟩).loupe _

lemma loupe_site {i : I} (z : ((v i).quake k).String false) :
    ((f.loupe o z).center).site false = ⟨z, f.blot.d⟩ :=
  ((Quake.ordinary_complete (q := (v i).quake k) o).proj false).apply_symm_apply _

lemma loupe_string {i : I} (z : ((v i).quake k).String false) :
    (f.loupe o z).center.string false = z :=
  congrArg Quake.Site.string (f.loupe_site o z)

lemma loupe_label {i : I} (z : ((v i).quake k).String false) :
    (f.loupe o z).center.label = f.blot.d :=
  congrArg Quake.Site.label (f.loupe_site o z)

def plinth : Plinth v k where
  reading _ := false
  base := 0
  mask := f.blot.mask
  root i := (f.center i).map (f.loupe o)

lemma mem_root {i : I} {z} (hz : z ∈ f.center i) : f.loupe o z ∈ (f.plinth o).root i := by
  change _ ∈ (f.center i).map _
  rw [show f.center i = some z from hz]
  exact rfl

lemma plinth_good {x} (hf : f.FirstLight U x) (c) : (f.plinth o).Good U c where
  setBack := Or.inl ⟨o, rfl⟩
  root := by
    obtain ⟨t,ht,near⟩ := hf.near
    obtain ⟨m,hm⟩ := x.exists_bounded
    obtain ⟨n,hn⟩ := S.levels.exists_mem f.blot.d
    refine ⟨max m.toNat n, ?_⟩
    filter_upwards [near] with i hi
    obtain ⟨z,hz,s⟩ := hi
    refine ⟨_, f.mem_root o hz, ?_, (f.loupe o z).center.alsoBounded ?_⟩
    · rw [loupe_label]
      exact S.levels.subset (le_max_right ..) hn
    · rw [loupe_string]
      exact (s.bounded_iff ht).mp (hm.weaken (by omega))

lemma root_addr {i : I} (z : ((v i).quake k).String false) :
    (f.loupe o z).addr = f.blot.addr := by
  ext
  simp only [Quake.Loupe.addr, loupe_label, Blot.addr]

lemma plinth_zone {i : I} (ha : ((v i).quake k).Ahead)
    (nw : S.clock.Native p ((y k).order false) f.blot.w) {t : ℝ} (ht : 0 < t) :
    (f.plinth o).zone i (t • S.clock.spreadAxes f.blot.w) = f.zone i t := by
  ext P
  cases hz : f.center i with
  | none =>
    constructor
    · rintro ⟨X,hX,_⟩
      change (f.center i).map _ = some X at hX
      rw [hz] at hX
      cases hX
    · rintro ⟨z, hz', _⟩
      rw [hz] at hz'
      cases hz'
  | some z =>
    rw [(f.plinth o).mem_zone (f.mem_root o hz), f.zone_of hz]
    change P ∈ (f.loupe o z).shell (0 + _) ∧
        P.label ∈ (f.loupe o z).addr '' f.blot.mask ↔ _
    rw [root_addr, zero_add, ha.shell_contact nw ht, loupe_string]
    exact Iff.rfl

/-- Axes for the one-plinth stand. -/
def dir : S.Pegboard {k} → ℝ :=
  S.clock.spreadAxes f.blot.w ∘ Prod.snd

lemma stand_good {x} (hf : f.FirstLight U x) (c) : (f.plinth o).stand.Good U c := by
  intro j
  obtain rfl : j = ⟨k, by simp⟩ := Subsingleton.elim ..
  exact f.plinth_good o hf _

lemma stand_dir (nw : S.clock.Native p ((y k).order false) f.blot.w) :
    f.dir ∈ (f.plinth o).stand.cone :=
  ((f.plinth o).stand_mem_cone f.dir).mpr nw.spreadAxes

end Fleck

namespace Station

variable (r : Station I l y) (A : Badges) (f : Fleck r.v k) (o : (y k).Ordinary)

lemma stand_staffed (hf : Flight U A r.x r.micro) (hs : A.slots = {k}) :
    (f.plinth o).stand.Staffed r A U := by
  refine ⟨hs, fun j => ?_⟩
  obtain rfl : j = ⟨k, by simp⟩ := Subsingleton.elim ..
  obtain ⟨b,hb⟩ := hf.fastest (show k ∈ A.slots by simp [hs])
  exact ⟨b, hb, Or.inl ⟨false, Or.inr o, rfl⟩⟩

variable [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]

lemma stand_jobs_eq_field (hk : k ∈ A.slots)
    (ha : ∀ i, ((r.v i).quake k).Ahead)
    (nw : S.clock.Native p ((y k).order false) f.blot.w)
    (c : Capsule C (r.poses A)) (v : Viewport U) {d : ℝ} (hd : 0 < d) :
    (f.plinth o).stand.jobs r A v.width (d • f.dir) = (r.lease A f c).field v d := by
  rw [(f.plinth o).stand_jobs r A hk]
  ext ⟨i,P⟩
  change _ ∧ (∃ h : k ∈ A.slots,
      P.pair ⟨k,h⟩ ∈ (f.plinth o).zone i (v.width i • d • S.clock.spreadAxes f.blot.w)) ↔
    f.Zone i _ P ∧ P.Inside _ _ _
  rw [smul_smul, f.plinth_zone o (ha i) nw (mul_pos (v.width_pos i) hd)]
  exact and_comm

end Station
end OAI.NumberTheory.Langlands.LatticeModifications
