module

public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Gazette
public import OAI.NumberTheory.Langlands.LatticeModifications.ColorSlide
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width

/-!
# Moving references

Each measured location shifts the colors by a reference
displacement (`r`). Compare restored edition (move references too) and
base units to the terrain (reference reset to zero).
Here one common displacement for all slots.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.AssayRun

open Supply PressureRoots

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}

/-- Reference volume at displacement `r`. Joint word version, common `r`. -/
def volumes (c : ClockData Leg) (A : Badges) (r : Leg → ℝ) :=
  ∏ _i ∈ A.slots, c.vol r

lemma volumes_pos (c : ClockData Leg) (A : Badges) (r : Leg → ℝ) :
    0 < volumes c A r :=
  Finset.prod_pos fun _ _ => c.vol_pos _

def restore (s : Schedule c) (r : Leg → ℝ) : Schedule c :=
  { s with reference := fun _ => r }

variable {s : Schedule c}

lemma harvest_restore (e : s.reference = 0) (A : Badges) (r : Leg → ℝ) :
    (restore s r).harvest A = s.harvest A / volumes c A r := by
  rw [Schedule.harvest, Schedule.harvest, volumes, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Schedule.yield, ClockData.nominal, ClockData.lenRR, restore, e]


variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

/-- Putting back the moving references. -/
def reprint (w : Word l) (r : S.Leg → ℝ) : Word l :=
  { w with s := restore w.s r }

/-- Template rank schedule (Provenance). -/
def template (θ : Col → c.Color) : Schedule c :=
  ⟨fun _ => false, θ, 0, 0⟩

/-- Color displacement as seen at the assay. -/
def Mounts (t : Terrain l y) (r : S.Leg → ℝ) (θ : Col → S.clock.Color) :=
  ∀ a, t.colors a = S.clock.shift r (θ a)

namespace Mounts

variable {t : Terrain l y} {r : S.Leg → ℝ} {θ : Col → S.clock.Color}
    (h : Mounts t r θ)
include h

lemma slides (f) : (template θ).Slides t.sched f (fun _ => r) :=
  ⟨rfl, fun a _ => h a⟩

lemma harvest (A : Badges) :
    (template θ).harvest A = t.sched.harvest A / volumes S.clock A r :=
  (eq_div_iff (volumes_pos _ _ _).ne').mpr ((h.slides _).harvest (A := A) le_rfl).symm

lemma unit (A : Badges) (q x m) :
    A.unit q (template θ) x m = A.unit q t.sched x m * volumes S.clock A r :=
  ((eq_div_iff (volumes_pos _ _ _).ne').mp ((h.slides _).unit (A := A) le_rfl q x m)).symm

lemma harvest_eq (A : Badges) :
    (restore t.sched r).harvest A = (template θ).harvest A := by
  rw [harvest_restore rfl, h.harvest]

lemma ratio_eq :
    (restore t.sched r).ratio = (template θ).ratio := by
  funext b
  change S.clock.vol r *
    ∏ j : S.clock.Panel, S.clock.speed (t.colors b.col) j ^ S.clock.dim j =
    S.clock.vol 0 * _
  rw [h]
  simp only [S.clock.speed_shift, div_pow, Finset.prod_div_distrib, ← S.clock.vol_prod_panel,
    S.clock.vol_zero, one_mul]
  exact mul_div_cancel₀ _ (S.clock.vol_pos r).ne'

lemma unit_eq (A : Badges) (q x m) :
    A.unit q (restore t.sched r) x m = A.unit q (template θ) x m := by
  simp only [Badges.unit, h.ratio_eq]

end Mounts
end OAI.NumberTheory.Langlands.LatticeModifications.AssayRun
