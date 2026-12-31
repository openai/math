module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mission
public import OAI.NumberTheory.Langlands.LatticeModifications.Schedule.Yield
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Inbox
import OAI.NumberTheory.Langlands.LatticeModifications.Brake
import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Valid
import OAI.Combinatorics.Langlands.GapSup

/-!
# The terrain award

For one word at an actual site and then through a mission.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Supply Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
  {I : Type} [GenericKit.{0}] [VelocityKit.{0}]

namespace Terrain

variable (o : Outpost B) {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  (T : I → Terrain l y) (t : Terrain l y)

abbrev cap (z : I → Badge → ℕ) (A : Badges) :=
  (land T t z).capsule (fun _ => o.vox) B.gears ⊤ A

variable (U : UFrame I) (z : I → Badge → ℕ) (A : Badges)

abbrev Prize (x : ∀ i, o.Cuts S (A.withZoom (z i))) :=
  (cap o T t z A).Award U ((land T t z).Allows A) (t.sched.harvest A) x

abbrev Paid :=
  (cap o T t z A).Paid U ((land T t z).Allows A) (t.sched.harvest A)


lemma prize_mass (i : I) :
    (cap o T t z A).mass i = (A.withZoom (z i)).mass := by
  change (⊤ : Reserve).mass A (lens (z i)).micro * (T i).sched.weight A = _
  simp [Sigils.mass_withZoom, Schedule.weight]

lemma prize_unit (i : I) :
    (cap o T t z A).unit i = (T i).unit B.gears (A.withZoom (z i)) := by
  change (⊤ : Reserve).unit A B.gears (T i).sched Badge.chip (lens (z i)).micro = _
  rw [unit_withZoom, Reserve.top_unit]


variable {T t U z A}

lemma cap_mass_le (v : (land T t z).Valid U A) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ᶠ i in U.f,
      (A.withZoom (z i)).mass ≤ c * (cap o T t z A).unit i := by
  obtain ⟨c,hc⟩ := v.mass_le B.gears
  refine ⟨max c 1,le_max_right ..,?_⟩
  filter_upwards [hc] with i hi
  rw [← prize_mass o T t]
  exact (show (cap o T t z A).mass i ≤ c * (cap o T t z A).unit i from hi ⊤).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) ((cap o T t z A).unit_pos _).le)

end Terrain

namespace Mission.Run

open Terrain

variable {T : I → WireSys B.N} {o : Outpost B}
  {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  (r : Run T o l y) (U : UFrame I) (t : Terrain l y)
  (z : I → Badge → ℕ) (A : Badges)


abbrev zoom (j : r.Log) := z j.1
abbrev land := Terrain.land r.site t (r.zoom z)
abbrev cap := Terrain.cap o r.site t (r.zoom z) A

abbrev Prize := Terrain.Prize o r.site t (r.during U) (r.zoom z) A

abbrev Wins (x : ∀ i, B.Cuts S (T i) (A.withZoom (z i))) :=
  r.Prize U t z A (r.lifted x)

structure Live : Prop where
  works : r.Works U
  valid : (r.land t z).Valid (r.during U) A

variable {r U t z A}

omit [VelocityKit] in
lemma Works.live (h : r.Works U) {f : Face}
    (e : Climate (r.during U) f r.site t) (a : On U f A z) :
    r.Live U t z A :=
  ⟨h,e.valid ⟨a.face,a.flight.reindex (r.down U)⟩⟩

variable {x x' : ∀ i, B.Cuts S (T i) (A.withZoom (z i))}
  {q q' : r.Actual (fun i => A.withZoom (z i))}

lemma Live.gap (h : r.Live U t z A)
    (hx : r.Takes U x q) (hx' : r.Takes U x' q')
    (le : ∀ᶠ i in U.f, x i ≤ x' i) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j in (r.during U).f,
      gap (q j) (q' j) ≤ ε * (r.cap t z A).mass j ∧
      gap (q j) (q' j) ≤ ε * (r.cap t z A).unit j := by
  obtain ⟨c,hc,hb⟩ := cap_mass_le o h.valid
  have hc' : 0 < c := zero_lt_one.trans_le hc
  have ha (i) := div_pos (mul_pos he (A.withZoom (z i)).mass_pos) hc'
  filter_upwards [hb,h.works.gap hx hx' ha,(r.down U).tendsto.eventually le] with j b a l
  change x j.1 ≤ x' j.1 at l
  rw [gap_eq_zero.mpr l,sub_zero] at a
  have d := (le_abs_self _).trans a.le
  rw [Run.cap,prize_mass]
  refine ⟨d.trans (div_le_self (mul_pos he (Sigils.mass_pos _)).le hc), d.trans ?_⟩
  rw [div_le_iff₀ hc',mul_assoc,mul_comm _ c]
  exact mul_le_mul_of_nonneg_left b he.le


variable (r U t z A)

abbrev Hits :=
  Ordinary.Hits (r.during U) (r.cap t z A).mass
    ((r.cap t z A).inbox ((r.land t z).Allows A))

abbrev Fits :=
  Ordinary.Fits (X := fun j => o.Cuts S (A.withZoom (z j.1)))
    (r.during U) (r.cap t z A).unit (t.sched.harvest A)

abbrev Earns (x : ∀ i, B.Cuts S (T i) (A.withZoom (z i))) :=
  r.Hits U t z A (r.lifted x)

variable {r U t z A}

namespace Live

open Combinatorics.Langlands

variable (h : r.Live U t z A)
include h

lemma hits_mono (hx : r.Takes U x q) (hx' : r.Takes U x' q')
    (le : ∀ᶠ i in U.f, x i ≤ x' i)
    (p : r.Hits U t z A q) :
    r.Hits U t z A q' := by
  intro n ε he
  filter_upwards [p n _ (half_pos he), h.gap hx hx' le _ (half_pos he)] with j p g y hy
  exact (gap_triangle y (q j) _).trans
    ((add_le_add (p y hy) g.1).trans_eq (by ring))

lemma fits_anti (hx : r.Takes U x q) (hx' : r.Takes U x' q')
    (le : ∀ᶠ i in U.f, x i ≤ x' i)
    (p : r.Fits U t z A q') :
    r.Fits U t z A q := by
  intro ε he
  filter_upwards [p _ (half_pos he), h.gap hx hx' le _ (half_pos he)] with j p g
  exact (sub_le_iff_le_add'.mp (sub_rk_le_gap ..)).trans
    ((add_le_add p g.2).trans_eq (by ring))


lemma earns (hx : r.Takes U x q) :
    r.Earns U t z A x ↔ r.Hits U t z A q :=
  ⟨h.hits_mono (h.works.takes _) hx (Eventually.of_forall fun _ => le_rfl),
    h.hits_mono hx (h.works.takes _) (Eventually.of_forall fun _ => le_rfl)⟩

lemma wins (hx : r.Takes U x q) :
    r.Wins U t z A x ↔ r.Prize U t z A q :=
  ⟨fun p => ⟨h.fits_anti hx (h.works.takes _) (Eventually.of_forall fun _ => le_rfl) p.fits,
    (h.earns hx).mp p.hits⟩,
    fun p => ⟨h.fits_anti (h.works.takes _) hx (Eventually.of_forall fun _ => le_rfl) p.fits,
      (h.earns hx).mpr p.hits⟩⟩

lemma wins_inf (hx : r.Wins U t z A x) (hy : r.Earns U t z A x') :
    r.Wins U t z A (x ⊓ x') :=
  (h.wins (h.works.inf (h.works.takes _) (h.works.takes _))).mpr
    (hx.inf_hits hy)

end Live
end Mission.Run
end OAI.NumberTheory.Langlands.LatticeModifications

