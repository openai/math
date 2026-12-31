module

public import OAI.NumberTheory.Langlands.LatticeModifications.Prize
public import OAI.NumberTheory.Langlands.LatticeModifications.Fund
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Fleck

/-!
# Arithmetic point stamp

At a single year: `Terrain.wax` asks point tests at a sigil word.
Through a mission one takes the after-lag test.
Over an era: these are exactly the queries in a `Seek.Session`
for the lease on the ordinary capsule.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Terrain Filter Query

variable {B : Backdrop} {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {I : Type}

namespace Terrain

abbrev Needle {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    (t : Terrain l y) (j : ℕ) :=
  Option ((t.venue.quake j).String false)

variable (o : Outpost B) {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  {j : ℕ}

def waxRecord (t : Terrain l y) (b : Blot S) (c : Needle t j)
    (w : Sigils) : PointBill (o.bundle S w) where
  mass := w.mass
  unit := t.unit B.gears w
  offers d :=
    let f : Fleck (fun _ : Unit => t.venue) j := ⟨b,fun _ => c⟩
    (fun P : t.poses w.forget => o.vox.rect t w P) ''
      {P | f.Zone () d P ∧ w.Admissible S P.offset}
  target a := t.sched.sigma w.forget * b.rent a

def wax (t : Terrain l y) (b : Blot S) (c : Needle t j)
    (u : ℝ) (w : Sigils) : Query (o.Cuts S w) :=
  (waxRecord o t b c w).query u

variable (T : I → Terrain l y) (t : Terrain l y) (z : I → Badge → ℕ) (A : Badges)
    (f : Fleck (fun i => (T i).venue) j)

abbrev lease := (land T t z).lease A f (cap o T t z A)

def annuity (i) : PointBill (o.bundle S (A.withZoom (z i))) :=
  let L := lease o T t z A f
  ⟨L.job.mass i,L.job.unit i,L.job.box i,L.r⟩

lemma annuity_eq (i) :
    annuity o T t z A f i =
      waxRecord o (T i) f.blot (f.center i) (A.withZoom (z i)) := by
  unfold annuity waxRecord
  dsimp only
  rw [Badges.forget_withZoom]
  congr 1
  · exact prize_mass ..
  · exact prize_unit ..
  · funext d
    unfold lease Lease.job Station.lease Station.spot
    dsimp only
    congr 1
    ext P
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · rintro h ⟨a,b⟩ h'
      obtain ⟨ha,rfl⟩ := Badges.mem_withZoom.mp h'
      exact h a ha
    · intro h a ha
      exact h (a,z i a) (Badges.mem_withZoom.mpr ⟨ha,rfl⟩)

lemma annuity_now (U : UFrame I) (u : ℝ) :
    PointBill.Now U (annuity o T t z A f) (lease o T t z A f).r u :=
  ⟨(lease o T t z A f).positive _,tendsto_const_nhds⟩

lemma wax_pass_iff (U : UFrame I) (u : ℝ) (x) :
    Pass U.f (fun i => wax o (T i) f.blot (f.center i) u (A.withZoom (z i))) x ↔
    (lease o T t z A f).job.Strong U u x ∧
    (lease o T t z A f).job.Small U u x 0 := by
  simp only [wax, ← annuity_eq o T t z A f]
  exact (annuity_now o T t z A f U u).pass_iff

end Terrain

namespace Mission

variable {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  {j : ℕ}

def wax {W : WireSys B.N} (m : Mission W o l y)
    (b : Blot S) (c : ∀ i, Needle (m.terrain i) j)
    (u : ℝ) (w : Sigils) : Query (B.Cuts S W w) :=
  after m.U.f m.lift fun i => Terrain.wax o (m.terrain i) b (c i) u w

namespace Run

variable {T : I → WireSys B.N} (r : Run T o l y)
  (t : Terrain l y) (z : I → Badge → ℕ) (A : Badges)

abbrev Fleck (j : ℕ) := _root_.OAI.NumberTheory.Langlands.LatticeModifications.Fleck (fun i => (r.site i).venue) j

variable (f : r.Fleck j)

abbrev lease := Terrain.lease o r.site t (r.zoom z) A f

def session (u : ℝ) : Seek.Session S T (fun i => A.withZoom (z i)) where
  o := o
  l := l
  y := y
  yaw := u
  price := (r.lease t z A f).r
  task i := ⟨r i,fun k => Terrain.annuity o r.site t (r.zoom z) A f ⟨i,k⟩⟩

lemma session_job (u) : (r.session t z A f u).job = (r.lease t z A f).job := rfl

lemma request_eq (u i) :
    (r.session t z A f u).request i =
      (r i).wax f.blot (fun k => f.center ⟨i,k⟩) u (A.withZoom (z i)) := by
  simp only [Seek.Session.request, session, Seek.query, Terrain.annuity_eq]
  rfl

lemma Live.session {r : Run T o l y} {t z A} {U : UFrame I}
    (h : r.Live U t z A) (f : r.Fleck j) {u} (hu : 0 < u) :
    (r.session t z A f u).Live U where
  yaw := hu
  works := h.works
  now := Terrain.annuity_now ..
  budget := by
    obtain ⟨c,hc,hb⟩ := cap_mass_le o h.valid
    refine ⟨fun i => (A.withZoom (z i)).mass / c, fun i => div_pos (Sigils.mass_pos _)
      (zero_lt_one.trans_le hc), ?_⟩
    change ∀ᶠ k in (r.during U).f, (A.withZoom _).mass / c ≤ (r.cap t z A).mass k ∧
      (A.withZoom _).mass / c ≤ (r.cap t z A).unit k
    filter_upwards [hb] with k b
    rw [Run.cap, prize_mass, div_le_iff₀' (zero_lt_one.trans_le hc),
      div_le_iff₀' (zero_lt_one.trans_le hc)]
    exact ⟨le_mul_of_one_le_left (Sigils.mass_pos _).le hc,b⟩

end Run
end Mission
end OAI.NumberTheory.Langlands.LatticeModifications
