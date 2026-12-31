module

public import OAI.NumberTheory.Langlands.LatticeModifications.Prize
public import OAI.NumberTheory.Langlands.LatticeModifications.Query

/-!
# The ordinary-word query

Per-word eligibility on a microscopic solution in an actual
terrain can be checked by a year test indexed by the word itself
(on sigils). Likewise if we have a mission, using the same tests
at a lag. See `pass_iff` below.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Query Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
  {I : Type} [GenericKit.{0}] [VelocityKit.{0}]

namespace Terrain

variable (o : Outpost B) {l : S.Scope o.p} {y : ℕ → S.QuakeShape}

def rects (t : Terrain l y) (w : Sigils) (n : ℕ) : Set (o.Cuts S w) :=
  (fun P : t.poses w.forget => o.vox.rect t w P) '' {P | t.Allows w n P}

lemma rects_mono (t : Terrain l y) (w : Sigils) : Monotone (rects o t w) :=
  fun _ _ h => Set.image_mono fun _ hx => Allows.mono hx (Finset.Subset.refl _) h

def tender (t : Terrain l y) (w : Sigils) : Query (o.Cuts S w) :=
  fun n x =>
    rk x ≤ (t.sched.harvest w.forget + toll n) * t.unit B.gears w ∧
    Ordinary.Pass (rects o t w n) (toll n * w.mass) x


variable (T : I → Terrain l y) (t : Terrain l y)
    {U : UFrame I} (z : I → Badge → ℕ) (A : Badges)

lemma inbox_eq (i : I) (n : ℕ) :
    (cap o T t z A).inbox ((land T t z).Allows A) i n =
      rects o (T i) (A.withZoom (z i)) n := by
  unfold rects
  rw [Badges.forget_withZoom]
  unfold Capsule.inbox
  simp_rw [land_allows]
  rfl

variable {T t z A}

lemma prize_iff (x : ∀ i, o.Cuts S (A.withZoom (z i))) :
    Prize o T t U z A x ↔
      Ordinary.Valid U (fun i => (A.withZoom (z i)).mass)
        (fun i => (T i).unit B.gears (A.withZoom (z i))) (t.sched.harvest A)
        (fun i => rects o (T i) (A.withZoom (z i))) x := by
  unfold Prize Capsule.Award
  rw [funext (prize_mass o T t z A), funext (prize_unit o T t z A),
    funext (fun i => funext (inbox_eq o T t z A i))]

  rfl

lemma pass_iff (v : (land T t z).Valid U A)
    (x : ∀ i, o.Cuts S (A.withZoom (z i))) :
    Pass U.f (fun i => tender o (T i) (A.withZoom (z i))) x ↔
      Prize o T t U z A x := by
  have h : Tendsto (fun i => (T i).sched.harvest A) U.f (𝓝 (t.sched.harvest A)) :=
    v.s.harvest
  simp only [prize_iff,Pass,tender,Badges.forget_withZoom]
  refine ⟨fun p => ⟨?_, ?_⟩, ?_⟩
  · intro ε he
    obtain ⟨m,-,hm⟩ := exists_toll_lt he 0
    have l : t.sched.harvest A < t.sched.harvest A + ε - toll m := by linarith
    filter_upwards [p m,h.eventually (gt_mem_nhds l)] with i pi hi
    exact pi.1.trans (mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mp hi.le) (unit_pos ..).le)
  · intro n ε he
    obtain ⟨m,mn,hm⟩ := exists_toll_lt he n
    filter_upwards [p m] with i pi p hp
    exact (pi.2 p (rects_mono o _ _ mn hp)).trans
      (mul_le_mul_of_nonneg_right hm.le (Sigils.mass_pos _).le)
  · intro p n
    have l : t.sched.harvest A + toll n / 2 - toll n < t.sched.harvest A := by
      linarith [toll_pos n]
    filter_upwards [p.fits _ (half_pos (toll_pos n)),h.eventually (lt_mem_nhds l),
      p.hits n _ (toll_pos n)] with i pi hi qi
    exact ⟨pi.trans (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mp hi.le)
      (unit_pos ..).le), qi⟩

lemma paid_iff :
    Paid o T t U z A ↔
      Ordinary.Upper U (fun i => (A.withZoom (z i)).mass)
        (fun i => (T i).unit B.gears (A.withZoom (z i))) (t.sched.harvest A)
        (fun i => rects o (T i) (A.withZoom (z i))) ∧
      Ordinary.Lower U (fun i => (A.withZoom (z i)).mass)
        (fun i => (T i).unit B.gears (A.withZoom (z i))) (t.sched.harvest A)
        (fun i => rects o (T i) (A.withZoom (z i))) := by
  rw [← funext (prize_mass o T t z A), ← funext (prize_unit o T t z A),
    ← funext (fun i => funext (inbox_eq o T t z A i))]
  exact ⟨fun h => ⟨h.upper,h.lower⟩, fun h => ⟨h.1,h.2⟩⟩

end Terrain

namespace Mission

variable {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}

def tender {W : WireSys B.N} (m : Mission W o l y) (w : Sigils) :
    Query (B.Cuts S W w) :=
  after m.U.f m.lift fun j => Terrain.tender o (m.terrain j) w

lemma Run.Live.pass_iff {T : I → WireSys B.N} {U : UFrame I} {r : Run T o l y}
    {t : Terrain l y} {A : Badges} {z} (v : r.Live U t z A) (x) :
    Pass U.f (fun i => (r i).tender (A.withZoom (z i))) x ↔ r.Wins U t z A x := by
  unfold Wins Prize
  rw [← Terrain.pass_iff o v.valid]
  exact forall_congr' fun _ => Iff.symm U.eventually_bind

end Mission
end OAI.NumberTheory.Langlands.LatticeModifications

