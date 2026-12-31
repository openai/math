module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tremolo.Temper
public import OAI.NumberTheory.Langlands.LatticeModifications.Tremolo.Batten
public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Shiver
public import OAI.NumberTheory.Langlands.LatticeModifications.Speaker.Jitter
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Row modulus through a clock variation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tremolo


open _root_.Filter EN Supply _root_.Topology Speaker FieldSetup Terrain
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] [VelocityKit.{0}] (o : Outpost B) (l : S.Scope o.p)
  {y : ℕ → S.QuakeShape}

def CalmSite (m : Micro) (a : S.QuakeShape) (s : Bool) (t t' : S.clock.Color) : Prop :=
  ∀ (z : S.clock.Panel → _) (X : (⟨a,z⟩ : l.Quake).Site s) (j : m.Leaf),
    Level o.vox (X.songs t m j) (X.songs t' m j)

variable [HaveKinematics] [Restore] [ShellAPI]

lemma clock (hv : o.choir.Valid) (m : Micro) (B₀ : ℝ) :
    ∃ δ > 0, ∀ {a s t t'}, Ordered o.p a s t → Ordered o.p a s t' → ‖t‖ ≤ B₀ →
      dist t t' < δ → CalmSite o l m a s t t' := by
  let play (j : m.Leaf) (r : S.chassis.Row m j)
      (T : S.chassis.Songs o.p m j) (d : ℝ) :=
    played (o.choir.model 1) (S.chassis.msg o.vox.tuner m j r) (T r).Λ (T r).M d
  have all : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ j r (q : l.Quake) s (X : q.Site s) t t',
      Ordered o.p q.shape s t → Ordered o.p q.shape s t' → ‖t‖ ≤ B₀ → dist t t' < δ →
      ∀ {d}, 0 ≤ d → dist (play j r (X.songs t m j) d) (play j r (X.songs t' m j) d) ≤ m.soot*d := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun r => ?_
    obtain ⟨ε,he,small⟩ := temper (hv.player 1) (S.chassis.msg_valid o.vox.tuner m j r) m.soot_pos
    obtain ⟨δ,hδ,change⟩ := l.kinematics.clock B₀ he
    filter_upwards [(gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds] with _ h
    intro q s X t t' ht ht' hB hd d nd
    apply small (T := X.songs t m j r) (T' := X.songs t' m j r) _ _ _ nd
    · exact l.kinematics.step X.plate _ _ _
    · exact l.kinematics.step X.plate _ _ _
    exact change X.realized (S.chassis.variant m j r)
      (l.kinematics.sorted (subset_closure ht) _).toReady
      (l.kinematics.sorted (subset_closure ht') _).toReady hB (hd.trans h) _ _
  obtain ⟨δ,pos,h⟩ := (eventually_mem_nhdsWithin.and all).exists
  exact ⟨δ,pos,fun {a s t t'} ht ht' hb hd z X j r d nd =>
    h j r ⟨a,z⟩ s X t t' ht ht' hb hd nd⟩

variable {o l}
  {I : Type} {U : UFrame I} {f : Face} {T T' : I → Terrain l y}
  {t : Terrain l y} {A : Badges} {z : I → Badge → ℕ}

lemma level_at (hv : o.choir.Valid)
    (hT : Climate U f T t) (ha : On U f A z) (e : Tremor U z f T T') :
    ∀ᶠ i in U.f, ∀ b ∈ A,
      (T i).side b.col = (T' i).side b.col ∧
      CalmSite o l (zoomMicro (z i b)) (y b.slot) ((T i).side b.col)
        ((T i).colors b.col) ((T' i).colors b.col) := by
  refine A.eventually_all.mpr fun b hb => ?_
  have hc := ha.col hb
  let B₀ := ‖t.colors b.col‖ + 1
  choose δ pos small using fun m => clock o l hv m B₀
  have nb : ∀ᶠ v in 𝓝 (t.colors b.col), Ordered o.p (y b.slot) (t.side b.col) v :=
    (hT.chamber _ hc).1.eventually.and (hT.chamber _ hc).2.eventually
  filter_upwards [e (fun q => δ (zoomMicro (q b))) (fun _ => pos _), hT.side _ hc,
    (hT.colors _ hc).eventually nb, ((hT.tremor e).colors _ hc).eventually nb,
    (hT.colors _ hc).norm.eventually (gt_mem_nhds (lt_add_one _))] with i mov side ord ord' lo
  refine ⟨mov.side _ hc,?_⟩
  rw [side]
  exact small _ ord ord' lo.le (mov.colors _ hc)

omit [HaveKinematics] [Restore] [ShellAPI] in
private lemma audible_pair
    (t t' : Terrain l y) (hv : t.venue = t'.venue)
    (A : Badges) (z : Badge → ℕ) (D ε : ℝ) (n : ℕ)
    (a : ∀ {Z} (P : t.venue.Pose Z), t.Allows (A.withZoom z) n P → Audible D ε t A z P)
    (big : ∀ {Z} (P : t.venue.Pose Z), t.Allows (A.withZoom z) n P →
      Audible (Real.exp 150) ε t A z P)
    (a' : ∀ {Z} (P : t'.venue.Pose Z), t'.Allows (A.withZoom z) n P → Audible D ε t' A z P)
    (calm : ∀ b ∈ A, t.side b.col = t'.side b.col ∧
      CalmSite o l (zoomMicro (z b)) (y b.slot) (t.side b.col) (t.colors b.col) (t'.colors b.col))
    (dist : ∀ {Z} (P : t.venue.Pose Z) (P' : t'.venue.Pose Z),
      Audible D ε t A z P → Audible D ε t' A z P' → LowJitter o t t' A z P P' →
      A.slots ⊆ Z →
      rdist (o.vox.rect t (A.withZoom z) P) (o.vox.rect t' (A.withZoom z) P') ≤
        ε * (A.withZoom z).mass) :
    Upto o t t' (A.withZoom z) n ε := by
  rcases t with ⟨c,s,v⟩
  rcases t' with ⟨c',s',v'⟩
  change v = v' at hv
  subst v'
  rintro _ ⟨P,hP,rfl⟩
  refine ⟨_,⟨P,hP,rfl⟩,?_⟩
  apply (gap_le_rdist ..).trans
  refine dist P P (a P hP) (a' P hP) ?_ (by simp)
  intro b hb m ht j
  obtain ⟨lo,air,cl⟩ := (big P hP).2 b hb
  refine batten lo air (cl ht j) (((a' P hP).2 b hb).2.2 ht j) ?_
  obtain ⟨eq,site⟩ := calm b hb
  change s b.col = s' b.col at eq
  simp only [Venue.Pose.songs, Venue.Pose.site, sched]
  rw [← eq]
  exact site (v.quake b.slot).tag _ j

theorem sonority (hv : o.choir.Valid) (fid : ∀ y, Fidelity o l y) : o.Shakes l := by
  apply Hush.shakes
  intro y I U T T' t f A z hT ha e n ε pos
  obtain ⟨amp,D,d⟩ := fid y
  filter_upwards [e _ (fun _ => zero_lt_one), level_at hv hT ha e,
      amp (hT.valid ha) n D ε pos, amp (hT.valid ha) n (Real.exp 150) ε pos,
      amp ((hT.tremor e).valid ha) n D ε pos] with i v calm a big a'
  exact audible_pair _ _ v.venue _ _ _ _ _ a big a' calm (d ε _ _ _ _)

end OAI.NumberTheory.Langlands.LatticeModifications.Tremolo
