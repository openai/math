module

public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainRadio

/-!
# Mission restricted to a subsystem

Playback through a directed embedding.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open WireSys
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {V W : WireSys B.N} {y : ℕ → S.QuakeShape}

/-- Only the remote wire system changes. -/
abbrev Mission.through (x : Mission W o l y) (e : V.Emb W) : Mission V o l y where
  I := x.I
  U := x.U
  terrain := x.terrain
  crossing := ⟨fun p => x.crossing.rel (e p)⟩

variable {x : Mission W o l y}

theorem Mission.valid_through (h : x.Valid) (e : V.Emb W) : (x.through e).Valid := by
  refine { lifts := fun _ => h.lifts _
           top := ?_, bot := ?_, sup := ?_, inf := ?_, map := ?_, pre := ?_,
           cyl := ?_, rank := ?_, close := fun ha => h.close ha }
  all_goals intros
  all_goals simp only [through]
  · rw [e.app_top]; exact h.top
  · rw [e.app_bot]; exact h.bot
  · rw [e.app_sup]; exact h.sup ‹_› ‹_›
  · rw [e.app_inf]; exact h.inf ‹_› ‹_›
  · rw [e.app_map]; exact h.map _ ‹_›
  · rw [e.app_pre]; exact h.pre _ ‹_›
  · rw [e.app_cyl]; exact h.cyl _ ‹_›
  · rw [← e.rk_app]; exact h.rank ‹_›

variable [V.Complete] [W.Complete] {e : V.Emb W}

lemma Mission.matched_through {X} {p : V.Flag X} {q}
    (h : x.crossing.Matched x.U ((Spec.id W).flag (e.spec.flag p)) q) :
    (x.through e).crossing.Matched x.U p q := by
  constructor
  · intro t
    have := h.ge t
    rw [Spec.ge_flag,Spec.ge_flag] at this
    exact this
  · have := h.law
    rw [Spec.law_flag, Spec.law_flag] at this
    exact this

lemma Radio.Live.through [VelocityKit.{0}] {f} {r : Radio S B V f} {c : x.Seat f} {N}
    (h : ((r.along e.spec).along (.id _)).Live x c N) :
    r.Live (x.through e) c N := by
  refine ⟨Mission.valid_through h.valid e, ?_,
          fun m ι _ w => Mission.matched_through (h.hum m ι w),
          fun M w => Mission.matched_through (h.anchor M w)⟩
  intro m hm b M k z hz w τ
  obtain ⟨p,hp,v⟩ := h.sing hm hz w τ
  exact ⟨p,Mission.matched_through hp,v⟩

end OAI.NumberTheory.Langlands.LatticeModifications

/-! Main paths ignore changes to auxiliary poses. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Supply
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

namespace FieldSetup.Scope.Quake

private lemma plate_main_congr {a : S.QuakeShape} {s : Bool} {X Y : l.Plate a s}
    (h : X.h = Y.h) (z : X.z = Y.z) (v : X.vertex = Y.vertex) (d : S.Dial) :
    X.main d = Y.main d := by
  cases X; cases Y
  dsimp at h z v
  subst_vars
  rfl

lemma Site.main_congr {q : l.Quake} {s : Bool} {x y : q.Site s}
    (label : x.label = y.label) (lat : x.string.lat = y.string.lat) (d : S.Dial) :
    x.traj d none = y.traj d none := by
  change (q.plate x.base x.string).main d = (q.plate y.base y.string).main d
  apply plate_main_congr
  · change x.base = y.base
    unfold Site.base
    simp only [label]
  · rfl
  · simp only [plate,lat]

end FieldSetup.Scope.Quake

lemma Trigger.main_congr {y : ℕ → S.QuakeShape} {t : Terrain l y} {f : Face}
    {c c' : t.Center f} (τ : Trigger S f)
    (label : (c τ.slot).label = (c' τ.slot).label)
    (lat : ((c τ.slot).string (τ.side t)).lat = ((c' τ.slot).string (τ.side t)).lat) :
    τ.path c none = τ.path c' none := by
  unfold Trigger.path
  rw [FieldSetup.Scope.Quake.Site.main_congr (y := τ.site c') _ lat]
  simp only [Trigger.site, FieldSetup.Scope.Quake.Site.offset, FieldSetup.Scope.Quake.Pair.site,
    label]

end OAI.NumberTheory.Langlands.LatticeModifications
