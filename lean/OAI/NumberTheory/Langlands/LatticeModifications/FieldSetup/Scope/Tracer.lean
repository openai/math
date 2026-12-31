module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Live
public import OAI.NumberTheory.Langlands.LatticeModifications.Thrum

/-!
# Bass tracing by gallery connectivity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open AlgebraicGeometry.Langlands

open CFF Wall Tags.String Berk MGL
open scoped Berk

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {z : S.Timbre p}
    {D : CFF.FunctionField l.ground.k}

open Profile ADLV

namespace Mast

variable (a : l.Mast)

lemma simple : a.profile.Simple where
  rank i := by
    rw [a.arr.word_get]
    exact a.shape.rank_one _


abbrev Disk (R : Type) [CommRing R] := a.profile.Axlet p.val R
abbrev Finger (R : Type) [CommRing R] := a.profile.WheelAux p.val R
abbrev diagram := a.profile.diagram l.perm

variable {a}

namespace Stable

variable {m : ℤ} {P : a.Photo l.ground.k → Prop} (h : a.Stable m P)
    (d : Duet.Pairing D)
include h

lemma path {x : a.Disk (Duet.ring d.places)} (hx : ADLV.Good a.diagram m x)
    (wl wr : a.Finger l.ground.k) :
    P ((x.map d.window.left).shot wl) ↔ P ((x.map d.window.right).shot wr) := by
  let w (i : Bool) := if i then wr else wl
  choose u hu using fun j => d.liftGauge (fun i => w i j)
  have he (i) : WheelAux.map (Duet.note _ i).toRingHom u = w i :=
    funext fun j => hu j i
  let f := (Duet.ring d.places).val.toRingHom
  obtain ⟨g,t⟩ := ((x.map f).good_iff l.perm a.simple (WheelAux.map f u) m).mp (hx.map f)
  have k := h d.places (x.shot u)
  rw [Axlet.shot_map,Axlet.shot_map,Axlet.shot_map,he,he] at k
  exact k g (t _)

include d in
lemma aux {x : a.Disk l.ground.k} (hx : ADLV.Good a.diagram m x)
    (wl wr : a.Finger l.ground.k) :
    P (x.shot wl) ↔ P (x.shot wr) := by
  have hp := path h d (x := x.map d.window.base) (hx.map _) wl wr

  unfold Axlet.map at hp
  rwa [gauge_map_map_id d.window.left_base,gauge_map_map_id d.window.right_base] at hp

lemma reach {x y : a.Disk l.ground.k} (hr : Reach a.diagram d.window m x y)
    (wl wr : a.Finger l.ground.k) :
    P (x.shot wl) ↔ P (y.shot wr) := by
  induction hr generalizing wl wr with
  | gauge hx b => simpa only [Axlet.shot_eq _ _ b] using aux h d hx wl wr
  | path x hx => exact path h d (x := x) hx wl wr
  | symm _ ih => exact (ih _ _).symm
  | trans _ _ ih ih' => exact (ih wl wl).trans (ih' _ _)

end Stable

lemma disk_of_string {k} {x : a.String z} (hx : x.Bounded k) :
    ∃ (g : a.Disk l.ground.k) (w : a.Finger l.ground.k), g.shot w = x.snap ∧
      ADLV.Good a.diagram (k + a.profile.word.length) g := by
  obtain ⟨g,w,e⟩ := Axlet.shot_exists l.perm (snap_genuine x)
  refine ⟨g,w,e, (g.good_iff l.perm a.simple w _).mpr ?_⟩
  rw [e]
  exact ⟨snap_genuine x, fun i => Bounded.lat hx i⟩

lemma bass_lt_iff {k C} {u : a.U z} (hu : Tested u k C) {d} (hd : d ∈ Rig.levels S k)
    {x : a.String z} (hx : x.Bounded k) {b} :
    bass u d x < b ↔ Cheap u d b x.snap := by
  constructor
  · intro h
    obtain ⟨y,⟨_,ht,h⟩,lt⟩ := pick_bass h
    exact ⟨_,(h.snap ht).symm,lt⟩
  · rintro ⟨y,h,lt⟩
    obtain ⟨_,ht,h⟩ := snap_eq.mp h.symm
    exact (hu.bass_le hd hx ⟨_,ht,h⟩).trans_lt lt

end Mast

namespace Rig

lemma not_dormant (a : l.Rig) (e : S.Emb) : ¬ a.profile.Dormant l.perm e := by
  classical
  let s : Step S.n S.Emb := ⟨e,true,1,by decide,Nat.pos_of_ne_zero (NeZero.ne _)⟩
  have c := (a.blocks true).count s rfl
  obtain ⟨i,_,hi⟩ := List.mem_map.mp (List.count_pos_iff.mp (c.symm ▸ a.pos s.factor))
  have hs : a.profile.word.get (a.arr.legEquiv.symm i) = s := by
    rw [a.arr.word_get, Equiv.apply_symm_apply, hi]
  intro h
  exact h s (List.mem_iff_get.mpr ⟨_,hs⟩) 0 (by rw [zpow_zero]; rfl)

end Rig

variable [CurvesAPI] [ReadingAPI] [HarborAPI] [MotionAPI] [SpreadAPI] [ADLV.Connectivity]

namespace Mast

theorem tracer (a : l.Mast) : a.Tracer := by
  intro k
  obtain ⟨D⟩ := exists_cff l.ground.k
  obtain ⟨pair⟩ := Duet.exists_pairing D
  obtain ⟨m,_,conn⟩ := live_connects (n := S.n) (p := p.val) (live a.profile l.perm)
    pair.window (k + (a.profile.word.length : ℤ))
  let n := max k (max m.toNat (dockN l m))
  have hkn : k ≤ n := le_max_left ..
  refine ⟨n,hkn,?_⟩
  intro z C u hu d hd x y hx hy he
  obtain ⟨g,w,eg,hg⟩ := disk_of_string hx
  obtain ⟨g',w',eg',hg'⟩ := disk_of_string hy
  have hs (v) := (spirit_eq x y v).mp he
  have hr : Reach a.diagram pair.window m g g' := by
    refine conn hg hg' (fun v => ?_) (fun v hd => ?_)
    · change ((g.shot w).lat v.1).degreeAt v.2 = ((g'.shot w').lat v.1).degreeAt v.2
      rw [eg,eg']
      exact congrFun (hs _).1 _
    · have hp : ((g.shot w).lat v.1).pier v.2 = ((g'.shot w').lat v.1).pier v.2 := by
        rw [eg,eg']
        exact (hs _).2 _ (not_not.mp hd)
      exact Coset.mk_eq_iff.mp hp ()

  have eq (b) : bass u d x < b ↔ bass u d y < b := by
    rw [bass_lt_iff (hu.weaken hkn) hd hx, bass_lt_iff (hu.weaken hkn) hd hy,← eg,← eg']
    exact Stable.reach (hu.stable (m := m) (by omega) (by omega) ((Rig.levels S).subset hkn hd) b)
      pair hr _ _
  exact le_antisymm (not_lt.mp (fun h => lt_irrefl _ ((eq _).mpr h)))
    (not_lt.mp (fun h => lt_irrefl _ ((eq _).mp h)))

end Mast

namespace Rig

theorem tracer (a : l.Rig) (k : ℕ) :
    ∃ n ≥ k, ∀ {z C} (u : a.U z), Tested u n C → Traced u k := by
  obtain ⟨n,hn,h⟩ := a.mast.tracer k
  refine ⟨n,hn,?_⟩
  intro z C u hu d hd x y hx hy he
  exact h u hu.mast d hd x y hx hy ((spirit_eq x y (Fin.last _)).mpr
    ⟨he,fun _ hd => False.elim (a.not_dormant _ hd)⟩)

end Rig

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
