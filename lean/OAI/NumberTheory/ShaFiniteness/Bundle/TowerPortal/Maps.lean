module

public import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Resonance
public import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Bound

import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Anchor

/-! Transfer of tower maps. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}
namespace StagePortal.Swing.TLink

variable {X Y Z : TowerFam M} {x y z : Tower N}
variable {l : S.TLink X x} {m : S.TLink Y y} {n : S.TLink Z z}
variable {L K : X.Lats} {L' K' : x.Lat} {A B : Y.Lats} {A' B' : y.Lat}
variable {f g : X.Arrow Y} {f' g' : x ⟶ₜ y}

theorem Maps.win (p : l.Maps m f f')
    (h : l.Join L L') (k : l.Join K K')
    (ha : m.Join A A') (hb : m.Join B B')
    (u : ∀ i, (f i).Sends (L i) (A i))
    (v : ∀ i, (f i).Sends (K i) (B i)) :
    (l.window h k).map (m.window ha hb) (fun i => (f i).win (u i) (v i)) =
      f'.win (p.sends h ha (.of_forall u)) (p.sends k hb (.of_forall v)) := by
  have e : (fun i => (f i).win (u i) (v i)) = f.peek L K A B :=
    funext fun i => (Tower.Hom.peek_eq (u i) (v i)).symm
  rw [e, p.peek h k ha hb (.of_forall u) (.of_forall v)]
  exact Tower.Hom.peek_eq _ _

variable [D.Strict]

theorem Maps.unique (p : l.Maps m f f') (q : l.Maps m f g') : f' = g' := by
  obtain ⟨a⟩ := p.bounded.anchor
  have fits {f'} (h : l.Maps m f f') : a.Fits f' :=
    ⟨h.sends a.js a.jd a.sends, fun t =>
      h.peek _ _ _ _ a.sends (a.down t).sends⟩
  exact (fits p).unique_le (fits q) ⟨.of_forall fun _ => le_rfl, .of_forall fun _ => le_rfl⟩

theorem Bounded.maps (h : l.Bounded m f) : l.Maps m f (l.map m f) := by
  obtain ⟨a⟩ := h.anchor
  obtain ⟨_, k⟩ := a.fits_exists
  exact Classical.epsilon_spec ⟨_, k.maps⟩

theorem Maps.map (p : l.Maps m f f') : l.map m f = f' := p.bounded.maps.unique p

theorem maps_iff : l.Maps m f f' ↔ l.Bounded m f ∧ l.map m f = f' :=
  ⟨fun p => ⟨p.bounded, p.map⟩, by rintro ⟨p, rfl⟩; exact p.maps⟩

theorem maps_of_peek (h : l.Join L L') (k : m.Join A A')
    (p : ∀ᶠ i in s.filter, (f i).Sends (L i) (A i))
    (p' : f'.Sends L' A')
    (e : ∀ t, (l.window h (h.down t)).map (m.window k (k.down t))
      (f.peek _ _ _ _) = f'.peek L' (L'.down t) A' (A'.down t)) :
    l.Maps m f f' :=
  Anchor.Fits.maps (a := ⟨_, _, _, _, h, k, p⟩) ⟨p', e⟩

theorem Maps.congr (p : l.Maps m f f') (e : ∀ᶠ i in s.filter, f i = g i) :
    l.Maps m g f' := by
  obtain ⟨a⟩ := p.bounded.anchor
  have u := a.js
  have v := a.jd
  apply maps_of_peek u v _ (p.sends u v a.sends)
  · intro t
    rw [← p.peek u (u.down t) v (v.down t) a.sends (a.down t).sends]
    apply Link.map_congr'
    filter_upwards [e] with i ei
    simp [TowerFam.Arrow.peek, ei]

  · filter_upwards [a.sends, e] with i hi ei using ei ▸ hi

theorem Maps.eq (p : l.Maps m f f') (q : l.Maps m g g') (e : ∀ᶠ i in s.filter, f i = g i) :
    f' = g' := (p.congr e).unique q

theorem Bounded.map_congr (p : l.Bounded m f) (e : ∀ᶠ i in s.filter, f i = g i) :
    l.map m f = l.map m g := (p.maps.congr e).map.symm

theorem maps_id (l : S.TLink X x) : l.Maps l (fun i => (X i).id) x.id :=
  ⟨l.bounded_id, fun h k => h.le k, fun h k ha hb => window_peek h k ha hb⟩

omit [D.Strict] in
theorem maps_zero (l : S.TLink X x) (m : S.TLink Y y) :
    l.Maps m (fun _ => 0) 0 := by
  have e {H : Stage} {N : H.Motion} {x y : Tower N}
      (L K : x.Lat) (A B : y.Lat) : (0 : x ⟶ₜ y).peek L K A B = 0 := by
    ext z
    obtain ⟨u, rfl⟩ := L.cls_surj K z
    rw [Tower.Hom.peek_cls .zero .zero, Obj.Hom.zero_apply]
    exact map_zero _
  refine ⟨bounded_zero .., fun _ _ _ => .zero, ?_⟩
  intros
  unfold TowerFam.Arrow.peek
  simp [e]

theorem Maps.comp {g : Y.Arrow Z} {g' : y ⟶ₜ z} (q : m.Maps n g g') (p : l.Maps m f f') :
    l.Maps n (fun i => (g i).comp (f i)) (g'.comp f') := by
  obtain ⟨a⟩ := p.bounded.anchor
  obtain ⟨r, w⟩ := (q.bounded.sends a.jd.bound n.bound_root).exists
  let b : Anchor m n g := ⟨_, _, _, _, a.jd, n.join_root.down r, w⟩
  have ha := p.sends a.js a.jd a.sends
  have hb := q.sends b.js b.jd b.sends
  refine maps_of_peek a.js b.jd ((a.sends.and b.sends).mono fun _ h => h.2.comp h.1)
    (hb.comp ha) fun t => ?_
  rw [Tower.Hom.comp_peek ha (ha.down t) hb (hb.down t)]
  erw [← p.peek a.js (a.js.down t) a.jd (a.jd.down t) a.sends (a.down t).sends,
       ← q.peek a.jd (a.jd.down t) b.jd (b.jd.down t) b.sends (b.down t).sends]
  rw [← Link.map_comp]
  apply Link.map_congr'
  filter_upwards [a.sends, b.sends] with i h k
  exact Tower.Hom.comp_peek h (h.down t) k (k.down t)

theorem Maps.add (p : l.Maps m f f') (q : l.Maps m g g') :
    l.Maps m (fun i => f i + g i) (f'+g') := by
  obtain ⟨r, u, v⟩ := ((p.bounded.sends l.bound_root m.bound_root).and
    (q.bounded.sends l.bound_root m.bound_root)).exists
  have h := l.join_root
  have k := m.join_root.down r
  have ha := p.sends h k u
  have hb := q.sends h k v
  refine maps_of_peek h k ((u.and v).mono fun _ e => e.1.add e.2) (ha.add hb) fun t => ?_
  rw [Tower.Hom.add_peek ha (ha.down t) hb (hb.down t)]
  erw [← p.peek h (h.down t) k (k.down t) u (u.mono fun _ e => e.down t),
       ← q.peek h (h.down t) k (k.down t) v (v.mono fun _ e => e.down t)]
  rw [← Link.map_add]
  apply Link.map_congr'
  filter_upwards [u, v] with i a b
  exact Tower.Hom.add_peek a (a.down t) b (b.down t)

theorem Maps.neg (p : l.Maps m f f') : l.Maps m (fun i => - f i) (-f') := by
  have q := p.bounded.neg.maps
  have e := (q.add p).eq (l.maps_zero m) (by simp)
  rwa [← eq_neg_iff_add_eq_zero.mpr e]

theorem Maps.sub (p : l.Maps m f f') (q : l.Maps m g g') :
    l.Maps m (fun i => f i - g i) (f'-g') := by
  simp_rw [sub_eq_add_neg]
  exact p.add q.neg

theorem Maps.sum {κ : Type*} {s : Finset κ} {f : κ → X.Arrow Y} {f' : κ → (x ⟶ₜ y)}
    (h : ∀ j ∈ s, l.Maps m (f j) (f' j)) :
    l.Maps m (fun i => ∑ j ∈ s, f j i) (∑ j ∈ s, f' j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using l.maps_zero m
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

@[simp] theorem map_id (l : S.TLink X x) : l.map l (fun i => (X i).id) = x.id :=
  l.maps_id.map

@[simp] theorem map_zero (l : S.TLink X x) (m : S.TLink Y y) :
    l.map m (fun _ => 0) = 0 := (l.maps_zero m).map

theorem Bounded.map_add (p : l.Bounded m f) (q : l.Bounded m g) :
    l.map m (fun i => f i + g i) = l.map m f + l.map m g := (p.maps.add q.maps).map

theorem Bounded.map_neg (p : l.Bounded m f) :
    l.map m (fun i => - f i) = - l.map m f := p.maps.neg.map

theorem Bounded.map_sub (p : l.Bounded m f) (q : l.Bounded m g) :
    l.map m (fun i => f i - g i) = l.map m f - l.map m g := (p.maps.sub q.maps).map

theorem Bounded.map_comp {g : Y.Arrow Z} (q : m.Bounded n g) (p : l.Bounded m f) :
    l.map n (fun i => (g i).comp (f i)) = (m.map n g).comp (l.map m f) :=
  (q.maps.comp p.maps).map

theorem Maps.carries (p : l.Maps m f f') {U : X.Subs} {V : Y.Subs}
    (h : ∀ᶠ i in s.filter, (f i).Carries (U i) (V i)) :
    f'.Carries (l.sub U) (m.sub V) := by
  intro z hz
  obtain ⟨a0⟩ := p.bounded.anchor
  obtain ⟨r, hr⟩ := (a0.src'.ev_mem_down z).exists
  let a := a0.down r
  have k := p.sends a.js a.jd a.sends
  apply Rigid.mem_of_cuts (U := (m.sub V).rigid) ⟨f' z, k hr⟩ a.dst'
  refine Eventually.of_forall fun t => ?_
  let b := a.down t
  have k' := p.sends b.js b.jd b.sends
  have e : (l.sub U).cut a.src' b.src' ≤
      (f'.peek a.src' b.src' a.dst' b.dst').comap ((m.sub V).cut a.dst' b.dst') := by
    rw [← l.window_cut_sub a.js b.js, ← m.window_cut_sub a.jd b.jd,
      ← p.peek a.js b.js a.jd b.jd a.sends b.sends, ← Link.cut_comap]
    apply Link.cut_mono'
    filter_upwards [a.sends, b.sends, h] with i u v w
    intro c hc
    obtain ⟨d, hd, rfl⟩ := Tower.Sub.mem_cut.mp hc
    rw [Obj.Hom.mem_comap]
    erw [Tower.Hom.peek_cls u v]
    exact Tower.Sub.mem_cut.mpr ⟨_, w hd, rfl⟩

  have hz' : a.src'.cls b.src' ⟨z, hr⟩ ∈ (l.sub U).cut a.src' b.src' :=
    Tower.Sub.mem_cut.mpr ⟨_, hz, rfl⟩
  have j := Obj.Hom.mem_comap.mp (e hz')
  rw [Tower.Hom.peek_cls k k'] at j
  exact j

end StagePortal.Swing.TLink
end OAI.NumberTheory.ShaFiniteness
