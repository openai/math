module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Syntax
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Well.PressureBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver.Radio

/-!
# Cross-scene well price

A well tariff hits at price u if the strings match in the native box
with depths u times w, allowing remarking to put the label in the
window. At a pinned observation (correct coast at the marked point,
label in the window) no remarking is needed: testing the hit just
tests the strings. Thus any discrepancy of prices implies separation,
as needed in an axle comparison.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter AG Space

variable {R : Roster} {S : Shape R} {A : Ordnance S}


namespace Watermark
open MulOpposite Scene Shape Topology

variable {D : Setting R} {F : FieldOver R.toGround}
variable {B C C' : Scene S F}

lemma scaleNative {w : S.Depths} (h : w.Native) {s : ℝ} (hs : 0 < s) :
    (s • w).Native := by
  intro i
  refine ⟨fun _ => mul_pos hs ((h i).pos _),
    fun _ => mul_le_mul_of_nonneg_left ((h i).leg _) hs.le,?_⟩
  exact (mul_le_mul_of_nonneg_left (h i).cut hs.le).trans_eq (mul_left_comm ..)

lemma small_speed {w : S.Depths} (h : w.Native) :
    ∃ s > 0, Depths.const s ≤ w := by
  let I := (i : R.I) × (S.profile i).BoxIdx
  cases isEmpty_or_nonempty I
  · exact ⟨1,one_pos,fun i j => isEmptyElim (⟨i,j⟩ : I)⟩
  obtain ⟨k,hk⟩ := Finite.exists_min (fun i : I => w i.1 i.2)
  exact ⟨_, (h k.1).pos k.2, fun i j => hk ⟨i,j⟩⟩

def berth (x : C.Strings) : S.Coast :=
  fun i => F.station (x i)

lemma berth_radio (y : S.Coast) (F : FieldOver R.toGround) :
    berth (y.radio F) = y :=
  funext fun _ => F.station_radio _

lemma berth_strings (x : C.Framed) :
    berth x.strings = x.pilot.badge.coast := by
  rw [Badge.coast, Framed.pilot_score]
  exact funext fun _ => (Tags.Framed.map_string ..).symm

lemma berth_smul (x : C.Strings) (j : R.JAll) :
    berth (j • x) = (berth x).traj j :=
  funext fun _ => F.station_shift ..

lemma eventually_cross {x : C.Strings} {y : C'.Strings} (e : berth x = berth y) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, CrossNear (.const s) x y := by
  filter_upwards [eventually_all.mpr fun i =>
    FieldOver.eventually_synch (x := x i) (y := y i) (congrFun e i)] with s h
  exact ⟨fun i => (h i).lat,fun i => (h i).aux⟩

lemma same_berth {x : C.Strings} {y : C'.Strings} {w : S.Depths}
    (hw : w.Native) (h : CrossNear w x y) : berth x = berth y := by
  obtain ⟨s,hs,sw⟩ := small_speed hw
  exact funext fun i => FieldOver.station_eq.mpr
    ⟨s,hs,(h.mono sw).lat i,(h.mono sw).aux i⟩

lemma cross_smul {x : C.Strings} {y : C'.Strings} {w : S.Depths}
    (h : CrossNear w x y) (j : R.JAll) : CrossNear w (j • x) (j • y) :=
  ⟨fun i k => (h.lat i k).smul (.refl ..),h.aux⟩

/-- Well offer through all scenes, without rationality. -/
structure Offer (D : Setting R) (C : Scene S F) where
  y : C.Strings
  w : S.Depths
  cap : ℝ
  win : Set D.Stone

namespace Offer
variable (p : Offer D B)

def Hit (x : C.Strings) (d : D.Stone) (s : ℝ) : Prop :=
  ∃ j : R.JAll, op j • d ∈ p.win ∧ CrossNear (s • p.w) (j⁻¹ • x) p.y

def price (x : C.Strings) (d : D.Stone) : ℝ :=
  sSup (insert 0 {s | s ≤ p.cap ∧ p.Hit x d s})

lemma hit_smul (j : R.JAll) (x : C.Strings) (d s) :
    p.Hit (j • x) d s ↔ p.Hit x (op j • d) s := by
  constructor
  · rintro ⟨k,hk,h⟩
    exact ⟨j⁻¹ * k, by simpa [mul_smul], by simpa [mul_smul]⟩
  · rintro ⟨k,hk,h⟩
    exact ⟨j * k, by simpa [mul_smul], by simpa [mul_smul]⟩

lemma price_smul (j : R.JAll) (x : C.Strings) (d) :
    p.price (j • x) d = p.price x (op j • d) := by
  unfold price
  simp_rw [p.hit_smul]

structure Ready : Prop where
  cap : 0 < p.cap
  native : p.w.Native
  stable (j : R.JAll) {d} :
    d ∈ p.win → op j • d ∈ p.win → j ∈ (berth p.y).stab →
      CrossNear (p.cap • p.w) (j • p.y) p.y

namespace Ready
variable {p} (h : p.Ready)
include h

lemma speed_mono : Monotone (fun u : ℝ => u • p.w) :=
  fun _ _ a i _ => mul_le_mul_of_nonneg_right a ((h.native i).pos _).le

variable {x : C.Strings} {d : D.Stone} {u : ℝ}

private lemma top : p.cap ∈ upperBounds (insert 0 {u | u ≤ p.cap ∧ p.Hit x d u}) := by
  rintro _ (rfl|⟨k,_⟩)
  exacts [h.cap.le,k]

lemma bounds (x : C.Strings) d : p.price x d ∈ Set.Icc 0 p.cap :=
  ⟨le_csSup ⟨_,h.top⟩ (Set.mem_insert ..),
   csSup_le (Set.insert_nonempty ..) (fun _ z => h.top z)⟩

lemma le_price (hc : u ≤ p.cap) (k : p.Hit x d u) : u ≤ p.price x d :=
  le_csSup ⟨_,h.top⟩ (.inr ⟨hc,k⟩)

lemma hit (hu : 0 < u) (k : u < p.price x d) : p.Hit x d u := by
  obtain ⟨_, rfl|⟨_,j,hj,n⟩,lt⟩ := exists_lt_of_lt_csSup (Set.insert_nonempty ..) k
  · exact (hu.asymm lt).elim
  exact ⟨j,hj,n.mono (h.speed_mono lt.le)⟩

lemma hit_pinned (hx : berth x = berth p.y) (hd : d ∈ p.win)
    (hu : 0 < u) (hc : u ≤ p.cap) : p.Hit x d u ↔ CrossNear (u • p.w) x p.y := by
  constructor
  · rintro ⟨j,hj,n⟩
    have g := cross_smul n j
    rw [smul_inv_smul] at g
    have e : j ∈ (berth p.y).stab := by
      rw [Coast.mem_stab,← berth_smul]
      exact (same_berth (scaleNative h.native hu) g).symm.trans hx
    exact g.trans ((h.stable j hd hj e).mono (h.speed_mono hc))
  · exact fun n => ⟨1,by simpa,by simpa⟩

lemma pinned_eq (hx : berth x = berth p.y) (hd : d ∈ p.win)
    {a : ℝ} (ha : a ∈ Set.Icc 0 p.cap)
    (he : ∀ u, 0 < u → u ≤ p.cap → (CrossNear (u • p.w) x p.y ↔ u ≤ a)) :
    p.price x d = a := by
  apply le_antisymm
  · by_contra! n
    obtain ⟨u,lo,hi⟩ := exists_between n
    have hu := ha.1.trans_lt lo
    have hc := hi.le.trans (h.bounds _ _).2
    exact lo.not_ge ((he u hu hc).mp ((h.hit_pinned hx hd hu hc).mp (h.hit hu hi)))
  · rcases ha.1.eq_or_lt with e|e
    · exact e.ge.trans (h.bounds _ _).1
    exact h.le_price ha.2 ((h.hit_pinned hx hd e ha.2).mpr ((he _ e ha.2).mpr le_rfl))

end Ready

structure Rides (a : Axle D S) (s : ℝ) : Prop extends Ready p where
  coast : berth p.y = a.b.coast
  win : p.win = a.window
  pos : 0 < s
  fast : p.cap • p.w ≤ .const s
  slow : Depths.const (a.r * s) ≤ p.cap • p.w

namespace Rides

variable {p} {a : Axle D S} {s : ℝ} (h : p.Rides a s)
include h

lemma support (x : C.Framed) d (k : p.price x.strings d ≠ 0) :
    ∃ j : R.JAll, a.Pinned (j⁻¹ • x) (op j • d) := by
  obtain ⟨_,hu,lt⟩ := exists_between ((h.toReady.bounds _ _).1.lt_of_ne k.symm)
  obtain ⟨j,hj,n⟩ := h.toReady.hit hu lt
  refine ⟨j, ?_, h.win ▸ hj⟩
  rw [← berth_strings,Framed.strings_smul]
  exact (same_berth (scaleNative h.native hu) n).trans h.coast

lemma hit_pinned {x : C.Framed} {d} (hx : a.Pinned x d) {u}
    (hu : 0 < u) (hc : u ≤ p.cap) :
    p.Hit x.strings d u ↔ CrossNear (u • p.w) x.strings p.y :=
  h.toReady.hit_pinned (by rw [berth_strings,hx.1,h.coast]) (h.win.symm ▸ hx.2) hu hc

variable {x : C.Framed} {z : C'.Framed} {d e : D.Stone}

private lemma cut (hx : a.Pinned x d) (hz : a.Pinned z e)
    (n : p.price z.strings e < p.price x.strings d) :
    ∃ δ, 0 < δ ∧ δ ≤ s ∧
      ¬CrossNear (.const δ) x.strings z.strings ∧
      CrossNear (.const (a.r * δ)) x.strings p.y := by
  obtain ⟨u,lo,hi⟩ := exists_between n
  have hu := (h.toReady.bounds _ _).1.trans_lt lo
  have hc := hi.le.trans (h.toReady.bounds _ _).2
  have g := (h.hit_pinned hx hu hc).mp (h.toReady.hit hu hi)
  let v := u / p.cap
  have hv : 0 < v := div_pos hu h.cap
  have vs : v ≤ 1 := (div_le_one h.cap).mpr hc
  have eq (w) : v * (p.cap * w) = u * w := by rw [← mul_assoc,div_mul_cancel₀ _ h.cap.ne']
  refine ⟨v * s,mul_pos hv h.pos,mul_le_of_le_one_left h.pos.le vs, ?_, g.mono ?_⟩
  · intro c
    refine lo.not_ge (h.toReady.le_price hc ((h.hit_pinned hz hu hc).mpr
      ((c.symm.mono ?_).trans g)))
    exact fun i k => (eq _).ge.trans (mul_le_mul_of_nonneg_left (h.fast i k) hv.le)
  · exact fun i k => (mul_left_comm ..).le.trans
      ((mul_le_mul_of_nonneg_left (h.slow i k) hv.le).trans (eq _).le)

lemma test (hx : a.Pinned x d) (hz : a.Pinned z e)
    (n : p.price x.strings d ≠ p.price z.strings e) :
    ∃ δ, 0 < δ ∧ δ ≤ s ∧
      ¬CrossNear (.const δ) x.strings z.strings ∧
      (CrossNear (.const (a.r * δ)) x.strings p.y ∨
       CrossNear (.const (a.r * δ)) z.strings p.y) := by
  rcases n.lt_or_gt with l|l
  · obtain ⟨_,p,q,r,k⟩ := h.cut hz hx l
    exact ⟨_,p,q,fun e => r e.symm,.inr k⟩
  · obtain ⟨_,p,q,r,k⟩ := h.cut hx hz l
    exact ⟨_,p,q,r,.inl k⟩

end Rides
end Offer

/-- Shallow basin offer. Price is definitionally `b.stoneHeight`. -/
def shallow (b : Basin D S) (F : FieldOver R.toGround) : Offer D (residual S F) :=
  ⟨b.y.radio F, b.w, b.cap, D.plaques.extend b.U⟩

lemma shallow_ready {b : Basin D S} (hc : 0 < b.cap) (hn : b.w.Native) :
    (shallow b F).Ready where
  cap := hc
  native := hn
  stable j _ _ _ hj := by
    change j ∈ (berth (b.y.radio F)).stab at hj
    rw [berth_radio, Coast.mem_stab] at hj
    change CrossNear _ (j • b.y.radio F) (b.y.radio F)
    rw [← Coast.radio_traj,hj]
    exact .refl ..

def deep (w : Well D C) : Offer D C :=
  ⟨w.y,w.w,w.cap,D.plaques.extend w.U⟩

lemma deep_price (w : Well D C) (x : C.Strings) d :
    (deep w).price x d = w.stoneHeight x d := by
  simp only [Offer.price,Offer.Hit,Well.stoneHeight,Well.HitStone,crossNear_iff]; rfl

lemma window_overlap {U V : Set D.D} (hU : U ∈ D.plaques.large) (hV : V ∈ D.plaques.large)
    {j : R.JAll} {d : D.Stone} (hd : d ∈ D.plaques.extend U)
    (hj : op j • d ∈ D.plaques.extend V) : ∃ d ∈ U, op j • d ∈ V := by
  have e := (D.plaques.clopen_extend hU).isOpen.inter
    ((D.plaques.clopen_extend hV).isOpen.preimage (continuous_const_smul (op j)))
  obtain ⟨q,hq,hq'⟩ := D.plaques.denseRange_diagram.exists_mem_open e ⟨d,hd,hj⟩
  exact ⟨q,by rwa [← D.plaques.diagram_preimage_extend hU],
    by rwa [← D.plaques.diagram_preimage_extend hV,Set.mem_preimage,Plaques.diagram_smul]⟩

lemma deep_ready {w : Well D C} (h : w.Valid) : (deep w).Ready where
  cap := h.cap_pos
  native := h.native
  stable j {d} hd hj eq := by
    apply Near.crossNear
    refine h.stable _ (by_contra fun n => ?_)
    have f : berth (j • w.y) = berth w.y := (berth_smul ..).trans ((Coast.mem_stab ..).mp eq)
    obtain ⟨u,hu,hy⟩ := (eventually_mem_nhdsWithin.and (eventually_cross f)).exists
    have red : j ∈ w.redStab := ⟨u,hu,hy.near⟩
    obtain ⟨q,hq,hq'⟩ := window_overlap h.large h.large hd hj
    exact Set.disjoint_left.mp (h.independent j ⟨red,n⟩) hq hq'

end Watermark

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
