module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mount
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Blend
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.AG.SpaceResidue

@[expose] public noncomputable section

/-!
## Radial — Centering the disc

Assembly with the radial well cap. Through the displacement-ray
depth `u`, held at a rate small enough to ease the later payout
at an endpoint. Clearance only needs to check transverse
stiffness on the *left*.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link
open AG Space Wall Shape Triangle _root_.CategoryTheory

attribute [local instance_reducible] Roster.duo

variable {R : Roster} {S : Shape R}

def Dives (A : ValEnv R.k) (z : R.meadow S.Rung A.R) (t : ℝ) : Prop :=
  ∀ j i, cell z j i ≠ 0 → t ≤ A.val (A.ι (cell z j i))

section
variable (A : ValEnv R.k) (z : R.meadow S.Rung A.R)

lemma le_sounding {t r : ℝ} (j : S.Panel) :
    t ≤ sounding A z j r ↔
      t ≤ r ∧ ∀ i, cell z j i ≠ 0 → t ≤ A.val (A.ι (cell z j i)) := by
  constructor
  · intro h
    refine ⟨h.trans (sounding_le_cap ..),fun i n => ?_⟩
    have l := h.trans (sounding_le_cell _ _ _ _ i)
    rw [trill.ne _ n,one_mul,le_min_iff] at l
    exact l.2
  · rintro ⟨tr,k⟩
    apply Finset.le_inf'
    rintro (_|i) _
    · exact tr
    · change t ≤ trill _ _ _ _
      rcases eq_or_ne (cell z j i) 0 with e|e
      · rwa [e,trill.zero]
      rw [trill.ne _ e,one_mul]
      exact le_min tr (k i e)

def radial (r : ℝ) :=
  Finset.univ.inf' Finset.univ_nonempty fun j : Option S.Panel =>
    j.elim r (fun i => sounding A z i r)

lemma le_radial {t r : ℝ} : t ≤ radial A z r ↔ t ≤ r ∧ Dives A z t := by
  unfold radial
  rw [Finset.le_inf'_iff]
  simpa [le_sounding,Dives,Option.forall] using
    (show (t ≤ r ∧ ∀ j : S.Panel, t ≤ r ∧
      ∀ i, cell z j i ≠ 0 → t ≤ A.val (A.ι (cell z j i))) ↔ t ≤ r ∧ Dives A z t from
      ⟨fun h => ⟨h.1,fun i => (h.2 i).2⟩,fun h => ⟨h.1,fun i => ⟨h.1,h.2 i⟩⟩⟩)

variable {A z} {t : ℝ}

lemma Dives.zero : Dives A z 0 :=
  fun _ _ n => A.val_nonneg (mt A.ι_eq_zero.mp n)

lemma Dives.mono {r} (h : Dives A z r) (le : t ≤ r) : Dives A z t :=
  fun _ _ n => le.trans (h _ _ n)

lemma Dives.foot (pos : 0 < t) (h : Dives A z t) : A.center z = Triangle.foot S := by
  let p := IsLocalRing.closedPoint A.R
  obtain ⟨B, _, f, hf⟩ := exists_perfect_homeomorph R.p (residueAlg p)
  obtain ⟨q,hq⟩ := hf.surjective ⊥
  have zero : (R.meadow S.Rung).map f ((R.meadow S.Rung).map (toResidue p) z) =
      (fun _ => 0) := by
    rw [← Space.map_comp]
    funext i
    apply (ConcreteCategory.bijective_of_isIso (core.proj R.p B)).injective
    rw [map_zero]
    refine (congrArg (fun g => g.hom (z i)) (core.map_proj R.p (toResidue p ≫ f))).trans ?_
    obtain ⟨⟨i,j,k⟩,rfl⟩ := bijective_toRung.surjective i
    change f (toResidue p (cell z ⟨i,j⟩ k)) = 0
    have mem : cell z ⟨i,j⟩ k ∈ (primeMap (toResidue p) ⊥).asIdeal := by
      rw [primeMap_toResidue]
      intro unit
      exact pos.not_ge ((h _ _ unit.ne_zero).trans_eq (A.val_isUnit unit))
    rw [show toResidue p _ = 0 from mem, map_zero]
  change point z p = _
  rw [← point_toResidue,← hq,← point_map,zero]
  have e := (at_foot (S:=S) (K:=R.k) (fun _ => 0)).mpr rfl
  have low : (R.meadow S.Rung).map (fromBase B) (Axle.zero S) = fun _ => 0 :=
    funext fun _ => map_zero _
  rw [← low,point_map, Subsingleton.elim (primeMap _ _) ⊥]
  exact e

end


lemma radial_green (R : Roster) {S : Shape R}
    {X : Space R.k} {G : GD X} {t : Parameter G}
    (z : X ⟶ R.meadow S.Rung) {r} (e : Till.Cash r) :
    Green (fun x : t.Touch => radial x.A (z.app x.x) r) := by
  refine Green.lowest (f := fun (j : Option S.Panel) (x : t.Touch) =>
    j.elim r (fun i => sounding x.A (z.app x.x) i r)) ?_
  rintro (_|j)
  · exact Green.const e
  · exact sounding_green _ _ (Green.const e)

variable {O : Layer S} [IsIso O.forget]

namespace Spin

def z (a : Spin S) : Bool → R.meadow S.Rung a.A.R :=
  fun c => (half S c).app a.x.2

def radius (a : Spin S) (u : ℝ) :=
  min (radial (S:=S) a.A (a.z false) u)
      (radial (S:=S) a.A (a.z true) u)

lemma le_radius {a : Spin S} {u t} : t ≤ radius a u ↔
    t ≤ u ∧ ∀ c, Dives (S:=S) a.A (a.z c) t := by
  rw [radius,le_min_iff,le_radial,le_radial,Bool.forall_bool]
  tauto

lemma radius_foot {a : Spin S} {u} (pos : 0 < radius a u) :
    a.A.center a.x.2 = Triangle.foot S.duo :=
  to_foot (p:=a.A.center a.x.2) (S:=S) fun c => ((le_radius.mp le_rfl).2 c).foot pos

end Spin

namespace Disc

def trace (b : Badge S R.home) (O : Layer S) [IsIso O.forget] : Barrel S ⟶ O.space :=
  prod.lift prod.fst (prod.snd ≫ half S false ≫ riser (b.low O.level)) ≫ inv O.forget


lemma trace_forget (b : Badge S R.home) {A : R.Alg} (x : Barrel S A) :
    O.forget.app ((trace b O).app x) =
      (x.1, (riser (b.low O.level)).app ((half S false).app x.2)) := by
  rw [← Space.comp_app,trace,Category.assoc,IsIso.inv_hom_id,Category.comp_id]; rfl

def wheel (O : Layer S) [IsIso O.forget] (b : Badge S R.home) (u g : ℝ) : Disc O where
  point := trace b O
  change_ := prod.snd ≫ half S true
  cap a := g * (Spin.radius a u / u)
  param_ _ := congrArg Prod.fst (trace_forget (O:=O) b _)

variable (b : Badge S R.home) {u g : ℝ}

lemma wheel_mounted : (wheel O b u g).Mounted b where
  base _ := congrArg Prod.snd (trace_forget (O:=O) b _)
  step _ := rfl

lemma wheel_valid (p : 0 < u) (h : 0 ≤ g) (cu : Till.Cash u) (cg : Till.Cash g) :
    (wheel O b u g).Valid where
  green := Green.mul cg h (Green.div
    (Green.clip (radial_green R (prod.snd ≫ half S false) cu)
      (radial_green R (prod.snd ≫ half S true) cu)) cu p.le)
  nonneg _ := mul_nonneg h (div_nonneg (Spin.le_radius.mpr ⟨p.le,fun _ => Dives.zero⟩) p.le)
  pinned _ pos := Spin.radius_foot
    ((div_pos_iff_of_pos_right p).mp (pos_of_mul_pos_right pos h))

end Disc

end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## Bearing — Bearing of a wheel

Stiffness estimate on one draw: close passage at a terminal
of the loom forces the transverse coordinates deep. For
parameters chosen after knowing stiffness, this makes the cap
clear the cash zone.

Stiffness here is an input.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link
open AG Space Wall Axle Shape Triangle _root_.CategoryTheory

attribute [local instance_reducible] Roster.duo

variable {R : Roster} {S : Shape R} {O : Layer S} {f : Fan S}
  {w : f.Wrap} {h : (1 : ℕ∞) ≤ O.level} [IsIso O.forget]

abbrev cockpit (b : Badge S R.home) (a : Spin S) (y : S.sailSpace a.A.R) :
    (w.sailModel O h).farm.param.Touch :=
  (Disc.wheel O b 1 1).sail w h a y

variable {J C I : Type}

def Stiff (m : Bean (w.sailModel O h).farm.param.Touch (Option S.Panel) I)
    (b : Badge S R.home) (c : ℝ) : Prop :=
  ∀ n, m.F.dim n = 0 → ∀ a : Spin S, a.A.center a.x.2 = Triangle.foot S.duo →
    ∀ y, Dives (S:=S) a.A (Spin.z a false) (c * m.reach (cockpit b a y) n)

namespace Dialect

structure Bearing (D : Dialect J C S.Panel I) (f : Fan S) (P c g γ : ℝ) : Prop where
  slim : 0 ≤ c
  stiff (i : I) : γ ≤ c * (P * D.T none i)
  through (j) : γ ≤ f.speed j * (D.D - 1)
  small : γ ≤ 1
  gas : 0 ≤ g
  cash : Till.Cash g
  slope : D.offset + 3*D.unit ≤ g * γ

end Dialect

namespace Wax.Ready

lemma clearance [LinearOrder J] [Fintype J] [Nonempty J]
    [LinearOrder C] [Fintype C] [Nonempty C]
    [LinearOrder I] [Fintype I] [Nonempty I]
    {D : Dialect J C S.Panel I} {v : Wax w h D} (r : v.Ready)
    {b : Badge S R.home} {c g γ}
    (stiff : Stiff v.m b c) (bear : D.Bearing f v.P c g γ) :
    v.Clearance (Disc.wheel O b v.u g) := by
  have p := r.clean.trial.money
  refine ⟨r,Disc.wheel_valid b p bear.gas r.clean.rat bear.cash,?_⟩
  intro a y foot s ring t hit
  obtain ⟨n,nd,-,hn⟩ := r.clean.ready r.law
    (z := cockpit b a y) (b := t) hit
  refine bear.slope.trans (mul_le_mul_of_nonneg_left
    ((le_div_iff₀ p).mpr ?_) bear.gas)
  rw [Spin.le_radius]
  refine ⟨mul_le_of_le_one_left p.le bear.small,?_⟩
  rintro (_|_)
  · refine (stiff n nd a foot y).mono
      ((mul_le_mul_of_nonneg_right (bear.stiff (v.m.F.idx n)) p.le).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hn none) bear.slim
  · intro j
    have h : D.D - 1 ≤ D.clip f v.u a.A (Spin.z a true) j / (f.speed j * v.u) :=
      by rw [sub_eq_add_neg, add_comm]; exact le_sub_iff_add_le.mp (ring j).1
    refine ((le_sounding (S:=S) a.A _ _).mp
      ((mul_le_mul_of_nonneg_right (bear.through j) p.le).trans
        (show _ ≤ D.clip f v.u a.A (Spin.z a true) j from ?_))).2
    rw [mul_comm _ (D.D - 1), mul_assoc]
    exact (le_div_iff₀ (mul_pos (fan_pos ..) p)).mp h

end Wax.Ready
end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## Ruler — Rulers around the draft depth

A ruler outlines three levels: entrance, center, clearance. It
also declares a margin b. Through the entire window the post lattice
on any panel can be used to read its own depth.

Thus in a pairing the gated depth (`soon`) is the same. If on-box
for one, all readings agree and transfer the angle test for blending.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open Wall Shape Scene _root_.CategoryTheory

variable {R : Roster} {S : Shape R}
    {F : FieldOver R.toGround}
    {J C I : Type} (s : Spring F)

lemma Flows.mono {d : S.Depths} {t t' j} (h : Flows d t j) (e : t' ≤ t) : Flows d t' j := by
  rcases j with ⟨i,j|j⟩
  · exact e.trans h
  · trivial

namespace Dialect

variable (D : Dialect J C S.Panel I) (f : Fan S)

def range (u t : ℝ) : S.Depths := f.depths ((D.D + t)*u)

lemma outlet_range (u t) (j : S.Panel) :
    outlet (D.range f u t) j = (D.D+t)*(f.speed j*u) := by
  rw [outlet,range,f.depths_out _ j]
  ring

lemma field_mono {u} (h : 0 < u) : Monotone (D.range f u) :=
  fun _ _ e => f.depths_mono (mul_le_mul_of_nonneg_right (by gcongr) h.le)

lemma range_native {u t} (h : 0 < u) (k : -D.D < t) : (D.range f u t).Native :=
  f.depths_native (mul_pos (by linarith only [k]) h)

def clearance := 12/D.a + 1

lemma clearance_pos : 0 < D.clearance :=
  add_pos (div_pos (by norm_num) D.common) zero_lt_one

structure Ruler (u b r : ℝ) : Prop where
  margin : 0 ≤ b
  slip : b ≤ r
  pos : 0 < r
  tiny : 0 < u
  entrance : -D.D < -12
  depth : D.clearance ≤ D.D
  below : Depths.const b ≤ D.range f u (-12)
  above : D.range f u D.clearance ≤ Depths.const (r-b)
  flow (j) : Flows (D.range f u (-12)) (outlet (D.range f u D.clearance) j + b) j

variable {D f} {u : ℝ}
    {x y : Slide S F} {δ : R.meadow S.Rung F.ring}

/-- z at a physical leap. -/
abbrev stepZ (D : Dialect J C S.Panel I) (f : Fan S) (u : ℝ)
    (s : Spring F) (δ : R.meadow S.Rung F.ring) :=
  D.z f u s.env δ

lemma le_stepZ {t} (h : 0 < u) (k : t ≤ D.D) (j) :
    t ≤ D.stepZ f u s δ j ↔ s.Deep δ (outlet (D.range f u t) j) j := by
  have w := mul_pos (fan_pos f j) h
  erw [stepZ,z,le_sub_iff_add_le,le_div_iff₀ w,add_comm t,clip,
    le_sounding,outlet_range,and_iff_right
      (mul_le_mul_of_nonneg_right (by linarith only [k]) w.le)]
  rfl

lemma range_gate (l : Leap x y δ) {t} (h : 0 < u) (p : -D.D < t) (k : t ≤ D.D) :
    s.Along x y (D.range f u t) ↔ ∀ j, t ≤ D.stepZ f u s δ j := by
  simp_rw [l.knot s (range_native _ _ h p),le_stepZ s h k]

namespace Ruler
variable {b r} (g : D.Ruler f u b r)

include g

lemma cover {t} (k : t ≤ D.clearance) : D.range f u t ≤ Depths.const r :=
  (D.field_mono f g.tiny k).trans
    (g.above.trans (Depths.const_mono (sub_le_self _ g.margin)))

lemma flows {t} (k : t ≤ D.clearance) (j) :
    Flows (D.range f u (-12)) (outlet (D.range f u t) j + b) j :=
  (g.flow j).mono (add_le_add (D.field_mono f g.tiny k ..) le_rfl)

set_option backward.isDefEq.respectTransparency.types false in
omit g in
private lemma le_soon (z : S.Panel → ℝ) (t) :
    t ≤ Simplex.soon z ↔ t ≤ 0 ∧ ∀ j, t ≤ z j := by
  simp [Simplex.soon,Option.forall,Simplex.read]

variable {s} {x' y' : Slide S F} {δ' : R.meadow S.Rung F.ring}
    (p : Pairing s x y x' y' r) (l : Leap x y δ) (l' : Leap x' y' δ')

include p l l'

lemma early :
    Simplex.soon (D.stepZ f u s δ) = Simplex.soon (D.stepZ f u s δ') := by
  refine eq_of_forall_le_iff fun t => ?_
  rw [le_soon,le_soon]
  refine and_congr_right fun t0 => ?_
  have k := t0.trans D.clearance_pos.le
  rcases le_or_gt t (-D.D) with low|hi
  · have lo := z_mem D f s.env (u:=u)
    have w := D.clearance_pos.le.trans g.depth
    exact iff_of_true (fun j => low.trans (lo δ g.tiny w j).1)
      (fun j => low.trans (lo δ' g.tiny w j).1)
  · rw [← range_gate s l g.tiny hi (k.trans g.depth),
      ← range_gate s l' g.tiny hi (k.trans g.depth)]
    exact p.down (g.cover k)

lemma channel (box : ∀ j, D.stepZ f u s δ j ∈ Set.Ico (-12) D.clearance) :
    D.stepZ f u s δ = D.stepZ f u s δ' ∧
    ∀ j,
      let t := outlet (D.range f u (D.stepZ f u s δ j)) j
      b ≤ t ∧ t+b ≤ r ∧ Coset.Close (F.depth ((t+b)*s.v)) (x.tilt δ j) (x'.tilt δ' j) := by
  have h : -12 ≤ D.clearance := (by norm_num : (-12:ℝ) ≤ 0).trans D.clearance_pos.le
  have a := (range_gate s l g.tiny g.entrance (h.trans g.depth)).mpr fun j => (box j).1
  have read := p.reads l l' (g.cover h) (range_native _ _ g.tiny g.entrance) a
  constructor
  · funext j
    have e (t) (k : t ≤ D.clearance) : t ≤ D.stepZ f u s δ j ↔ t ≤ D.stepZ f u s δ' j := by
      simp_rw [le_stepZ s g.tiny (k.trans g.depth)]
      exact (read j ((g.flows k j).mono (le_add_of_nonneg_right g.margin)) (g.cover k ..)).2
    refine le_antisymm ((e _ (box j).2.le).mp le_rfl) ?_
    have q := lt_of_not_ge (mt (e _ le_rfl).mpr (box j).2.not_ge)
    exact (e _ q.le).mpr le_rfl
  · intro j t
    have k := (box j).2.le
    have lo := D.field_mono f g.tiny (box j).1
    have u : t+b ≤ r :=
      (le_sub_iff_add_le).mp ((D.field_mono f g.tiny k ..).trans (g.above ..))
    exact ⟨(g.below.trans lo ..),u,(read j (g.flows k j) u).1⟩

end Ruler

lemma outlet_exact [HarnessLaw S] {y : S.sailSpace F.ring} (e : Bridle y δ)
    (h : 0 < u) (j) (k : D.stepZ f u s δ j < D.D) :
    e.m j ≠ 0 ∧ s.vl (e.m j) = outlet (D.range f u (D.stepZ f u s δ j)) j := by
  obtain ⟨a,q⟩ := clip_true e h k
  exact ⟨a,q.symm.trans (by
    erw [outlet_range,stepZ,z,add_sub_cancel,
      div_mul_cancel₀ _ (mul_pos (fan_pos ..) h).ne'])⟩

end Dialect
end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## Tone — Playing with paired readings

If two leaps with equal caps are paired (through the spring level;
only ask this above shoulder), they play the same.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open Wall Shape Scene _root_.CategoryTheory

variable {R : Roster} {S : Shape R}
    {F : FieldOver R.toGround}
    {s : Spring F}

namespace Wax

variable {J C I : Type} [LinearOrder J] [LinearOrder C] [Fintype J] [Fintype C]
    [Nonempty C]
    {O : Layer S} [IsIso O.forget] {f : Fan S} {w : f.Wrap} {h : (1:ℕ∞) ≤ O.level}
    {D : Dialect J C S.Panel I}

def tone (v : Wax w h D) (s : Spring F)
    (x : Slide S F) (δ : R.meadow S.Rung F.ring) (e : S.sailSpace F.ring) (cap : ℝ) :=
  D.say f v.u s.env δ cap (v.pitch s x.pilot.data e)

structure Playful (v : Wax w h D) (b : ℝ) : Prop where
  drive : v.Drive
  dust : v.Dust b
  ruler : D.Ruler f v.u b (1/4)

namespace Playful

variable {v : Wax w h D} {b} (g : v.Playful b)
    {x y x' y' : Slide S F} {δ δ'} (l : Leap x y δ) (l' : Leap x' y' δ')
    {e e' : S.sailSpace F.ring} (m : Bridle e δ) (m' : Bridle e' δ')
    {c : ℝ} [HarnessLaw S]

include g l l' m m'

lemma wide (p : Pairing s x y x' y' (1/4)) :
    let a := v.tone s x δ e c
    let a' := v.tone s x' δ' e' c
    a.box D → a.z = a'.z ∧ (a.grid D).Through (a'.grid D) D.τ := by
  intro a a' box
  have h (j) : D.stepZ f v.u s δ j < D.clearance :=
    lt_of_le_of_lt (box j).2 (lt_add_one _)
  obtain ⟨eq,tilt⟩ := g.ruler.channel p l l' fun j => ⟨(box j).1,h j⟩
  change _ ∧ (v.grille s x.pilot.data e a.z).Through
    (v.grille s x'.pilot.data e' (D.stepZ _ _ _ δ')) D.τ
  rw [← eq]
  have k j := (h j).trans_le g.ruler.depth
  have lo j := Dialect.outlet_exact s m g.ruler.tiny _ (k j)
  refine ⟨eq, blend s g.dust g.drive g.ruler.pos g.ruler.slip p.left m m' ?_ ?_ _⟩
  · intro j
    obtain ⟨n,q⟩ := Dialect.outlet_exact s m' g.ruler.tiny j (eq ▸ k j)
    rw [← eq] at q
    exact ⟨(lo j).1,n,(lo j).2.trans q.symm⟩
  · intro j
    rw [(lo j).2]
    exact ⟨(tilt j).1, _,(tilt j).2.1,le_rfl,(tilt j).2.2⟩

lemma tuned (fit : D.Fit) (p : D.shoulder ≤ c → Pairing s x y x' y' (1/4)) :
    let a := v.tone s x δ e c
    let a' := v.tone s x' δ' e' c
    a.Good D → a'.Good D → a.sounds D = a'.sounds D := by
  intro a a' u u'
  refine Speech.Echo.eq fit u u' ⟨?_,?_⟩
  · unfold Speech.floor
    rcases le_total c D.shoulder with k|k
    · exact (min_eq_right (k.trans (u.gate_high fit))).trans
        (min_eq_right (k.trans (u'.gate_high fit))).symm
    · have h : Simplex.soon a.z = Simplex.soon a'.z := g.ruler.early (p k) l l'
      unfold Speech.gate Simplex.gate
      rw [h]; rfl
  · rintro (k|k)
    · exact g.wide l l' m m' (p k.1) k.2
    · obtain ⟨n,t⟩ := g.wide l' l m' m (p k.1).symm k.2
      exact ⟨n.symm,t.symm⟩

end Playful
end Wax
end OAI.NumberTheory.Langlands.LatticeModifications.Link
