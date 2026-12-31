module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SageSurvey
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Odometer
public import OAI.NumberTheory.Langlands.LatticeModifications.Tumble

/-! ## The kick matches paths, pivots, and clutches -/

@[expose] public noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Profile uAtlas isoJet

variable {R : Roster} {S : Shape R} {A : R.Alg} [PerfectRing A R.p]
  {x : S.atlas ⊤ A} {i : R.I} {m m' : ℕ∞}
  {u v : List (Step R.n R.E)}

lemma Survey.cyclic {z : uAtlas R.p R.k R.σ u m A} (hz : S.Survey x i z)
    (j : ℕ) (hj : j ≤ (S.profile i).word.length) :
    z.path.v j = R.station (S.cyclic x i j) := by
  let a : (S.profile i).Vertex := ⟨j,by omega⟩
  refine (hz.vertex a).trans ?_
  by_cases h : a.val = 0 ∧ 0 < (S.profile i).word.length
  · rw [show j = 0 from h.1,show a = 0 from Fin.ext h.1,
      columns,VertexData.travel_zero,cyclic_zero _ _ _ h.2,
      ← map_inv,←R.station_F,heel,←map_inv,R.station_int,
      latSpace.F_std,R.station_one]
  · exact congrArg _ (S.cyclic_travel x i a h).symm

namespace Rotor

variable {r : S.Rotor} (d : (r.wheel i).Ahead u v)
    (e : Room v m' m)
    {z : uAtlas R.p R.k R.σ (u ++ v) m A}
    (hz : S.Survey x i z)

include d hz

local notation "zz" => Space.Hom.app (rotate R.p R.k R.σ u v e) z
local notation "kickG" => ghostGauge.rat (S.kick x i u.length)

lemma kick_base :
    (latSpace.ghostAc ..).act kickG (zz).base = latSpace.std R.p R.n R.E A := by
  erw [rotate_base_ofGauge _ _ hz.clutch,Path.right_src,
    hz.cyclic _ (by rw [src_len d]; omega),←map_inv,
    ←R.station_mul,←R.station_mul,kick,mul_assoc,mul_inv_cancel_left,
    pivot,mul_inv_rev,inv_mul_cancel_right,heel,←map_inv,R.station_int]

variable {z' : uAtlas R.p R.k R.σ (v.map (Step.map R.σ) ++ u) m' A}
  (hz' : r.dst.Survey ((r.matrix ⊤).app x) i z')

include hz'

private lemma new_path (j) (hj : j ≤ v.length + u.length) :
    ((chain.ghostAc ..).act ((ghostGauge.F _ _ _ 1 R.σ).app kickG) (zz).path).v j =
      z'.path.v j := by
  rw [chain.ghost_v,R.rat_shift,hz'.cyclic _ (by rwa [dst_len,src_len d,Nat.add_comm])]
  rcases lt_or_ge j v.length with hv|hv
  · have h := Path.left_v (zz).path j
    rw [List.length_map,min_eq_left hv.le] at h
    erw [←h,rotate_left,chain.F_app_v,turn_ofGauge _ _ hz.clutch,chain.ghost_v,Path.right_v,
      hz.cyclic _ (by rw [src_len d];omega),←map_inv,←R.station_mul,R.station_F,
      ←R.station_mul,cyclic_suffix x d (by rw [src_len d]; omega) _ hv.le,← map_mul]
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hv
    have h := Path.right_v (zz).path a
    rw [List.length_map] at h
    erw [←h,rotate_right,Path.left_v,min_eq_left (by omega),
      hz.cyclic _ (by rw [src_len d]; omega),←R.station_mul,cyclic_prefix x d _ (by omega)]

lemma kick_rotate {s : ℕ∞} (k : Room (v.map (Step.map R.σ) ++ u) m' s) (hs) :
    move k (ofGauge s (zz).base kickG) zz hs = z' := by
  apply returnLeg.ext
  · rw [base_move,tgt_ofGauge,kick_base d e hz,hz'.base]
  · rw [path_move_ofGauge _ _ _ rfl]
    exact Path.ext_of_le fun j hj => new_path d e hz hz' j (by simpa using hj)
  · rw [clutch_move_ofGauge _ _ _ rfl (rotate_clutch_ofGauge _ _ hz.clutch),
        tgt_ofGauge,kick_base d e hz,hz'.clutch,hz'.base,R.rat_shift,
        trip_kick x d,map_mul,map_mul,map_inv]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor

/-! ## Kick precision: work backwards along suffix; lose two per leg -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Profile _root_.OAI.NumberTheory.Langlands.Witt

namespace Roster

variable (R : Roster) {A : R.Alg} [PerfectRing A R.p] {l : ℕ∞}

local notation "std" => latSpace.std R.p R.n R.E A

def Rings (l : ℕ∞) (g g' : R.RatGauge A) : Prop :=
  latSpace.SameJet l std (ghostGauge.rat g) (ghostGauge.rat g')

lemma rings_int {g g' : Gauge R.n R.E (R.Jet ⊤ A)}
    (e : Gauge.map (JetRing.lower (le_top : l ≤ ⊤)) g =
      Gauge.map (JetRing.lower le_top) g') :
    R.Rings l (Gauge.map (R.jetRat A) g) (Gauge.map (R.jetRat A) g') := by
  let q := core.proj R.p A
  have tr (v : Gauge R.n R.E (R.Jet ⊤ A)) :
      Gauge.trunc l (Gauge.map (R.unjet A) v) =
        Gauge.map (JetRing.map q.hom.toRingHom) (Gauge.map (JetRing.lower le_top) v) := by
    refine congrArg (fun z => Gauge.map z v)
      (show JetRing.of.comp (R.unjet A) =
        (JetRing.map q.hom.toRingHom).comp (JetRing.lower (le_top : l ≤ ⊤)) from ?_)
    apply RingHom.ext; intro a
    obtain ⟨w,rfl⟩ := JetRing.of_surjective a
    rw [RingHom.comp_apply, R.unjet_of,RingHom.comp_apply,JetRing.lower_of,JetRing.map_of]
  have rg (v : Gauge R.n R.E (R.Jet ⊤ A)) :
      ghostGauge.rat (Gauge.map (R.jetRat A) v) =
        ghostGauge.pt (Gauge.map (algebraMap _ _) (Gauge.map (R.unjet A) v)) := by
    rw [IsScalarTower.algebraMap_eq _ (Laurent R.p A) _]; rfl
  rw [Rings,←Lats.pt_std,rg,rg,latSpace.sameJet_pt,Lats.sameJet_witt,tr,tr,e]

variable {R} {b b' : R.RatGauge A}

lemma Rings.lower (h : R.Rings l b b') {k} (hk : k ≤ l) : R.Rings k b b' :=
  latSpace.SameJet.lower h hk

lemma Rings.mul_int (h : R.Rings l b b')
    {g g' : Gauge R.n R.E (R.Jet ⊤ A)}
    (e : R.Rings l (Gauge.map (R.jetRat A) g) (Gauge.map (R.jetRat A) g')) :
    R.Rings l (b * Gauge.map (R.jetRat A) g) (b' * Gauge.map (R.jetRat A) g') := by
  rw [Rings,map_mul,map_mul]
  apply latSpace.SameJet.mul e
  rwa [← station,station_int]

lemma Rings.mul_diag (h : R.Rings (l+1+1) b b') (s : Step R.n R.E) :
    R.Rings l (b * (s.diag (Laurent.pu ..))⁻¹) (b' * (s.diag (Laurent.pu ..))⁻¹) := by
  have nw : Within 1 (R.station (s.diag (Laurent.pu ..))⁻¹) std := by
    rw [station_pt, ← Lats.pt_std]
    apply latSpace.Edge.near (s:=s)
    apply Lats.Edge.pt
    rw [← Lats.ofFrame_one, map_inv,Gauge.ghost,s.map_diag,
        show Units.map _ (Laurent.pu ..) = Lat.power _ _ 1 from
          Units.ext ((map_natCast (algebraMap (Laurent R.p A) _) _).trans Lat.power_one.symm)]
    simpa only [inv_mul_cancel] using Lats.edge_ofFrame s (s.diag (Lat.power R.p A 1))⁻¹
  rw [Rings,map_mul,map_mul]
  exact latSpace.SameJet.mul rfl (latSpace.SameJet.nearby h nw.symm le_rfl)
end Roster

namespace Shape

variable {R : Roster} {S : Shape R} {A : R.Alg} [PerfectRing A R.p]
    {l : ℕ∞} {x y : S.atlas ⊤ A} (i : R.I)
    (e : (S.forget (le_top : l ≤ ⊤)).app x = (S.forget le_top).app y)

include e

omit [PerfectRing A R.p] in
private lemma last_eq :
    Gauge.map (JetRing.lower (le_top : l ≤ ⊤)) (x i).last =
      Gauge.map (JetRing.lower le_top) (y i).last :=
  congrArg (fun z => (z i).last) e

omit [PerfectRing A R.p] in
private lemma combined_eq (j) :
    Gauge.map (JetRing.lower (le_top : l ≤ ⊤)) ((x i).combined R.σ (R.psi ⊤ A) j) =
    Gauge.map (JetRing.lower le_top) ((y i).combined R.σ (R.psi ⊤ A) j) := by
  have hf : ∀ t, JetRing.lower (le_top : l ≤ ⊤) (R.psi ⊤ A t) =
      R.psi l A (JetRing.lower le_top t) :=
    RingHom.congr_fun (R.lower_twist ..)
  rw [← VertexData.combined_map _ _ _ _ hf, ← VertexData.combined_map _ _ _ _ hf]
  exact congrArg (fun z => (z i).combined R.σ (R.psi l A) j) e

omit e [PerfectRing A R.p] in
private lemma tail_tick (j : (S.profile i).Leg) :
    (S.trip x i)⁻¹ * S.cyclic x i j.val =
     (S.trip x i)⁻¹ * S.cyclic x i (j.val+1) * (S.tick x i j)⁻¹ := by
  rw [mul_assoc,S.tick_eq,mul_inv_cancel_right]

private lemma tail_congr {s : ℕ∞} {a b : ℕ}
    (ha : a + b = (S.profile i).word.length)
    (hs : s+b+b ≤ l) :
    R.Rings s ((S.trip x i)⁻¹ * S.cyclic x i a) ((S.trip y i)⁻¹ * S.cyclic y i a) := by
  induction b generalizing a s with
  | zero =>
    rw [Nat.add_zero] at ha
    rw [ha,← cyclic_trip,← cyclic_trip,mul_inv_rev,mul_inv_rev,
      inv_mul_cancel_right,inv_mul_cancel_right,heel,heel,←map_inv,←map_inv]
    exact (R.rings_int (by rw [map_inv,map_inv,last_eq i e])).lower (by simpa using hs)
  | succ b ih =>
    let j : (S.profile i).Leg := ⟨a,by omega⟩
    have h := ih (s := s+1+1) (a := a+1) (by omega) (by
      apply le_trans _ hs
      simp only [Nat.cast_add,Nat.cast_one]; exact le_of_eq (by ac_rfl))
    change R.Rings s (_ * S.cyclic _ _ j.val) (_ * S.cyclic _ _ j.val)
    rw [tail_tick,tail_tick,tick,tick,mul_inv_rev,mul_inv_rev,
      ← mul_assoc,←map_inv,←map_inv]
    simpa only [mul_assoc] using
      (h.mul_diag ((S.profile i).step (.inl j))).mul_int
        ((R.rings_int (g:=((x i).combined R.σ _ j)⁻¹)
          (by rw [map_inv,map_inv,combined_eq i e])).lower
            (le_self_add.trans (le_self_add.trans hs)))

lemma kick_congr {s : ℕ∞} {a b : ℕ}
    (ha : a + b = (S.profile i).word.length)
    (hs : s+b+b ≤ l) :
    R.Rings s (S.kick x i a)⁻¹ (S.kick y i a)⁻¹ := by
  have t := (tail_congr i e ha hs).mul_int
    ((R.rings_int (last_eq i e)).lower (le_self_add.trans (le_self_add.trans hs)))
  simpa only [kick,pivot,mul_inv_rev,inv_inv,mul_assoc,heel] using t
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
