module
public import OAI.NumberTheory.ShaFiniteness.Gauge.SplitGain
public import OAI.NumberTheory.ShaFiniteness.Gauge.Selector
public import OAI.NumberTheory.ShaFiniteness.Gauge.Proof
public import OAI.NumberTheory.ShaFiniteness.Gauge.Ramp

/-!
# Gain comparison via extra row blocks
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Cabinet
open Filter OAI.NumberTheory.RankCircuits NSA Growth

set_option synthInstance.maxSize 4096

open Tower Gauge
variable {D : Script} (C : Cabinet D) (s : C.menu) (u : FinPlace D.K)
local notation "P" => C.slot s

def gIso (g : Gauge D) : (P).loc u ≅ₜ (P).loc u where
  hom := (P).hot u (g.G 0)
  inv := (P).hot u g.B
  left x := by
    rw [← Hom.mul_apply, ← (P).hot_mul g.Bgood.rat (g.Ggood 0).rat,
      g.BG, (P).hot_one, Hom.one_apply]
  right x := by
    rw [← Hom.mul_apply, ← (P).hot_mul (g.Ggood 0).rat g.Bgood.rat,
      g.GB, (P).hot_one, Hom.one_apply]

theorem pull_gain (g : Gauge D) (X L) :
    ((P).red u (((P).act (g.G 0)).map X)).idx ((P).enf u) L =
      ((P).red u X).idx ((P).enf u) ((C.gIso s u g).symm.lat L) := by
  let e := C.gIso s u g
  have a : e.lat ((P).enf u) = (P).enf u :=
    e.lat_eq ((C.full s).sends_enf_good (g.Ggood 0) u)
      ((C.full s).sends_enf_good g.Bgood u)
  have b : e.sub ((P).red u X) = (P).red u (((P).act (g.G 0)).map X) := by
    apply e.sub_eq ((P).carries u (g.Ggood 0).rat le_rfl)
    apply (P).carries u g.Bgood.rat
    rw [← Stage.Obj.Hom.mul_map, ← (P).act_mul g.Bgood.rat (g.Ggood 0).rat,
      g.BG, (P).act_one, Stage.Obj.Hom.one_map]
  rw [← e.idx_sub ((P).red u X), a,b,e.lat_lat_symm]

theorem hot_on_red_map {T A B : D.Bop} (ht : T.Rat) (ha : A.Rat) (hb : B.Rat)
    (e : A * T = B * T) {X x} (hx : x ∈ (P).red u (((P).act T).map X)) :
    (P).hot u A x = (P).hot u B x := by
  have n : ((P).act (A-B)).map (((P).act T).map X) ≤ ⊥ := by
    rw [← Stage.Obj.Hom.mul_map, ← (P).act_mul (ha.sub hb) ht, sub_mul,e,sub_self,
      (P).act_zero, Stage.Obj.Hom.zero_map]
  have v := (P).carries u (ha.sub hb) n hx
  rw [(P).red_bot, (P).hot_sub u ha hb] at v
  exact sub_eq_zero.mp v

variable {g : Gauge D} (p : g.Pad) (j : Fin p.R)

theorem extra_base {X x} (hx : x ∈ (P).red u (((P).vert (p.proj j)).map X))
    (h : (P).hot u ((p.big j).G 0) x ∈ (P).base u)
    (r : Fin p.R) : (P).hot u (g.G r.val) x ∈ (P).base u := by
  have a := D.rat_lift (p.read_good j r).rat
  have b := ((p.big j).Ggood 0).rat
  rw [← C.hot_on_red_map s u (D.rat_lift (Op.rat_block ..)) (a.mul b)
    (g.Ggood _).rat (p.read_big j r) hx, (P).hot_mul a b, Hom.mul_apply]
  exact C.sends_lift s (p.read_good j r) u h

theorem mem_shrink_read (r : g.Ramp) {X x} (hx : x ∈ (P).red u (((P).vert (p.proj j)).map X))
    (h : (P).hot u ((p.big j).G 0) x ∈ (P).base u) :
    (P).hot u (g.G 0) x ∈ C.shrink s (r.probe g.ok) u := by
  classical
  refine (C.mem_shrink s _).mpr ⟨C.extra_base s u p j hx h 0, ?_⟩
  intro T hT
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hT
  rw [← Hom.mul_apply, ← (P).hot_mul (g.ok.extraGood _).rat (g.Ggood 0).rat,
    Gauge.extra, mul_assoc, g.BG, mul_one]
  exact C.extra_base s u p j hx h ⟨k, lt_of_le_of_lt
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) p.enough⟩

theorem gain_read (r : g.Ramp) (X) :
    (P).gain (C.shrink s (r.probe g.ok)) (((P).act (g.G 0)).map (((P).block p.block j).map X)) ≤
      (P).gain (P).base (((P).act ((p.big j).G 0)).map (((P).block p.block j).map X)) := by
  refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left ?_ (D.wt_pos _).le
  rw [C.pull_gain, C.pull_gain, ← Sub.idx_subLat, ← Sub.idx_subLat, Lat.idx_eq, Lat.idx_eq]
  apply sub_le_sub_left
  apply OAI.NumberTheory.HeckeWeil.AR.len_mono
  intro x hx
  rw [Sub.mem_subLat] at hx ⊢
  exact C.mem_shrink_read s _ p j r x.property hx

end OAI.NumberTheory.ShaFiniteness.Cabinet
