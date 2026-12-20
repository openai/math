module

public import OAI.NumberTheory.ShaFiniteness.Tape.ReadLimit
public import OAI.NumberTheory.ShaFiniteness.Tape.Spot

/-!
# Length of local digit readout

Split the digit using CRT. At a single place, a clearing scalar of cost at most
place weight times depth bounds the total digit image length. Then compare the sum
with the known total length to obtain equality place by place.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness
namespace Square
open Stage.Obj OAI.NumberTheory.HeckeWeil.AR
variable {D : Script} (S : Square D)
variable {p : Nat.Primes} (v : VPlace D.K p) {d : ℝ}

theorem len_spot_sample_le (hd : 0 ≤ d) {T} (hm : S.Module T) {r}
    (hi : ∀ a b : ℝ, a ≤ b → len (T b) ≤ len (T a) + (b-a)*r) :
    len ((S.spot v d).map (S.sample p d T)) ≤ v.weight * d * r := by
  obtain ⟨f,hne,hsc,hf,hc,hv⟩ := Op.small_scalar (S := D.S) (G := Gate) v.rep D.n hd
  rw [VPlace.mk_rep] at hc
  rw [Square.sample, Hom.map_iSup]
  refine Tape.rank_iSup_le ((S.spot v d).map_mono.comp (hm.mono_low p d)) (fun w => ?_)
  let u := w - v.weight * d
  have hu : u + f.cost D.n ≤ w := by dsimp [u]; linarith
  have k : ((S.spot v d).comp (S.low p d w)).comp (S.send f u w) = 0 := by
    rw [Hom.assoc,S.low_send p d hf hu,← Hom.assoc]
    change (_ * _ : (S.V d).obj ⟶ₒ (S.V d).obj).comp _ = _
    rw [S.spot_zero v hf hv,Hom.zero_comp]
  have le : (S.send f u w).map (T u) ≤
      T w ⊓ ((S.spot v d).comp (S.low p d w)).ker := by
    refine le_inf (hm hf hsc hu) ?_
    intro x hx
    obtain ⟨y,_,rfl⟩ := Hom.mem_map.mp hx
    exact Hom.mem_ker.mpr (DFunLike.congr_fun k y)
  have l := len_mono le
  rw [Hom.len_map_of_injective (S.send_scalar_inj hf hsc hne hu)] at l
  have e := hi u w (by linarith [hf.cost_nonneg])
  rw [show w-u = v.weight * d by dsimp [u]; ring] at e
  rw [Function.comp_apply,← Hom.comp_map,Hom.len_map,gap_eq]
  exact (sub_le_sub_left l _).trans (by linarith)

theorem len_spot_sample (hd : 0 ≤ d) {T} (hm : S.Module T) {r}
    (hi : ∀ a b : ℝ, a ≤ b → len (T b) ≤ len (T a) + (b-a)*r)
    (he : len (S.sample p d T) = d*r) :
    len ((S.spot v d).map (S.sample p d T)) = v.weight * d * r := by
  refine (Finset.sum_eq_sum_iff_of_le (fun z (_ : z ∈ Finset.univ) =>
    S.len_spot_sample_le z hd hm hi)).mp ?_ v (Finset.mem_univ v)
  rw [← (S.ortho_spot p d).len_eq_sum (S.sum_spot p d)
      (fun z => hm.stable_sample p d (D.spotGood z d) (D.spotScalar z d)),
    he, ← Finset.sum_mul, ← Finset.sum_mul,
    VPlace.sum_weight,one_mul]

theorem len_spot_range (hd : 0 ≤ d) : len (S.spot v d).range = v.weight * d := by
  have h : S.sample p d ⊤ = ⊤ := top_unique (S.le_sample p d ⊤)
  rw [← Hom.map_top, ← h, S.len_spot_sample v hd S.module_top (r := 1),mul_one]
  · intro a b hab
    change (S.V b).obj.vol ≤ (S.V a).obj.vol + _
    rw [S.V_vol,S.V_vol]
    cases max_choice b 0 <;> linarith [le_max_left a 0,le_max_right a 0]
  · rw [h,mul_one]
    exact S.V_vol_eq hd

end Square

namespace Tape
open Stage.Obj OAI.NumberTheory.HeckeWeil.AR
variable {D : Script} {S : Square D} (t : Tape S) [t.Register]
variable {p : Nat.Primes} (v : VPlace D.K p) {d : ℝ}

theorem len_spot_sample (hd : 0 ≤ d) {X} (h : t.Small X) :
    len ((S.spot v d).map (S.sample p d (t.sat X))) = v.weight * d * len X :=
  S.len_spot_sample v hd (t.sat_module X) (fun _ _ k => t.len_sat_increment k _)
    (by rw [t.len_sample_sat_small p d h,max_eq_left hd])

variable [t.Low] {X : t.Cut}

theorem len_spot_read (hd : 0 ≤ d) (h : t.Adm X) :
    len ((S.spot v d).map (t.read p d X)) = v.weight * d * len X := by
  obtain ⟨x,hx,e,l⟩ := t.read_seq h
  exact tendsto_nhds_unique_of_eventuallyEq
    ((((S.spot v d).continuous_map.tendsto _).comp (l p d)).len) (e.len.const_mul _)
    (.of_forall fun n => t.len_spot_sample v hd (hx n))

open scoped Proof

theorem stable_spot_read (d) (h : t.Adm X) :
    (S.spot v d).Stable (t.read p d X) :=
  t.lowAct_read p d (D.spotGood v d) h h
    (t.stable_scalar (D.spotGood v d).rat (D.spotScalar v d) h)

end Tape
end OAI.NumberTheory.ShaFiniteness
