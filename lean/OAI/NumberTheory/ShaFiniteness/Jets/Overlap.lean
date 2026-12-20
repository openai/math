module

public import OAI.NumberTheory.ShaFiniteness.Jets.Transfer

/-! # The Fekete substitution and overflow bound -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC FF Jet Classical
open scoped Matrix

variable {j k : ℕ}

namespace Jet

variable {R : Type*} [CommRing R] {m n : ℕ} {p q : Jet j (Jet k R)}

def Depth (n : ℕ) (p : Jet j (Jet k R)) : Prop :=
  ∀ (a : Fin j) (b : Fin k), a.val+b.val < n → cf b (cf a p) = 0

lemma depth_zero (p : Jet j (Jet k R)) : Depth 0 p := by simp [Depth]

lemma Depth.mul (hp : Depth m p) (hq : Depth n q) : Depth (m+n) (p*q) := by
  intro a b h
  rw [convolution p, map_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  split
  · rw [convolution]
    refine Finset.sum_eq_zero fun d _ => ?_
    split
    · by_cases hn : c.val + d.val < n
      · rw [hq c d hn, mul_zero]
      · rw [hp _ _ (by simp; omega), zero_mul]
    · rfl
  · rw [map_zero]

lemma Depth.pow (hp : Depth 1 p) (m : ℕ) : Depth m (p ^ m) := by
  induction m with
  | zero => exact depth_zero _
  | succ m ih => rw [pow_succ]; exact ih.mul hp

lemma Depth.dvd (hp : Depth m p) (h : p ∣ q) : Depth m q := by
  obtain ⟨r,rfl⟩ := h
  exact hp.mul (depth_zero r)

end Jet

variable {E : Geo} {P : Pt} {d : ℕ} [NeZero d]

namespace Read

variable (A : Read E P (Jet k ℂ))

lemma move_depth {n : ℕ} {f : FF E} (hf : f.Van P n) :
    Depth n ((A.move j).get f) := by
  have hu : Depth 1 ((A.move j).get (param E P)) := by
    intro a b h
    have : NeZero j := ⟨by omega⟩
    have : NeZero k := ⟨by omega⟩
    rw [show a = 0 by ext; rw [Fin.val_zero]; omega, show b = 0 by ext; rw [Fin.val_zero]; omega,
      cf_zero_move, cf_zero, (jump_param E P).van.eval_eq]
  exact (hu.pow n).dvd ((Chart.std E P).read_dvd _ hf)

/-- Substitute for the jet parameter, evaluating representatives
of degree less than the jet length. -/
def overlap (d j : ℕ) [NeZero d] : Block d j (Jet k ℂ) :=
  separate (fun _ => Matrix.of fun a c =>
    cf a ((A.move j).get ((param E P) ^ c.val)))

lemma overlap_apply (x y : Coord d j) :
    A.overlap d j x y =
      if x.1 = y.1 then cf x.2 ((A.move j).get ((param E P) ^ y.2.val)) else 0 :=
  separate_apply _ _ _

lemma overlap_depth (x y : Coord d j) (b : Fin k) (h : x.2.val+b.val < y.2.val) :
    cf b (A.overlap d j x y) = 0 := by
  rw [overlap_apply]; split
  · exact A.move_depth ((Chart.std E P).pow y.2.val).van _ _ h
  · rw [map_zero]

lemma overlap_based {K : Amb} (ha : A.Based K) (x y : Coord d j) :
    (A.overlap d j x y).Based K := by
  rw [overlap_apply]; split
  · exact ha.move ((based_param ha.point).pow _) _
  · exact Jet.based_zero _

end Read

namespace Packet

variable (H : Packet E d j) (A : Read E P (Jet k ℂ))

lemma overflow_depth (hc : H.Clear P) (x y : Coord d j) (b : Fin k)
    (h : x.2.val+b.val < j) :
    cf b ((H.transfer A - A.overlap d j * (H.center P).map (con k)) x y) = 0 := by
  let f := shift x.1.val (H.column y)
  have hf : f.Reg P := (H.regular_grid hc (H.column_fits y)).shift _
  let L := Chart.std E P
  have he : (A.overlap d j * (H.center P).map (con k)) x y =
      cf x.2 ((A.move j).get (L.realize ((L.jet j).get f))) := by
    rw [Read.overlap, separate_mul, L.read_realize, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.of_apply, Matrix.map_apply, Jet.algebraMap_apply, cf_con_mul,
      Jet.algebraMap_eq, ← Read.pow _ L.reg, mul_comm, center, transfer_apply,
      Read.obs, Read.move_here]
    rfl
  rw [Matrix.sub_apply, he, transfer_apply, Read.obs, ← map_sub,
    ← Read.sub _ hf (L.realize_reg _)]
  exact A.move_depth (L.realize_approx hf j) _ _ h

lemma overflow (hc : H.Clear P) (x y)
    (h : (flat (H.transfer A) - flat (A.overlap d j) *
      flat ((H.center P).map (con k))) x y ≠ 0) :
    j + x.2.val ≤ x.1.2.val + y.2.val := by
  contrapose! h
  rw [← map_mul, ← map_sub, flat_coeff]
  split
  · exact H.overflow_depth A hc _ _ _ (by rw [diff_val]; omega)
  · rfl

end Packet

lemma Read.overlap_total (A : Read E P (Jet k ℂ)) (x y)
    (h : flat (A.overlap d j) x y ≠ 0) :
    y.1.2.val + x.2.val ≤ x.1.2.val + y.2.val := by
  contrapose! h
  rw [flat_coeff]
  split
  · exact A.overlap_depth _ _ _ (by rw [diff_val]; omega)
  · rfl

end OAI.NumberTheory.ShaFiniteness.Jets
