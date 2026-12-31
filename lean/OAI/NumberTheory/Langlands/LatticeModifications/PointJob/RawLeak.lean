module

public import OAI.NumberTheory.Langlands.LatticeModifications.RawQuote
import OAI.NumberTheory.Langlands.LatticeModifications.PointJob.JetLogic

/-!
# Transmitting low leakage from shallow prefixes

A delay argument for MDS deletion. For a given leakage (rank lost
under deletion), compare:

* a shallow pallet whose deletion has high rank;
* a deep pallet with high rank but whose deletion loss is unknown.

Clip at height h (tiny relative to displacement). Both pallets are
captured by the same K, with small error. On the clip K carries little
leakage, since the shallow pallet fills it there up to a rent secant
error. Thus on a deep displacement K carries proportionally little
leakage, and so does the deep pallet.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PointJob

open CategoryTheory.Langlands

open scoped Ac

section

variable {C : Ac.{0}} [GenericKit.{0}] [Abel C] [TauDepth C] [Measured C] [LengthComplete C]

/-- A rank leakage with the delay property. -/
structure Leak (V : FB C) where
  cost (d : ℝ) : Sb (win d V) → ℝ
  diff {d : ℝ} (X Y) : cost d X - cost d Y ≤ gap X Y
  clip {d e : ℝ} (h : d ≤ e) (X) : cost d ((up V h).pull X) ≤ cost e X
  delay {d e : ℝ} (hd : 0 < d) (h : d ≤ e) (K : Sb (gen C V)) :
    d * cost e (genRed e K) ≤ e * cost d (genRed d K)

namespace Leak

variable {V : FB C} (l : Leak V)

def keeps (d : ℝ) (s : Finset (Sb (gen C V))) :=
  rk (bid d s) - l.cost d (bid d s)

lemma clip_cost {h d : ℝ} (hh : 0 < h) (hd : h ≤ d)
    (s : Finset (Sb (gen C V))) (K : Sb (gen C V)) :
    l.cost h (genRed h K) ≤ h * rk K + gap (bid d s) (genRed d K) +
      rk (bid (d-h) s) - l.keeps d s := by
  let P := (up V hd).pull (bid d s)
  have low : d-h ≤ d := sub_le_self _ hh.le
  have ker : (down V low).ker = (tau h _).ker := by
    have u := congrArg Mor.ker (down_up V low)
    rwa [Mor.ker_seq, (monic_up _ _).ker, Mor.pull_bot, sub_sub_cancel] at u
  have eq : rk (bid (d-h) s) + rk P = rk (bid d s) := by
    rw [show rk P = _ from (clip_test hd _).1, ← ker, ← bid_down low]
    exact (len C).sb_push_add ..
  have clip : l.cost h P ≤ l.cost d (bid d s) := l.clip hd _
  have diff := l.diff (genRed h K) P
  rw [gap, inf_comm, weight _ hh.le] at diff
  have est : gap P (genRed h K) ≤ _ := (clip_test hd (bid d s)).2 K
  rw [gap] at est
  rw [keeps]
  linarith only [eq,clip,diff,est]

lemma transmit {j x D E : ℝ} (hx : 0 ≤ x) (hxj : x < j) (hd : 0 < D)
    (low : (j-x)*D ≤ j*E)
    (s t : Finset (Sb (gen C V))) (K : Sb (gen C V)) :
    ((j-x)*D) * (rk (bid (j*E) t) - l.keeps (j*E) t - gap (bid (j*E) t) (genRed (j*E) K)) ≤
      (j*E) * (((j-x)*D) * rk K + gap (bid (j*D) s) (genRed (j*D) K) +
        rk (bid (x*D) s) - l.keeps (j*D) s) := by
  have hh := mul_pos (sub_pos.mpr hxj) hd
  have hd' : (j-x)*D ≤ j*D :=
    mul_le_mul_of_nonneg_right (sub_le_self _ hx) hd.le
  have clip := l.clip_cost hh hd' s K
  rw [show j*D-(j-x)*D = x*D by ring] at clip
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hh.le) ((l.delay hh low K).trans
    (mul_le_mul_of_nonneg_left clip (hh.le.trans low)))
  rw [keeps,sub_sub_cancel]
  exact sub_le_comm.mp (l.diff _ _)

end Leak
end

open Filter
open scoped Topology

variable {I : Type} [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {V : ∀ i, FB (C i)}

/-- Net revenue after leakage. -/
structure NetQuote (P : PointJob C V) (U : UFrame I) (l : ∀ i, Leak (V i))
    (D : I → ℝ) (j R : ℝ) : Prop where
  upper (K) {ε : ℝ} : 0 < ε → ∀ᶠ i in U.f, ∀ s, P.Offers i (D i) K s →
    (l i).keeps (j*D i) s ≤ (R + ε) * P.unit i * D i
  lower {ε : ℝ} : 0 < ε → ∃ K > 0, ∀ᶠ i in U.f, ∃ s,
    P.Offers i (D i) K s ∧ (R - ε) * P.unit i * D i ≤ (l i).keeps (j*D i) s

variable {P : PointJob C V} {U : UFrame I} {l : ∀ i, Leak (V i)}

lemma transmit {j x D : ℝ} {E : I → ℝ} (hx : 0 ≤ x) (hxj : x < j) (hd : 0 < D)
    (low : ∀ᶠ i in U.f, (j-x)*D ≤ j*E i)
    {S T R Z : ℝ}
    (shallow : P.RawQuote U (fun _ => D) x S)
    (deep : P.RawQuote U E j T)
    (shallowNet : P.NetQuote U l (fun _ => D) j R)
    (deepNet : P.NetQuote U l E j Z)
    {K : ∀ i, Sb (gen _ (V i))} {η} (small : P.Small U j K η)
    (cap : P.Captures U j K η) :
    (j-x)*(T-Z-η*j) ≤ j*((j-x)*(P.r j + η) + η*j + S-R) := by
  let lhs ε := (j-x)*(T-ε-(Z+ε)-(η*j+ε))
  let rhs ε := j*((j-x)*(P.r j + η + ε) + (η*j+ε) + (S+ε)-(R-ε))
  suffices ∀ ε > 0, lhs ε ≤ rhs ε by
    have cl : Continuous lhs := by unfold lhs; fun_prop
    have cr : Continuous rhs := by unfold rhs; fun_prop
    have : lhs 0 ≤ rhs 0 :=
      le_of_tendsto_of_tendsto
        (cl.continuousWithinAt (s := Set.Ioi 0)) cr.continuousWithinAt
        (eventually_mem_nhdsWithin.mono this)
    simpa [lhs,rhs] using this
  intro ε he
  have hj := hx.trans_lt hxj
  obtain ⟨A,hA,s⟩ := shallowNet.lower he
  obtain ⟨B,hB,t⟩ := deep.lower he
  have hh := mul_pos (sub_pos.mpr hxj) hd
  suffices ∀ᶠ _i in U.f, lhs ε ≤ rhs ε by exact this.exists.choose_spec
  filter_upwards [low,deep.depth_pos,deep.positive,small _ he,
    cap _ hd _ hA _ he, cap _ (div_pos hh hj) _ hB _ he,
    shallow.upper A he,deepNet.upper B he,s,t] with i lo hE pos rkK cs ct us ut s t
  obtain ⟨s,hs,ls⟩ := s
  obtain ⟨t,ht,lt⟩ := t
  specialize cs D le_rfl s hs
  specialize ct (E i) ((div_le_iff₀' hj).mpr lo) t ht
  specialize us s hs
  specialize ut t ht
  apply le_of_mul_le_mul_right _ (mul_pos (mul_pos hd hE) pos.2)
  calc
    _ = ((j-x)*D) * ((T-ε)*P.unit i*E i - (Z+ε)*P.unit i*E i -
        (η*j+ε)*P.unit i*E i) := by unfold lhs;ring
    _ ≤ _ := le_trans
      (mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub lt ut) ct) hh.le)
      ((l i).transmit hx hxj hd lo s t (K i))
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sub_le_sub (add_le_add (add_le_add (mul_le_mul_of_nonneg_left rkK hh.le) cs) us) ls)
      (mul_pos hj hE).le
    _ = _ := by unfold rhs; ring

end OAI.NumberTheory.Langlands.LatticeModifications.PointJob
