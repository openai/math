module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip.Return
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Light
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessCompact

/-!
# Twin lights: same-pitch overlap after focusing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet Filter
open scoped Topology
variable {L : ℝ} {f : Fixture L} {v w : Venue f}
variable {t : Terrain} {σ τ : Roster} {s : League f t} {D E : Desk t}

open Arith
attribute [local instance] Heating.excess

lemma Dawn.same_pitch [Heating] {z : Film v σ t} (h : Dawn z.profile) (hz : z.Hot)
    (p : t.good) {a} (x y : σ.S a) (B : t.Frame L) {d} (hd : 0 < d) :
    z.profile (.joint p (.inf (.var (0,x)) (.var (0,y)))) B d =
      z.profile (.gen (.inf (.var (σ.sv x)) (.var (σ.sv y)))) B d := by
  let X := z.g.glyph (σ.sv x) B 0
  let Y := z.g.glyph (σ.sv y) B 0
  let S := ((z.T.S B 0).array a)
  let s := v.B.P.spec p
  let : s.Good := z.valid.places.spec trivial
  let e : Readout σ t := .joint p (.inf (.var (0,x)) (.var (0,y)))
  let m := z.mass * B.val.mass
  let c := z.profile e B d * m - rk (X ⊓ Y)
  have mp : 0 < m := mul_pos z.valid.mult_pos B.val.mass_pos
  have w := z.valid.places.weight (p := p) trivial
  have eq b (pb : 0 < b) : s.excess 0 b S X Y = b*c := by
    have k := h.band e (A := B) (B := B) rfl pb hd
    change (v.B.P.place p).len (z.g.ink p x 0 B 0 0 b ⊓ z.g.ink p y 0 B 0 0 b).obj /
        (b * m) = _ at k
    rw [(hz.for_ink p x).zero trivial pb.le, (hz.for_ink p y).zero trivial pb.le,
      div_eq_iff (mul_pos pb mp).ne'] at k
    rw [Specialization.excess, show width 0 b = b by simp [width,pb.le]]
    change (v.B.P.place p).len (s.sp 0 b S X ⊓ s.sp 0 b S Y).obj = _ at k
    rw [k]
    change z.profile e B d * (b * m) - b * rk (X ⊓ Y) = b*c
    unfold c; ring
  have cn : 0 ≤ c := by
    have := s.excess_nonneg 0 1 S X Y
    rwa [eq _ zero_lt_one, one_mul] at this
  have cu : c ≤ 0 := by
    by_contra! pos
    obtain ⟨M,u⟩ := excessMap_wide (A := S) (B := S) (K := {(X,Y)})
      (aid _) isCompact_singleton (show 0 < c/2 by positivity)
    let b := max M 1
    have pb : 0 < b := zero_lt_one.trans_le (le_max_right ..)
    have wb : width 0 b = b := by simp [width,pb.le]
    specialize u s 0 b (by rw [wb,w,one_mul]; exact le_max_left ..) X Y rfl
    rw [s.excessMap_aid,eq b pb,wb] at u
    nlinarith
  change z.profile e B d = rk (X ⊓ Y) / m
  exact (eq_div_iff mp.ne').mpr (sub_eq_zero.mp (cu.antisymm cn))

lemma Terrain.equal_freq (h : Fwd.Horizon t.good) {g : ℝ → ℝ} (cont : Continuous g)
    (per : ∀ p : t.good, Function.Periodic g (t.N * logPrime p))
    (x) : g x = g 0 := by
  have pos : (0:ℝ) < t.N := by exact_mod_cast t.N_pos
  have get (a b : ℝ) (lt : a < b) : ∀ᶠ n : ℤ in atTop, ∃ p : t.good,
      a < logPrime p - n ∧ logPrime p - n < b := by
    filter_upwards [(h a b lt).eventually (lt_mem_nhds (sub_pos.mpr lt))] with n dn
    obtain ⟨p,pm⟩ : (Fwd.primesIn t.good a b n).Nonempty := by
      by_contra ne
      simp [Finset.not_nonempty_iff_eq_empty.mp ne] at dn
    obtain ⟨hp,r⟩ := (Fwd.mem_primesIn ..).mp pm
    exact ⟨⟨p,hp⟩,r⟩
  refine Set.mem_of_mem_of_subset (x := x) (s := closure {y | g y = g 0}) ?_
    (closure_minimal (t := {y | g y = g 0}) Set.Subset.rfl
      (isClosed_eq cont continuous_const))
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨n,⟨p,p1,p2⟩,q,q1,q2⟩ :=
    ((get (x/t.N) ((x+ε)/t.N) (by gcongr; linarith)).and (get 0 (ε/t.N) (by positivity))).exists
  refine ⟨_, ((per p).sub_period (per q)).eq, ?_⟩
  rw [Real.dist_eq,abs_lt]
  rw [div_lt_iff₀ pos] at p1
  rw [lt_div_iff₀ pos] at p2 q2
  constructor <;> nlinarith

open Terrain.Frame

lemma Dawn.still_overlap [Heating] {z : Film v σ t} (h : Dawn z.profile)
    (hz : z.Hot) (hor : Fwd.Horizon t.good) {a} (x y : σ.S a) :
    Still (z.profile (.gen (.inf (.var (σ.sv x)) (.var (σ.sv y))))) := by
  let e : PPTerm σ.Local a := .inf (.var (0,x)) (.var (0,y))
  let g : Readout σ t := .gen (.inf (.var (σ.sv x)) (.var (σ.sv y)))
  have f := (h.beams hz).floats g
  refine f.still (fun B d pos t' => ?_)
  have : z.profile g B d = z.profile g (B.slide 0) d := by rw [slide_zero]
  rw [this]
  apply Terrain.equal_freq hor (f.continuous B pos) _ t'
  intro p s
  change z.profile _ _ _ = z.profile _ _ _
  unfold g
  rw [← h.same_pitch hz p x y _ pos, ← h.same_pitch hz p x y _ pos]
  have band : (slide B (s + t.N * logPrime p)).val.band =
      (slide B s).val.band.shift (((t.N:ℤ):ℝ) * logPrime p) := by
    push_cast
    exact B.val.band.shift_add ..
  have eq := h.pitch p e t.N band pos pos
  rw [Film.profile, hz.joint_periodic _ _ _ pos.le] at eq
  exact eq

open RoundTrip

lemma RoundTrip.TwinLights.proved [Heating] (hor : Fwd.Horizon t.good) :
    TwinLights f t := by
  intro v w D g z hg hz fo
  have h := fo.dawn hg
  exact ⟨(h.beams hz).floats,
    fun x a => h.still_overlap hz hor (.inl x) (.inr (.one a))⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity
