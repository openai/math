module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Eval

/-!
# Axis of a mask

Local supply certificate for imposing **both**
a bottom and a top constraint on one axis after adapting.
For bottom ≤ top we tap the position; for top ≤ bottom we
tap the frequency, and resolve it as bottom + top at the top tap.
The hearing condition lets us evaluate the characters on the output.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Presentation GHZ PhaseCost Tensor Tensor.Flat
open scoped Classical

variable {a b : ℝ} {X : Type} [Fintype X]

lemma Taps.agree [Nonempty X] (p : Taps a b) {s : ℝ} (hs : s ∈ p.palette) {x y : X}
    (h : (p.portLayout X).net.rel s (fun _ => x) (fun _ => y)) : x = y := by
  obtain ⟨i,rfl⟩ := (p.mem_palette s).mp hs
  exact h i rfl

variable {g : AddCommGroup X} (F : Table g)
variable {T : PortLayout} {f h : T.port → X}

/-- Axis pay: affine, even through changes of sign.
b and t are adapted endpoints; a and z the outer poles. -/
def toll (X : Type) [Fintype X] (a z b t : ℝ) : ℝ :=
  -(z-a + (b-t)/2) * PhaseCost.size X

private def fac (X : Type) [Fintype X] := (Fintype.card X : ℂ)⁻¹ ^ 2

private lemma expand (x y z : X) :
    (∑ i, ∑ j, fac X * (F.χ i x * F.χ j x) * (F.χ i (-y) * F.χ j (-z))) =
      if x = y ∧ x = z then 1 else 0 := by
  have step (i j) :
      fac X * (F.χ i x * F.χ j x) * (F.χ i (-y) * F.χ j (-z)) =
      fac X * (F.χ i (x - y) * F.χ j (x - z)) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring
  simp_rw [step, ← Finset.mul_sum]
  rw [← Finset.sum_mul, Table.sum, Table.sum]
  simp only [sub_eq_zero]
  rw [ite_and]
  split_ifs <;> simp only [fac, zero_mul, mul_zero]
  field_simp

namespace Eval

variable {t z : ℝ} {v : Profile} (hv : v.Tight) {d : Finset ℝ}
variable (ha : a ∈ d) (hz : z ∈ d) (hb : b ∈ d) (ht : t ∈ d)
variable (hf : Heard T (d ∩ Set.Icc a b) f) (hh : Heard T (d ∩ Set.Icc t z) h)
include F hv ha hz hb ht hf hh

private lemma positive (hab : a ≤ b) (hbt : b ≤ t) (htz : t ≤ z) :
    Eval v d (Tile.curtain X b t) T (fun x y => if x = f y ∧ x = h y then 1 else 0)
      (toll X a z b t) := by
  let p := Taps.rich d hbt
  let l := Taps.rich d hab
  let r := Taps.rich d htz
  let C := (l.coupon X).beside (r.coupon X)
  let q := (p.tile X).beside C
  have hp := p.spot_tile X hv (Taps.rich_subset hb ht _)
  have hc : Spot v d C := (l.spot_coupon X hv (Taps.rich_subset ha hb _)).beside hv
    (r.spot_coupon X hv (Taps.rich_subset ht hz _))
  refine ⟨C,q,hc,hp.beside hv hc,(p.prints_curtain X).made.beside (.refl C),?_⟩
  let e : X × X × X → q.gen.portLayout.port := fun u =>
    (fun _ => u.1, fun _ => u.2.1, fun _ => u.2.2)
  have main : Echo q.gen.portLayout T e (fun u y =>
      fac X * (F.χ u.2.1 u.1 * F.χ u.2.2 u.1) *
      (F.χ u.2.1 (-f y) * F.χ u.2.2 (-h y))) := by
    apply Echo.mul
    · refine (Echo.const _).mul ((Echo.spot b ?_).mul (Echo.spot t ?_))
      · intro u w _ _ k _
        exact congrArg₂ (fun j x => F.χ j x)
          (l.agree l.b_mem_palette k.2.1) (p.agree p.a_mem_palette k.1)
      · intro u w _ _ k _
        exact congrArg₂ (fun j x => F.χ j x)
          (r.agree r.a_mem_palette k.2.2) (p.agree p.b_mem_palette k.1)
    · refine Echo.mul (hf.echo _ ?_) (hh.echo _ ?_)
      · exact fun _ hs _ _ k => congrArg F.χ
          (l.agree (Taps.rich_mem _ hs.1 hs.2.1 hs.2.2) k.2.1)
      · exact fun _ hs _ _ k => congrArg F.χ
          (r.agree (Taps.rich_mem _ hs.1 hs.2.1 hs.2.2) k.2.2)
  refine Sends.via main ?_ ?_
  · dsimp [q, Tile.beside, Tile.rows, Tile.prod, C, Taps.coupon, Taps.tile, toll, PhaseCost.size]
    ring
  · intro x y k hk
    simp only [q, C, read_beside, Taps.read_tile, Taps.read_coupon]
    rw [← expand F]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hk (x,i,j)

private lemma negative (hat : a ≤ t) (htb : t ≤ b) (hbz : b ≤ z) :
    Eval v d (triple g t b) T (fun x y => if x = f y ∧ x = h y then 1 else 0)
      (toll X a z b t) := by
  let p := Taps.rich d htb
  let l := Taps.rich d hat
  let r := Taps.rich d (htb.trans hbz)
  let C := (l.coupon X).beside (r.coupon X)
  let q := (p.mode F).beside C
  obtain ⟨m,hm,hm'⟩ := p.mode_spot F hv (Taps.rich_subset ht hb _)
  have hc : Spot v d C := (l.spot_coupon X hv (Taps.rich_subset ha ht _)).beside hv
    (r.spot_coupon X hv (Taps.rich_subset ht hz _))
  have rem : q.Made (m.beside C) := hm'.beside (.refl C)
  refine ⟨C,_,hc,hm.beside hv hc,((p.mode_triple F).beside (.refl C)).trans rem,
    Sends.of_made ?_ rem⟩
  let e : X × X × X → q.gen.portLayout.port := fun u =>
    (fun _ => u.1, fun _ => u.2.1, fun _ => u.2.2)
  let pair (i j : X) := F.χ.symm (F.χ i + F.χ j)
  have main : Echo q.gen.portLayout T e (fun u y =>
      if u.1 = pair u.2.1 u.2.2 then
        fac X * rt X * (F.χ u.2.1 (-f y) * F.χ u.2.2 (-h y))
      else 0) := by
    apply Echo.gate t (fun u : X × X × X => u.1 = pair u.2.1 u.2.2)
    · intro u w k
      have : u = w := Prod.ext (p.agree p.a_mem_palette k.1)
        (Prod.ext (l.agree l.b_mem_palette k.2.1) (r.agree r.a_mem_palette k.2.2))
      rw [this]
    · refine (Echo.const _).mul ((hf.echo _ ?_).mul (hh.echo _ ?_))
      · rintro s hs ⟨u,hu⟩ ⟨w,hw⟩ k
        change F.χ u.2.1 = F.χ w.2.1
        rcases le_total s t with hst|hts
        · exact congrArg _ (l.agree (Taps.rich_mem _ hs.1 hs.2.1 hst) k.2.1)
        · have hx : u.1 = w.1 := p.agree (Taps.rich_mem _ hs.1 hts hs.2.2) k.1
          have hj : u.2.2 = w.2.2 := r.agree (Taps.rich_mem _ hs.1 hts (hs.2.2.trans hbz)) k.2.2
          rw [hu, hw, hj] at hx
          exact add_right_cancel (F.χ.symm.injective hx)
      · exact fun _ hs _ _ k => congrArg F.χ
          (r.agree (Taps.rich_mem _ hs.1 hs.2.1 hs.2.2) k.2.2)
  refine Sends.via main ?_ ?_
  · dsimp [q, Tile.beside, Tile.rows, Tile.prod, C, Taps.coupon, Taps.mode, Tile.push,
      Taps.tile, toll, PhaseCost.size]
    ring
  · intro x y k hk
    simp only [q, C, read_beside, Taps.read_mode, Taps.read_coupon, Finset.mul_sum]
    rw [← expand F, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (∑ u, F.wing x u * k (e (u,i,j))) = _
    simp only [hk, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    unfold pair
    rw [Table.wing_apply, Equiv.apply_symm_apply, AddChar.add_apply]
    field_simp [rt_ne_zero]

omit F in
lemma pane (hab : a ≤ b) (hat : a ≤ t) (hbz : b ≤ z) (htz : t ≤ z) :
    Eval v d (FlagTests.pane g b t) T (fun x y => if x = f y ∧ x = h y then 1 else 0)
      (toll X a z b t) := by
  unfold FlagTests.pane
  split
  · exact positive (Table.any g) hv ha hz hb ht hf hh hab ‹_› htz
  · exact negative (Table.any g) hv ha hz hb ht hf hh hat (le_of_not_ge ‹_›) hbz

end Eval
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
