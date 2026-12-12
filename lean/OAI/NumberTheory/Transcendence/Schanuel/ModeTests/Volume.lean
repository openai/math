module

public import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.TraceMaps
public import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.RowAgreement

/-! # Readable waves and volume agreement (§K5)

Each cloud environment (for each packet and selected macro index)
gives its own Lat. Readability of a family of points means having a
single program which, across these different interpretation spaces,
describes the points. The decoded volumes must agree between packets
up to o(1), by row matching: a volume is a *difference* of row-test
measurements.

We distinguish nominal dimension D (the unit of validity budget)
and bulk dimension d (in Lat; the unit at which we compare volumes).
For this comparison, a pruning factor D/d up to 2 h³ is fine.

-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation Filter

variable {p : Plan}

/-- Points in different clouds, with bulk and output register
at prescribed coordinates. -/
abbrev Wave (f : SelectedScales p) (d : ℕ → Bulk ℕ) (X : ℕ → Frame ℕ) :=
  ∀ i s, Lat (f.env i s) (d (f.n i)) (X (f.n i))

def Reads (f : SelectedScales p) (D : Dim) (d : ℕ → Bulk ℕ) (X : ℕ → Frame ℕ)
    (x : Wave f d X) : Prop :=
  ∃ r : Program X, Funded p D r ∧
    ∀ᶠ i in f.V, ∀ s, Decode (f.σ i s) (r (f.n i)) (x i s)

structure Signal (f : SelectedScales p) (D : Dim) (d : ℕ → Bulk ℕ) : Prop where
  matched : Matched f
  fits : p.Fits D
  ratio : ∀ᶠ n in p.U, ∀ᶠ b in cloud, D n b ≤ 2 * p.h n ^ 3 * d n b

variable {f : SelectedScales p} {D : Dim} {d d' : ℕ → Bulk ℕ} {X Y : ℕ → Frame ℕ}

private lemma row (hf : Signal f D d)
    (A : ℕ → ℕ → Type) [∀ n b, Fintype (A n b)]
    (R : ∀ n b, RowTest (A n b))
    {C : ℝ} (hC : 1 ≤ C) {e c : Dim} (he : p.Budget e) (hc : p.Cheap c)
    (h : ∀ᶠ n in p.U, ∀ᶠ b in cloud,
      (R n b).Valid (p.μ n) (C * D n b) (e n b) (c n b))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, ∀ s s', ∀ᶠ b in cloud,
      |((R (f.n i) b).eval (f.σ i s b)).total ((f.env i s).bell b) -
        ((R (f.n i) b).eval (f.σ i s' b)).total ((f.env i s').bell b)|
        ≤ ε * d (f.n i) b := by
  filter_upwards [
    hf.matched A R _ _ _ ((Plan.Fits.const C).mul hf.fits) he hc h,
    f.eventually hf.ratio, f.h_grows.eventually (eventually_ge_atTop (2*C/ε))]
    with i g r large s s'
  filter_upwards [g s s',r] with b gg rr
  refine gg.trans ((div_le_iff₀ (pow_pos (p.h_pos _) _)).mpr ?_)
  apply (mul_le_mul_of_nonneg_left rr (zero_le_one.trans hC)).trans
  have l := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp large)
    (mul_nonneg (pow_pos (p.h_pos (f.n i)) 3).le ((d (f.n i)).pos b).le)
  linarith only [l]

namespace Reads

variable {x x' : Wave f d X} {y : Wave f d Y}

lemma congr (hx : Reads f D d X x) (h : ∀ᶠ i in f.V, ∀ s, x i s = x' i s) :
    Reads f D d X x' := by
  obtain ⟨r,hr,m⟩ := hx
  refine ⟨r,hr,?_⟩
  filter_upwards [m,h] with i k eq s
  rw [←eq s]
  exact k s

variable [Sound]

lemma vol (hx : Reads f D d X x) (hf : Signal f D d)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, ∀ s s',
      |(ShiftedLattice.vol (x i s) : RealGerm cloud) - ShiftedLattice.vol (x i s')| ≤ algebraMap ℝ _ ε := by
  obtain ⟨r,⟨_,_,_,_,hC,he,hc,h⟩,k⟩ := hx
  have a := row hf _ (fun n b => (r n b).rows) hC he hc
    (h.mono fun _ hn => hn.mono fun _ hb => hb.valid) (half_pos hε)
  have c := row hf _ (fun n b => (r n b).cond) hC he hc
    (h.mono fun _ hn => hn.mono fun _ hb => hb.cond) (half_pos hε)
  filter_upwards [k,a,c] with i m ai ci s s'
  rw [(m s).vol,(m s').vol, ←trim_sub, ←trim_abs, ←trim_const]
  refine trim_mono ?_
  filter_upwards [ai s s', ci s s'] with b pa pc
  rw [←sub_div, abs_div, abs_of_pos ((d _).pos _), div_le_iff₀ ((d _).pos _)]

  have hh {x y z w d : ℝ} (u : |x-z| ≤ ε/2*d) (v : |y-w| ≤ ε/2*d) :
      |(x-y)-(z-w)| ≤ ε*d := by
    rw [show (x-y)-(z-w) = (x-z)-(y-w) by ring]
    exact (abs_sub _ _).trans ((add_le_add u v).trans_eq (by ring))
  exact hh pa pc

lemma rescale (hx : Reads f D d X x)
    (hf : ∀ i s, (f.env i s).Fits (d (f.n i)) (d' (f.n i))) :
    Reads f D d' X (fun i s => (x i s).rescale (hf i s)) :=
  let ⟨r,hr,h⟩ := hx
  ⟨r,hr,h.mono fun _ k s => (k s).rescale _⟩

lemma push (hx : Reads f D d X x) (Y : ℕ → Frame ℕ)
    (M : ∀ n, Mats (Y n) (X n))
    (hm : ∀ n b, Surj (M n b)) (hf : ∀ n b, CanPush (M n b)) :
    Reads f D d Y (fun i s => (x i s).push _ (M _) (hm _)) :=
  let ⟨_,hr,h⟩ := hx
  ⟨_, hr.push M hm hf, h.mono fun _ k s => (k s).push _ _ (hf _)⟩

lemma sum (hx : Reads f D d X x) (hy : Reads f D d Y y) :
    Reads f D d (fun n => (X n).sum (Y n)) (fun i s => (x i s).sum (y i s)) :=
  let ⟨_,hr,h⟩ := hx
  let ⟨_,hs,k⟩ := hy
  ⟨_, hr.sum hs, (h.and k).mono fun _ a s => (a.1 s).sum (a.2 s)⟩

lemma sup (hx : Reads f D d X x) (hy : Reads f D d X x') :
    Reads f D d X (fun i s => x i s ⊔ x' i s) :=
  (hx.sum hy).push X _ (fun _ _ => Surj.codiag 1) (fun _ _ => CanPush.codiag _)

end Reads

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
