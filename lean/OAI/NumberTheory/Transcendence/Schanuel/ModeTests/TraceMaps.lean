module

public import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Traces
public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Cost
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Lattice

/-! # Arithmetic operations on traces (§K5)

This file enforces bounds on prescribed traces (`Funded`) and separately
tracks their semantics in a single cloud (`Decode`). The two predicates
will be coupled after packet selection.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation Matrix Filter

variable {X Y : ℕ → Frame ℕ}

abbrev Dim := ℕ → ℕ → ℝ

/-- A program varying with macro and cloud parameters only,
**not** the packet (or the chosen embeddings or archimedean prices). -/
abbrev Program (X : ℕ → Frame ℕ) := ∀ n b, Trace (X n b)

/-- Funded program with nominal dimension D. Its actual validity
dimension is a constant multiple of nominal. -/
def Funded (p : Plan) (D : Dim) {X : ℕ → Frame ℕ} (r : Program X) : Prop :=
  ∃ (C : ℝ) (N : ℕ) (e c : Dim), 1 ≤ C ∧ p.Budget e ∧ p.Cheap c ∧
    ∀ᶠ n in p.U, ∀ᶠ b in cloud,
      (r n b).OK (p.μ n) N (C * D n b) (e n b) (c n b)

namespace Funded

variable {p : Plan} {D : Dim} {r : Program X} {s : Program Y}

lemma leaf (X : ℕ → Frame ℕ) (t : ∀ n b, RowTest (X n b))
    (hr : p.Budget (fun n b => (t n b).g.portLayout.rad))
    (hn : p.Bounded (fun n b => (t n b).g.portLayout.sites.card))
    {c : Dim} (hc : p.Cheap c)
    (hs : ∀ n b, (t n b).g.portLayout.net.At 0 (t n b).score)
    (h : ∀ᶠ n in p.U, ∀ᶠ b in cloud, HeightBound (p.μ n) (c n b) (t n b).g.mat)
    (hd : ∀ n b, ↑(Fintype.card (t n b).g.portLayout.port) ≤ D n b) :
    Funded p D (X := X) (fun n b => .leaf (t n b)) := by
  obtain ⟨M,hM⟩ := hn
  obtain ⟨N,hN⟩ := exists_nat_ge M
  refine ⟨1,N,_,_,le_rfl,hr,hc,?_⟩
  filter_upwards [h,hM] with n hn hM
  filter_upwards [hn,hM] with b hb hm
  rw [one_mul]
  exact Trace.ok_leaf
    (((t n b).valid_port (hs n b) hb).mono (hd ..) le_rfl le_rfl)
    (Nat.cast_le.mp (hm.trans hN))

lemma fiber {r : Program (fun n => (X n).sum (Y n))} (hr : Funded p D r) :
    Funded p D (X := Y) (fun n b => (r n b).fiber) :=
  let ⟨_,_,_,_,ha,he,hc,h⟩ := hr
  ⟨_,_,_,_,ha,he,hc,h.mono fun _ hn => hn.mono fun _ hb => hb.fiber⟩

lemma push (hr : Funded p D r) (M : ∀ n, Mats (Y n) (X n))
    (hm : ∀ n b, Surj (M n b)) (hf : ∀ n b, CanPush (M n b)) :
    Funded p D (X := Y) (fun n b => (r n b).push _ (hm n b)) :=
  let ⟨_,_,_,_,ha,he,hc,h⟩ := hr
  ⟨_,_,_,_,ha,he,(Plan.Cheap.const (1+3)).add hc,
    h.mono fun n hn => hn.mono fun b hb =>
      hb.push (hm n b) (hf n b).fixed ((hf n b).cash _)⟩

lemma sum (hr : Funded p D r) (hs : Funded p D s) :
    Funded p D (X := fun n => (X n).sum (Y n)) (fun n b => (r n b).sum (s n b)) := by
  obtain ⟨A,N,e,c,hA,he,hc,hr⟩ := hr
  obtain ⟨B,M,f,v,hB,hf,hv,hs⟩ := hs
  refine ⟨RowTest.overhead (max N M) * max A B,2*max N M,_,_,
    one_le_mul_of_one_le_of_one_le (one_le_two.trans (RowTest.overhead_two _))
      (le_max_of_le_left hA),
    (he.add hf).const_mul (by norm_num : (0:ℝ) ≤ 5),
    (Plan.Cheap.const 1).add ((hc.add hv).add (hc.add hv)),?_⟩
  filter_upwards [hr,hs] with n hr hs
  filter_upwards [hr,hs] with b hr hs

  have hD : 0 ≤ D n b := nonneg_of_mul_nonneg_right
    (zero_le_one.trans hr.valid.one) (zero_lt_one.trans_le hA)
  rw [mul_assoc]
  exact Trace.OK.sum
    (hr.mono (le_max_left ..) (mul_le_mul_of_nonneg_right (le_max_left ..) hD)
      (le_add_of_nonneg_right hs.valid.e0) (le_add_of_nonneg_right hs.valid.c0))
    (hs.mono (le_max_right ..) (mul_le_mul_of_nonneg_right (le_max_right ..) hD)
      (le_add_of_nonneg_left hr.valid.e0) (le_add_of_nonneg_left hr.valid.c0))

end Funded

section Semantics

variable {W : Env ℕ} {d e : Bulk ℕ} {X Y : Frame ℕ}

def Decode (σ : ℕ → Places.Arch) (r : ∀ b, Trace (X b)) (x : Lat W d X) : Prop :=
  ∃ p : Rep W d X, p.lat = x ∧ ∀ b, p.pp b = (r b).eval (σ b)

namespace Decode

variable [Sound] {σ : ℕ → Places.Arch} {r : ∀ b, Trace (X b)} {s : ∀ b, Trace (Y b)}
  {x : Lat W d X} {y : Lat W d Y}

lemma vol (h : Decode σ r x) :
    ShiftedLattice.vol x = OAI.Analysis.trim W.U (fun b => ((r b).eval (σ b)).total (W.bell b) / d b) := by
  obtain ⟨p,rfl,hp⟩ := h
  simp only [Rep.vol_lat, Rep.vol, hp]

lemma rescale (h : Decode σ r x) (hf : W.Fits d e) :
    Decode σ r (x.rescale hf) := by
  obtain ⟨p,rfl,hp⟩ := h
  exact ⟨p.rescale hf, p.rescale_lat _, hp⟩

lemma push (h : Decode σ r x) (M : Mats Y X) (hm : ∀ b, Surj (M b))
    (hf : ∀ b, CanPush (M b)) :
    Decode σ (fun b => (r b).push _ (hm b)) (x.push Y M hm) := by
  obtain ⟨p,rfl,hp⟩ := h
  refine ⟨p.push Y M hm, p.push_lat .., fun b => ?_⟩
  rw [Rep.push_pp, hp, Trace.eval_push _ _ (hf b).fixed]

lemma sum (h : Decode σ r x) (k : Decode σ s y) :
    Decode σ (fun b => (r b).sum (s b)) (x.sum y) := by
  obtain ⟨p,rfl,hp⟩ := h
  obtain ⟨q,rfl,hq⟩ := k
  refine ⟨p.sum q, p.sum_lat _, fun b => ?_⟩
  rw [Rep.sum_pp, hp,hq, Trace.eval_sum]

end Decode

end Semantics

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
