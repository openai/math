module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Wet
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RawAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Octave

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Cylinder
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.ArcOps

/-!
# Filling the tape beside an aperture

Take a profile of complementary mass on a disjoint pitch class.
Its aperture misses the first one. This charges specialization surplus
of the ambient envelope against the width-scale excess.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections
open Filter

variable {K : Sky} {p : Nat.Primes} {a : Arc} {F : Profile K.G}

/-- Exact support on one arc modulo pitches. -/
def Tracks (K : Sky) (p : Nat.Primes) (a : Arc) (F : Profile K.G) : Prop :=
  ∀ z : K.Z, F z ≠ 0 → ∃ i, z.1.toAdd ∈ (pitched p a i).region

lemma Tracks.add {G} (h : Tracks K p a F) (h' : Tracks K p a G) :
    Tracks K p a (F + G) := by
  intro z hz
  rw [Profile.add_apply] at hz
  by_cases he : F z = 0
  · rw [he,zero_add] at hz
    exact h' z hz
  exact h z he

lemma tracks_box (K : Sky) (p : Nat.Primes) (b : Box) : Tracks K p b.band b.profile := by
  intro z hz
  refine ⟨0,?_⟩
  simp [pitched]
  by_contra h
  exact hz (by rw [Box.profile_apply,ite_eq_right h])

private lemma neighbor (p : Nat.Primes) (a : Arc) :
    ∃ b : Arc, b.lo = a.hi ∧ b.hi ≤ a.lo + logPrime p := by

  have hh := a.short.trans_lt (bandwidth_lt p)
  refine ⟨⟨a.hi,min (a.lo+logPrime p) (a.hi+bandwidth),?_,?_⟩,rfl,min_le_left ..⟩
  · have hp : 0 < bandwidth := by norm_num [bandwidth]
    apply lt_min <;> linarith
  · linarith [min_le_right (a.lo+logPrime p) (a.hi+bandwidth)]

lemma Tracks.sidecar (h : Tracks K p a F) {c : ℝ} (hc : 0 < c) :
    ∃ H : Profile K.G, H.mass = c ∧
    ∀ (z u : K.Z) (j : ℤ), u.1.toAdd = z.1.toAdd + j * logPrime p →
      F z = 0 ∨ H u = 0 := by
  obtain ⟨b,hb,hb'⟩ := neighbor p a
  let X : Box := ⟨b,c / b.len,div_pos hc b.len_pos⟩
  refine ⟨X.profile,?_,?_⟩
  · rw [Box.mass_profile]
    exact div_mul_cancel₀ _ b.len_pos.ne'
  intro z u j t
  by_cases e : F z = 0
  · exact Or.inl e
  right
  rw [Box.profile_apply]
  refine ite_eq_right ?_
  obtain ⟨i,hi⟩ := h z e
  simp [FBand.region,pitched] at hi
  change ¬ (b.lo < _ ∧ _ ≤ b.hi)
  intro hu
  have hp := (logPrime_pos p).le
  rcases le_or_gt (i+j) 0 with l|l
  · linarith [mul_nonpos_of_nonpos_of_nonneg (show (i:ℝ)+j ≤ 0 by exact_mod_cast l) hp]
  · have l' : (1:ℝ) ≤ (i:ℝ)+j := by exact_mod_cast (show 1 ≤ i+j by omega)
    linarith [mul_le_mul_of_nonneg_right l' hp]

variable {R : Arith}

lemma Tracks.beside {S : Seat R K} (h : Tracks K p a F) (s : S.ApertureLaw)
    (C : R.Bundle) (hp : p ∈ S.m.retained) {v : ℝ} (hv : F.mass < v) :
    ∃ H : Profile K.G, H.mass = v - F.mass ∧ ∀ u t,
      S.aper C v p u t F ⊓ S.aper C v p u t H = ⊥ := by
  obtain ⟨H,m,d⟩ := h.sidecar (sub_pos.mpr hv)
  refine ⟨H,m,fun u t => bot_unique ?_⟩
  apply (S.P.place p).le_of_ele
  intro e
  unfold Arith.Place.Eval.ele
  rw [inf_bot_eq,Arith.Place.Eval.elength_bot]
  have hc (j : ℤ) : S.contact p j e F H = 0 :=
    S.contact_zero _ _ _ (Eventually.of_forall fun _ => d _ _ _ (S.hop_time ..))
  refine (s.upper C hp (Eventually.of_forall fun _ => d _ _ 0 (by simp))
    (by rw [m]; linarith) u t e).trans ?_
  simp [hc]

variable {g : Geo} {S : Seat R g.K} {M : MountOp g.S R}
    {D : LowDeck S M g.F} {A : Alphabet} {v : ℝ} {w : Window}

/-- Ambient cut covering board reads. -/
def Awning (g : Geo) {S : Seat R g.K} {M : MountOp g.S R} (D : LowDeck S M g.F)
    {A : Alphabet} (Y : g.F.board.Cut A) (V : S.Ecut (M.r.tile A) v) : Prop :=
  ∀ F : Profile g.K.G, F.mass < v → dry g D v F Y ≤ V

namespace Awning

variable {Y : g.F.board.Cut A} {V : S.Ecut (M.r.tile A) v}
    (h : Awning g D Y V) (s : S.Laws) (d : D.Good) (s' : g.F.SlotLaw)
    (hp : w.p ∈ S.m.retained)
include h s d s' hp

theorem wet_drift [R.Complete] {F : Profile g.K.G} (ht : Tracks g.K w.p a F)
    (hm : 0 < F.mass) (hv : F.mass < v) :
    rdist (wet g D v w F Y) (S.sp _ _ _ _ _ V ⊓ S.aper _ _ _ _ _ F)
      ≤ w.len * (rk V - v * rk Y) := by
  have q := s.toValid.station hp
  rw [rdist_of_le (x := wet g D v w F Y) (le_inf (q.sp_mono _ _ _ _ (h F hv)) (wet_le d q hv Y)),
    wet_rank d s' q hv]
  obtain ⟨H,m,off⟩ := ht.beside s.toApertureLaw (M.r.tile A) hp hv
  have hm' : H.mass < v := by linarith
  let x := S.sp _ _ w.p (-w.b) (-w.a) V
  let y := S.aper (M.r.tile A) v w.p (-w.b) (-w.a) F
  let z := wet g D v w H Y
  have hz : z ≤ x := q.sp_mono _ _ _ _ (h H hm')
  have hd : (x ⊓ y) ⊓ z = ⊥ :=
    bot_unique ((inf_le_inf inf_le_right (wet_le d q hm' Y)).trans_eq (off ..))
  have r : rk (x ⊓ y) + rk z ≤ rk x := by
    rw [← rk_sup_add_rk_inf,hd,rk_bot,add_zero]
    exact rk_mono (sup_le inf_le_left hz)
  unfold z x y at r
  rw [wet_rank d s' q hm',m,q.rk_sp,w.len_eq] at r
  linarith only [r]
theorem dry_drift [R.Complete] {F : Profile g.K.G} (ht : Tracks g.K w.p a F)
    (hm : 0 < F.mass) (hv : F.mass < v) :
    rdist (dry g D v F Y) (V ⊓ S.slot _ _ F) ≤ rk V - v * rk Y := by
  have q := s.toValid.station hp
  have hr := h.wet_drift s d s' hp ht hm hv
  rw [rdist_of_le (x := wet g D v w F Y)
    (le_inf (q.sp_mono _ _ _ _ (h F hv)) (wet_le d q hv Y)),wet,q.rk_sp,w.len_eq] at hr
  rw [rdist_of_le (le_inf (h F hv) (dry_le d hv Y))]
  apply (mul_le_mul_iff_right₀ w.pos).mp
  apply le_trans _ hr
  rw [mul_sub]
  refine sub_le_sub_right ?_ _
  rw [← w.len_eq, ← q.rk_sp]
  exact rk_mono (le_inf (q.sp_mono _ _ _ _ inf_le_left)
    (q.sp_mono _ _ _ _ inf_le_right))

end Awning

private theorem contract {L : Type} [Lattice L] [Ranked L] (x y z : L) :
    rdist (x ⊓ z) (y ⊓ z) ≤ rdist x y := by
  have h := rdist_sup_add_rdist_inf x z y z
  rw [rdist_self,add_zero] at h
  exact (le_add_of_nonneg_left (rdist_nonneg ..)).trans h

theorem Awning.miss [R.Complete] {Y : g.F.board.Cut A} {V : S.Ecut (M.r.tile A) v}
    (h : Awning g D Y V) (s : S.Laws) (d : D.Good) (s' : g.F.SlotLaw)
    (hp : w.p ∈ S.m.retained)
    {F G : Profile g.K.G} (ht : Tracks g.K w.p a F)
    (hm : 0 < F.mass) (hv : F.mass < v)
    (kt : Tracks g.K w.p a G)
    (km : 0 < G.mass) (kv : G.mass < v)
    (hn : S.aper (M.r.tile A) v w.p (-w.b) (-w.a) F ≤
      S.aper (M.r.tile A) v w.p (-w.b) (-w.a) G)
    {e : ℝ} (he : rk V ≤ v * rk Y + e) :
    rdist (wet g D v w F Y) (wet g D v w G Y ⊓ S.aper _ _ _ _ _ F)
      ≤ w.len * (2*e) := by
  apply (rdist_triangle ..).trans
  rw [two_mul,mul_add]
  have hl := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr he) w.pos.le
  refine add_le_add ((h.wet_drift s d s' hp ht hm hv).trans hl) ?_
  have hl' := (contract _ _ (S.aper _ _ _ _ _ F)).trans
    ((h.wet_drift s d s' hp kt km kv).trans hl)
  rw [inf_assoc,inf_eq_right.mpr hn] at hl'
  rwa [rdist_comm]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
