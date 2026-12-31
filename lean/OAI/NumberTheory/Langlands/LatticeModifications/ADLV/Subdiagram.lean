module

public import OAI.NumberTheory.Langlands.LatticeModifications.ADLV.Reach

/-!
# Connectivity on a subdiagram

Restrict to a union of cycles, then extend a chain of paths, keeping
complementary lattices constant.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ADLV

open _root_.OAI.NumberTheory.Langlands.Witt AG

variable {n p : ℕ} [Fact p.Prime] {V k R : Type}
variable [Field k] [PerfectRing k p] [ZeroCast k p]
variable [CommRing R] [PerfectRing R p] [ZeroCast R p]

variable {D : Diagram V} {P : V → Prop} {b : ℤ}

namespace Diagram

/-- Soundness on a union of cycles. -/
structure Live (D : Diagram V) (P : V → Prop) : Prop where
  keep (v : V) : P (D.s v) ↔ P v
  small (v) : P v → |D.weight v| ≤ 1
  active (v) : P v → ∃ i : ℕ, D.weight ((D.s ^ i) v) ≠ 0
  positive (v) : P v → ∃ i : ℕ, D.twist ((D.s ^ i) v) ≠ 0

namespace Live

variable (h : D.Live P)

def sub (h : D.Live P) : Diagram (Subtype P) where
  s := D.s.subtypePerm h.keep
  weight v := D.weight v
  twist v := D.twist v

private lemma power (i : ℕ) (v : Subtype P) : (((h.sub.s ^ i) v).val : V) = (D.s ^ i) v := by
  induction i generalizing v with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
    rfl

lemma sound : Sound h.sub where
  small v := h.small _ v.property
  active v := by
    obtain ⟨i,hi⟩ := h.active _ v.property
    rw [← h.power] at hi; exact ⟨i,hi⟩
  positive v := by
    obtain ⟨i,hi⟩ := h.positive _ v.property
    rw [← h.power] at hi; exact ⟨i,hi⟩

lemma restrict {x : Frames n p V R} (hx : Good D b x) :
    Good h.sub b (fun t => x t.val) :=
  ⟨fun _ => hx.bound _, fun _ => hx.step _⟩

variable [DecidablePred P]

def extend (x : Frames n p V R) (y : Frames n p (Subtype P) R) : Frames n p V R :=
  fun v => if hv : P v then y ⟨v,hv⟩ else x v

omit [PerfectRing R p] [ZeroCast R p] [PerfectRing k p] [ZeroCast k p] in
lemma map_extend (x : Frames n p V R) (y : Frames n p (Subtype P) R) (f : R →+* k) :
    Gauge.map (Laurent.map f) (extend x y) =
      extend (Gauge.map (Laurent.map f) x) (Gauge.map (Laurent.map f) y) := by
  funext v
  rw [gauge_map_apply]
  unfold extend
  split <;> rfl

lemma extend_good {x : Frames n p V R} {y : Frames n p (Subtype P) R}
    (hx : Good D b x) (hy : Good h.sub b y) :
    Good D b (extend x y) where
  bound v := by unfold extend; split; exact hy.bound _; exact hx.bound _
  step v := by
    unfold extend
    by_cases hv : P v
    · rw [dite_eq_left hv,dite_eq_left ((h.keep v).mpr hv)]
      exact hy.step ⟨_,hv⟩
    · rw [dite_eq_right hv,dite_eq_right ((h.keep v).not.mpr hv)]
      exact hx.step v

variable [IsDomain R] {w : Window k R}

lemma extend_reach {x : Frames n p V k} {y z : Frames n p (Subtype P) k}
    (hx : Good D b x) (hyz : Reach h.sub w b y z) :
    Reach D w b (extend x y) (extend x z) := by
  induction hyz with
  | gauge hy he =>
    refine .gauge (h.extend_good hx hy) ?_
    intro v
    unfold extend
    split
    · exact he _
    · rw [inv_mul_cancel]; exact Bound.one
  | path y hy =>
    have hr := Reach.path (w := w) _ (h.extend_good (hx.map w.base) hy)
    rwa [map_extend, map_extend, gauge_map_map_id w.left_base, gauge_map_map_id w.right_base] at hr
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j

omit [DecidablePred P] in
lemma reach {x y : Frames n p V k} (hx : Good D b x)
    (hr : Reach h.sub w b (fun v => x v.val) (fun v => y v.val))
    (he : ∀ v, ¬ P v → Bound 0 ((x v)⁻¹ * y v)) :
    Reach D w b x y := by
  classical
  have ht := h.extend_reach hx hr
  have : extend (P := P) x (fun v => x v.val) = x := by funext; simp [extend]
  rw [this] at ht
  refine ht.trans (.gauge ht.endpoints.2.1 ?_)
  intro v
  unfold extend
  split
  · rw [inv_mul_cancel]; exact Bound.one
  · exact he v ‹_›

end Live

end Diagram

/-- Connectivity with fixed lattices off the live cycles. -/
lemma live_connects [Finite V] [IsAlgClosed k] [IsDomain R] [NeZero n]
    [Connectivity] (h : D.Live P) (w : Window k R) (b : ℤ) :
    ∃ m ≥ b, ∀ {x y : Frames n p V k},
      Good D b x → Good D b y →
      (∀ v, degree (x v) = degree (y v)) →
      (∀ v, ¬ P v → Bound 0 ((x v)⁻¹ * y v)) → Reach D w m x y := by
  obtain ⟨m,hm,H⟩ := Connectivity.connects n b
  refine ⟨m,hm,fun hx hy hd he => ?_⟩
  exact h.reach (hx.mono hm)
    (H h.sound w (h.restrict hx) (h.restrict hy) fun _ => hd _) he

end OAI.NumberTheory.Langlands.LatticeModifications.ADLV
