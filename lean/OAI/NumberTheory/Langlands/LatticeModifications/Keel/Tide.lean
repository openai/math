module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.Pivot
public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.Hinge

/-!
# Staggering in the flat fog

At a fixed-width test word, let `T` denote the operation of evaluating
an ordinary plate profile there; we state explicitly the compatibility
with ordinary cuts and rate limits that we use. Both ordinary tests and
the converted signed tests can be treated this way.

Horizontal cuts at y then agree with those at any live y+o(1). Thus
interlocking makes the horizontal fee a summand of vertical fees in
the same region, shown by a hinge through a neighboring fee.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Keel

open PIT Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {p : Lamps M} {C : Ac} [Abel C] {X : C}

/-- Limiting price via quotations. -/
def Floats (J : UFrame ℕ) (s : Station I) (x : Qty)
    (P Q : ℕ → Plate p) (r : ℝ) : Prop :=
  ∃ f : ℕ → ℝ, Tendsto f J.f (𝓝 r) ∧
    ∀ᶠ j in J.f, ∀ A m, OrdMark s x A m →
      Tendsto (plateQuote s (P j) (Q j) A m) s.U.f (𝓝 (f j))

/-- Passing a profile of plates to a lattice. -/
structure Tide (J : UFrame ℕ) (s : Station I) (x : Qty)
    (T : (ℕ → Plate p) → Sb X) : Prop where
  le {P Q} : (∀ᶠ j in J.f, OrdLE s x (P j) (Q j)) → T P ≤ T Q
  sup (P Q) : T (fun j => P j ⊔ Q j) = T P ⊔ T Q
  inf (P Q) : T (fun j => P j ⊓ Q j) = T P ⊓ T Q
  eq {P Q P' Q' r} :
    Floats J s x P Q r → Floats J s x P' Q' r →
    (∀ᶠ j in J.f, OrdLE s x ((P' j).push p.τ) (Q' j)) →
    T Q = T Q' → T Q ≤ T P → T P ≤ T P' → T P = T P'

variable {J : UFrame ℕ} {s : Station I} {x : Qty}
variable {k : ℚ → Bool → Plate p} {v : ℕ → ℚ → Bool → Plate p}
variable {a A : ℚ} {ε : ℕ → ℚ}
variable {T : (ℕ → Plate p) → Sb X}

/-- Stagger-near y. -/
structure Neighbor (J : UFrame ℕ) (F : Supply.Face) (A : ℚ)
    (x : Qty) (y : ℚ) (u : ℕ → ℚ) : Prop where
  live : ∀ᶠ j in J.f, XP.Live F A x (u j)
  limit : Tendsto u J.f (𝓝 y)

theorem Neighbor.const {F : Supply.Face} {y : ℚ} (hy : XP.Live F A x y) :
    Neighbor J F A x y (fun _ => y) :=
  ⟨Eventually.of_forall fun _ => hy, tendsto_const_nhds⟩

namespace Tide

variable (H : Tide J s x T) (L : Laminate J s k v a A ε) {y : ℚ} {u w : ℕ → ℚ}

include H L

theorem low (hu : Neighbor J s.F A x y u) :
    T (fun j => k (u j) true) = T (fun j => v j 0 true) := by
  exact le_antisymm
    (H.le <| hu.live.mono fun j h => (L.low j h).1)
    (H.le <| hu.live.mono fun j h => (L.low j h).2)

/-- Stagger-independent horizontal high plate. -/
theorem high (hu : Neighbor J s.F A x y u) (hw : Neighbor J s.F A x y w) :
    T (fun j => k (u j) false) = T (fun j => k (w j) false) := by
  obtain ⟨r,rc,rq⟩ := L.continuous x
  have price {u} (h : Neighbor J s.F A x y u) :
      Floats J s x (fun j => k (u j) false) (fun j => k (u j) true) (r y) :=
    ⟨_, (rc.tendsto y).comp h.limit, h.live.mono fun _ h => rq _ h⟩
  have key {u w} (hu : Neighbor J s.F A x y u)
      (hw : Neighbor J s.F A x y w) (h : ∀ᶠ j in J.f, w j ≤ u j) :
      T (fun j => k (u j) false) = T (fun j => k (w j) false) := by
    apply H.eq (price hu) (price hw)
      (hw.live.mono fun _ h => L.horizontal.kill h)
      ((H.low L hu).trans (H.low L hw).symm)
    · exact H.le <| hu.live.mono fun _ h => L.horizontal.low h
    · apply H.le
      filter_upwards [hu.live, hw.live, h] with j hj hj' hj''
      exact L.horizontal.anti hj hj' (sub_nonneg.mpr hj'') false
  have : (∀ᶠ j in J.f, w j ≤ u j) ∨ (∀ᶠ j in J.f, u j ≤ w j) :=
    Ultrafilter.eventually_or.mp (Eventually.of_forall fun _ => le_total _ _)
  exact this.elim (key hu hw) fun h => (key hw hu h).symm

/-- Vertical antitonicity. -/
theorem v_anti (hu : ∀ᶠ j in J.f, XP.Live s.F A x (u j))
    (hw : ∀ᶠ j in J.f, XP.Live s.F A x (w j))
    (h : ∀ᶠ j in J.f, u j ≤ w j) (c : Bool) :
    T (fun j => v j (w j) c) ≤ T (fun j => v j (u j) c) := by
  apply H.le
  filter_upwards [hw, hu, h] with j hw hu h
  exact (L.vertical j).anti hw hu (sub_nonneg.mpr h) c

theorem v_zero (hu : ∀ᶠ j in J.f, XP.Live s.F A x (u j)) (c : Bool) :
    T (fun j => v j (u j) c) ≤ T (fun j => v j 0 c) :=
  H.v_anti L
    (hu.mono fun _ h => XP.live_zero (L.pos.trans L.wide) h.white)
    hu (hu.mono fun _ h => h.nonneg) c

/-- Summand from any three consecutive staggered live fees. -/
theorem hinge {z : ℕ → ℚ}
    (hy : XP.Live s.F A x y) (hz : Neighbor J s.F A x y z)
    (hu : Neighbor J s.F A x y u) (hw : Neighbor J s.F A x y w)
    (zu : ∀ᶠ j in J.f, z j + ε j ≤ u j)
    (uw : ∀ᶠ j in J.f, u j + ε j ≤ w j) :
    Hinge (T fun _ => k y false) (T fun _ => k y true)
      (T fun j => v j (u j) false) (T fun j => v j (u j) true)
      (T fun j => v j (w j) false) where
  nested := H.le <| Eventually.of_forall fun _ => L.horizontal.low hy
  hi := by
    rw [H.high L (.const hy) hz]
    apply H.le
    filter_upwards [hz.live, hu.live, zu] with j hz hu h
    exact (L.lock j x).enter hz hu h
  lo := by rw [H.low L (.const hy)]; exact H.v_zero L hu.live _
  section_le := H.v_anti L hu.live hw.live
    (uw.mono fun j h => (le_add_of_nonneg_right (L.nonneg j)).trans h) _
  span := by
    rw [H.high L (.const hy) hw, H.low L (.const hy), ← H.sup]
    exact H.le <| hw.live.mono fun j h => (L.lock j x).keep h
  embed := by
    rw [H.low L (.const hy), ← H.inf]
    apply H.le
    filter_upwards [hu.live, hw.live, uw] with j hu hw h
    exact (L.lock j x).embed hu hw h

end Tide

namespace Laminate

variable (L : Laminate J s k v a A ε) {y : ℚ}

include L

theorem margin (hy : XP.Live s.F a x y) : y < XP.cap s.F A x := by
  refine hy.le.trans_lt (mul_lt_mul_of_pos_right L.wide ?_)
  refine Finset.sum_pos' (fun _ _ => hy.white.nonneg _) ?_
  obtain ⟨⟨r,k⟩,h⟩ := L.face
  obtain ⟨k',h'⟩ := hy.white.positive r (Finset.mem_image_of_mem _ h)
  exact ⟨(r,k'), by_contra fun ht => h'.ne' (hy.white.supports _ ht), h'⟩

theorem live (hy : XP.Live s.F a x y) : XP.Live s.F A x y :=
  ⟨hy.white, hy.nonneg, (L.margin hy).le⟩

theorem stagger (hy : XP.Live s.F a x y) {t : ℚ} (ht : 0 ≤ t) :
    Neighbor J s.F A x y (fun j => y + t * ε j) := by
  have e : Tendsto (fun j => y + t * ε j) J.f (𝓝 y) := by
    simpa using tendsto_const_nhds (x := y) |>.add (L.limit.const_mul t)
  refine ⟨?_,e⟩
  filter_upwards [e.eventually (gt_mem_nhds (L.margin hy))] with j hj
  exact ⟨hy.white, add_nonneg hy.nonneg (mul_nonneg ht (L.nonneg j)), le_of_lt hj⟩

end Laminate

/-- Stagger fee increase. -/
def stagger (ε : ℕ → ℚ) (t : ℚ) (j : ℕ) := t * ε j

theorem Tide.hinge₂
    (H : Tide J s x T) (L : Laminate J s k v a A ε) {y : ℚ}
    (hy : XP.Live s.F a x y) :
    Hinge (T fun _ => k y false) (T fun _ => k y true)
      (T fun j => v j (y + stagger ε 1 j) false)
      (T fun j => v j (y + stagger ε 1 j) true)
      (T fun j => v j (y + stagger ε 2 j) false) :=
  H.hinge L (L.live hy) (.const <| L.live hy) (L.stagger hy zero_le_one)
    (L.stagger hy (by norm_num))
    (Eventually.of_forall fun _ => by simp [stagger])
    (Eventually.of_forall fun _ => by simp [stagger, two_mul, add_assoc])

/-- Staggers may go in either direction at positive yaw. -/
theorem Laminate.stagger_signed (L : Laminate J s k v a A ε)
    {y : ℚ} (hy : XP.Live s.F a x y) (hpos : 0 < y) (t : ℚ) :
    Neighbor J s.F A x y (fun j => y + Keel.stagger ε t j) := by
  have e : Tendsto (fun j => y + Keel.stagger ε t j) J.f (𝓝 y) := by
    simpa [Keel.stagger] using tendsto_const_nhds (x := y) |>.add (L.limit.const_mul t)
  refine ⟨?_,e⟩
  exact (e.eventually (Icc_mem_nhds hpos (L.margin hy))).mono fun _ h =>
    ⟨hy.white, h.1, h.2⟩

theorem Tide.hinge_signed
    (H : Tide J s x T) (L : Laminate J s k v a A ε) {y : ℚ}
    (hy : XP.Live s.F a x y) (hpos : 0 < y) (t : ℚ) :
    Hinge (T fun _ => k y false) (T fun _ => k y true)
      (T fun j => v j (y + stagger ε t j) false)
      (T fun j => v j (y + stagger ε t j) true)
      (T fun j => v j (y + stagger ε (t + 1) j) false) :=
  H.hinge L (L.live hy)
    (L.stagger_signed hy hpos (t - 1))
    (L.stagger_signed hy hpos t)
    (L.stagger_signed hy hpos (t + 1))
    (Eventually.of_forall fun _ => by simp [stagger, add_assoc, sub_mul])
    (Eventually.of_forall fun _ => by simp [stagger, add_assoc, add_mul])

end OAI.NumberTheory.Langlands.LatticeModifications.Keel
