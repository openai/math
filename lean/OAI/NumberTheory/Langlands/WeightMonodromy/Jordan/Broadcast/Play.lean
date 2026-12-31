module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Broadcast.Feed.Orbit

/-!
# The plan plays the script
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Broadcast

open Label Filter

set_option autoImplicit false

variable {G E : Type} [Group G] [Field E] [NumberField E]
variable {S : Script G E} {a : ℤ} {r : ℝ} {k : ℕ} {b : Base}
variable {K : Net S a r k b}

open _root_.NumberField

abbrev Day (D t : ℕ) := Set.Icc (2 * critical D t) (t^2)

structure High (K : Net S a r k b) (D t : ℕ) where
  p : Slice K
  day : Option (Day D t)
  singleton : day = none → p.keys.card = 1

variable {D : ℕ}

instance (t : ℕ) : Finite (High K D t) :=
  Finite.of_injective (fun x ↦ (x.p,x.day)) (by
    rintro ⟨p,d,h⟩ ⟨q,c,h'⟩ e
    cases e; rfl)

namespace High

variable {t : ℕ}

def date (x : High K D t) : ℕ :=
  (x.day.map Subtype.val).getD (critical D t)

def cue (K : Net S a r k b) (D t : ℕ) (g : G) : High K D t :=
  ⟨.one K g,none,fun _ ↦ Finset.card_singleton _⟩

end High

namespace Feed

variable {s : FieldAt b} {t i : ℕ} (F : Feed K s t i)

@[implicit_reducible]
def plan (D : ℕ) : Plan s where
  Low := G
  High := High K D t
  low := K.c
  j := High.date
  set x := x.p.keys
  Late x := x.day ≠ none
  O x := F.Orbit x.p
  orb _ := F.orb

theorem plan_valid (D : ℕ) : (F.plan D).Valid D t where
  selector x := x.p.good
  critical_side := by
    rintro ⟨p,_|d,h⟩ hx
    · exact ⟨rfl,h rfl⟩
    · exact (hx (by intro e; cases e)).elim
  late_side := by
    rintro ⟨p,_|d,h⟩ hx
    · exact (hx rfl).elim
    · exact d.property
  orbit _ := F.orbit

theorem lift_low (g) (x : (F.plan D).L g) : ∃ v, F.f v = x.val :=
  F.lift _ ⟨g,x.property.symm⟩

theorem carry (x y : High K D t) (z : G)
    (hz : ∀ j ∈ S.I, z*j*z⁻¹ ∈ S.I)
    (keys : ∀ g, g ∈ x.p.keys ↔ K.c z * g ∈ y.p.keys)
    (time : Shifts s x.date y.date (F.f z)) :
    ∃ f, (F.plan D).Match x y f ∧ ∀ o g, F.Plays o g → F.Plays (f o) (z*g) := by
  obtain ⟨f,hf,h⟩ := F.transport F x.p y.p (.id _) (fun _ ↦ rfl) z hz keys
  exact ⟨f,⟨_,time,by rw [F.res]; exact keys,hf⟩,h⟩

theorem cue_pair (g : G) (i : S.I) :
    ∃ f, (F.plan D).Match (.cue K D t (i.val*g)) (.cue K D t g) f ∧
      ∀ x v, F.Plays (f (F.orb x)) v → ∃ j ∈ S.I, F.f (j*v) = x.val := by
  have hz := S.I.inv_mem i.property
  obtain ⟨f,hf,h⟩ := F.carry (.cue K D t (i.val*g)) (.cue K D t g) i.val⁻¹
    (fun _ hj ↦ S.I.mul_mem (S.I.mul_mem hz hj) (S.I.inv_mem hz))
    (by simp [High.cue,Slice.one, inv_mul_eq_iff_eq_mul])
    (by
      change Shifts s (critical D t) (critical D t) _
      simpa [Shifts] using F.tiny hz)
  refine ⟨f,hf,fun x v hv ↦ ?_⟩
  obtain ⟨u,hu⟩ := F.lift_vert x
  obtain ⟨j,hj,e⟩ := F.pin_pair _ hv (h _ u ⟨x,rfl,hu⟩)
  refine ⟨_,S.I.mul_mem i.property hj,?_⟩
  rw [mul_assoc,map_mul,e,← map_mul,mul_inv_cancel_left,hu]

variable {n slots : ℕ} {cap : ℝ} {c : Calendar} (hc : c.Valid D t n slots a r K.H cap)
  (p : Slice K)

def target (u : Option G) : Slice K := (u.map (Slice.one K)).getD p

def slot (u : Option G) (d : ℕ) : High K D t :=
  ⟨(target p u).spin d, some ⟨c.slot d,hc.late d⟩, by simp⟩

omit [NumberField E] in
theorem start (u) : (slot hc p u 0).p.keys = (target p u).keys :=
  Slice.spin_zero _

theorem slide (u : Option G) {d : ℕ} (hd : d ≤ slots) :
    ∃ f, (F.plan D).Match (slot hc p u 0) (slot hc p u d) f ∧
      ∀ o g, F.Plays o g → F.Plays (f o) (S.w ^ d * g) := by
  rw [← zpow_natCast]
  refine F.carry _ _ _ (fun _ ↦ K.stable d) (fun g ↦ ?_) ?_
  · rw [start]
    exact (Slice.mem_spin ..).symm
  · change Shifts s (c.slot 0) (c.slot d) _
    unfold Shifts
    rw [hc.shift hd]
    exact F.shifts _

def air : Show G (F.plan D).board where
  lo x g := F.f g = x.val
  hi x g := F.f g = x.val
  price x := c.price x.date
  low g := g
  cue := High.cue K D t
  slot := slot hc p
  price_nn _ := c.price_nn _
  lo_surj := F.lift_low _
  hi_surj := F.lift_vert
  vertex _ := F.inhabited_vert _
  low_vertex g := ⟨⟨_,F.res g⟩⟩
  orb_surj _ := Quotient.mk_surjective

theorem plays : (F.air hc p).Plays S n slots k i cap where
  lo_near e e' := F.close (e.trans e'.symm)
  hi_near e e' := F.close (e.trans e'.symm)
  orbit := F.pin
  edge := by
    rintro l h x y ⟨w,hw,-,bd,yx⟩
    obtain ⟨u,eu⟩ := F.lift_low l x
    obtain ⟨v,ev⟩ := F.lift_vert y
    obtain ⟨z,ez,m,hm,hb⟩ := F.charge h.date w hw bd
      ⟨v*u⁻¹,by rw [map_mul,map_inv,eu,ev,yx,mul_inv_cancel_right]⟩
    refine ⟨u,z*u,m,eu,?_,by rwa [mul_inv_cancel_right],hb.trans (hc.cover _)⟩
    change F.f _ = _
    rw [map_mul,ez,eu,yx]
  low_close {_ x u} e := K.close (by rw [← F.res u,e]; exact x.property)
  critical _ h := h rfl
  cue_price _ := hc.cue
  cue_close {g x v} e := K.close (by
    rw [← F.res v,e]
    exact Finset.mem_singleton.mp x.property)
  cue_match := F.cue_pair
  late _ _ _ e := by cases e
  slot_price _ _ hd := by rw [K.speed]; exact hc.cost hd
  slot_close {g x v} e := K.close (by
    rw [← F.res v,e]
    have h : s.res x.val ∈ (slot hc p (some g) 0).p.keys := x.property
    rw [start] at h
    exact Finset.mem_singleton.mp h)
  slot_match := F.slide hc p

end Feed
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Broadcast
