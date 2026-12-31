module

public import OAI.NumberTheory.Langlands.LatticeModifications.Windlass.Player
public import OAI.NumberTheory.Langlands.LatticeModifications.Regime

/-!
# Pressure controls in terms of actual schedules and units
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windlass

open Set Supply

variable {Leg : Type} [Fintype Leg] (c : ClockData Leg)

structure Console (p : ℕ) where
  order : ℕ → Bool → List Leg
  side : Col → Bool
  x : Badge → Chip
  active : Face
  player : ∀ l, Player c p l

structure Query where
  reference : ℕ → Leg → ℝ
  score : Badge → ℝ
  d : Col → Request c

variable {c} {p : ℕ}

omit [Fintype Leg] in
/-- Chip price contribution in target panel coordinates. -/
def Query.effective (q : Query c) (x : Badge → Chip) (b : Badge) : c.Panel → ℝ :=
  (x b).width • (q.d b.col).1

def Query.ratio (q : Query c) (b : Badge) : ℝ :=
  c.vol (q.reference b.slot) / (q.d b.col).2

namespace Console

variable (C : Console c p)

abbrev list (a : Col) : List Leg := C.order a.1 (C.side a)

variable (q : Query c)

def Ready : Prop :=
  ∀ a ∈ C.active, Legit c p (C.list a) (q.d a)

def schedule : Schedule c where
  side := C.side
  reference := q.reference
  score := q.score
  color a := (C.player (C.list a)).color (q.d a)

def gain (a : Col) : ℝ :=
  if a ∈ C.active then (C.player (C.list a)).z (q.d a) else 1

lemma gain_pos (a : Col) : 0 < C.gain q a := by
  unfold gain
  split
  · exact Player.pos ..
  · exact zero_lt_one

def chips (b : Badge) : Chip :=
  { C.x b with
    width := (C.x b).width * C.gain q b.col
    width_pos := mul_pos (C.x b).width_pos (C.gain_pos q _) }

lemma flight {I : Type} {U : UFrame I} {A : Badges} {m : I → Badge → Micro}
    (h : Flight U A C.x m) : Flight U A (C.chips q) m :=
  ⟨h.big, h.compare, ⟨h.royal.ratio⟩⟩

section Settle

variable (h : C.Ready q)
include h

lemma plays {a} (ha : a ∈ C.active) :
    c.Played p (C.list a) (q.d a).1 (q.d a).2 (C.gain q a) ((C.schedule q).color a) := by
  rw [gain, ite_eq_left ha]
  exact (C.player _).plays (h a ha)

lemma pitch {b : Badge} (hb : b.col ∈ C.active) :
    c.span ((C.chips q b).width • c.len ((C.schedule q).color b.col)) =
      q.effective C.x b := by
  rw [map_smul, chips, mul_smul, (C.plays q h hb).fee]
  rfl

lemma ratio {b : Badge} (hb : b.col ∈ C.active) :
    (C.schedule q).ratio b = q.ratio b := by
  simp only [Schedule.ratio, Query.ratio, ClockData.speed, inv_pow, Finset.prod_inv_distrib,
    (C.plays q h hb).base, div_eq_mul_inv]
  rfl

variable {A : Badges} (used : ∀ b ∈ A, b.col ∈ C.active)
include used

lemma strict : (C.schedule q).Strict p C.order A := by
  intro b hb
  have h' := C.plays q h (used b hb)
  exact ⟨h'.strict,h'.spread⟩

/-- The rank unit, computed on the request and the pre-retuning
chip settings. Parameters of course refer to actual gear geometry. -/
lemma unit (g : Gears) (m : Badge → Micro) :
    A.unit g (C.schedule q) (C.chips q) m =
      ∏ i ∈ A.slots, g.unit c.totalDim (A.atSlot i) q.ratio C.x m := by
  change A.unit g (C.schedule q) C.x m = _
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Gears.unit]
  split
  · congr 3
    apply Finset.sup'_congr _ rfl
    intro b hb
    rw [C.ratio q h (used b (Badges.mem_atSlot.mp hb).1)]
  · rfl

end Settle

/-- Through compact variation, the *functions* giving all chips
vary in a finite set; clock range is compactly contained in
the chamber for each active color name. -/
theorem compact (s : Set (Query c))
    (hc : ∀ a ∈ C.active, ∃ K, IsCompact K ∧
      (∀ d ∈ K, Legit c p (C.list a) d) ∧ (∀ t ∈ s, t.d a ∈ K)) :
    (∀ t ∈ s, C.Ready t) ∧
    (C.chips '' s).Finite ∧
    ∀ a ∈ C.active, Enclosed c p (C.list a) ((fun t => (C.schedule t).color a) '' s) := by
  choose K hc hl hs using hc
  have h (a) (ha) := (C.player _).controls (hc a ha) (hl a ha)
  refine ⟨fun t ht a ha => hl a ha _ (hs a ha t ht), ?_, ?_⟩
  · let mode t (a : C.active) := C.gain t a
    have fact : Function.FactorsThrough C.chips mode := by
      intro t u e
      funext b
      refine Chip.ext (congrArg ((C.x b).width * ·) ?_) rfl rfl
      by_cases ha : b.col ∈ C.active
      · exact congrFun e ⟨_,ha⟩
      · simp [gain, ha]
    have mf : (mode '' s).Finite := by
      refine (Set.Finite.pi (fun a : C.active => (h _ a.property).1)).subset ?_
      rintro _ ⟨t,ht,rfl⟩ a _
      rw [show mode t a = _ from ite_eq_left a.property]
      exact mem_image_of_mem _ (hs _ a.property _ ht)
    rw [Function.factorsThrough_iff] at fact
    obtain ⟨e,he⟩ := fact
    rw [he,image_comp]
    exact mf.image e
  · intro a ha
    obtain ⟨t,ht,hincl,hsub⟩ := (h a ha).2
    refine ⟨_, ht, hincl, ?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact hsub (mem_image_of_mem _ (hs a ha u hu))

end Console

end OAI.NumberTheory.Langlands.LatticeModifications.Windlass
