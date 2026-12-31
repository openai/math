module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Limit
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Good
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Wave
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Trials
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Controller.ControllerLimit
import OAI.NumberTheory.Langlands.EntropySplit
import Mathlib.Data.Finset.Dedup

/-!
# Dictionary checkpoints

Write out semantics of `compress`, `tensPi`, thermal states.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression.Dictionary

open EN

/-! ## Tensor product: can build literally by tensoring in any order -/

namespace Tensor

variable {K : LabelKit} {ι : Type*} (A : ι → Lab K)

@[expose] public def label : List ι → Lab K
  | [] => K.unit
  | i::l => (A i).prod (label l)

variable {A} {H : Geo K}

@[expose] public def nest (x : ∀ i, A i) : (l : List ι) → label A l
  | [] => ()
  | i::l => (x i, nest x l)

@[expose] public def product (x : ∀ i, State H (A i)) :
    (l : List ι) → State H (label A l)
  | [] => (0 : State H K.unit)
  | i::l => x i ⊗ₑ product x l

/-- Compute `tensPi` as an actual product in any order (right associated,
ending with a dummy unit). -/
public theorem in_order [Fintype ι] {L : Lab K} (p : Lab.Parts L A)
    (l : List ι) (h : l.Nodup) (hall : ∀ i, i ∈ l) :
    ∃ e : L.Gate (label A l),
      (∀ v, e v = nest (fun i => p.get i v) l) ∧
      ∀ (H : Geo K) (x : ∀ i, State H (A i)),
        push e (tensPi p x) = product x l := by
  classical
  have hb : ∀ (l : List ι), l.Nodup →
      Lab.Parts.Build A l.toFinset (label A l) (fun x => nest x l) := by
    intro l
    induction l with
    | nil => exact fun _ => .nil
    | cons i l ih =>
      rw [List.toFinset_cons, List.nodup_cons]
      exact fun g => .cons (by simpa using g.1) (ih g.2)
  have b := hb l h
  have hs : l.toFinset = Finset.univ := by ext; simp [hall]
  rw [hs] at b
  let e : L.Gate (label A l) :=
    ⟨p.equiv.trans (Equiv.ofBijective _ b.bijective),
      (b.isMap_iff L p.equiv).mpr fun i _ => p.isMap i⟩
  refine ⟨e, fun _ => rfl, ?_⟩
  intro H x
  suffices tensPi p x = push e.symm (product x l) by rw [this, push_push_symm]
  rw [← tile_id_eq, tile_id_tensPi, tile_push]
  have hp : ∀ (l : List ι), l.Nodup →
      ∏ i ∈ l.toFinset, tile (p.get i) (x i) =
        tile (fun v => nest (p.equiv v) l) (product x l) := by
    intro l
    induction l with
    | nil => intro; rw [List.toFinset_nil, Finset.prod_empty]; rfl
    | cons i l ih =>
      rw [List.nodup_cons, List.toFinset_cons]
      intro g
      rw [Finset.prod_insert (by simpa using g.1), ih g.2]
      rfl
  exact hs ▸ hp l h

end Tensor

variable {H : Geo finiteKit}

open Controller _root_.Filter in
/-- The averaging prescription used to define the thermal state is
also the controller prescription of heat:average. The plus sign in
the gate means the corresponding *reading* uses the negative shift,
equivalently indexing the controllers oppositely. -/
public theorem thermal [Split H] (A : ALab finiteKit) (T : ℝ) (x : State H A.lab) :
    ∃ (σ : ∀ C : Lab finiteKit, (C → A) → Lab.Gate (C.prod A.lab) (C.prod A.lab))
      (b : ∀ C : Lab finiteKit, State H (C.prod A.lab)),
      (∀ C f i, σ C f i = (i.1, i.2 + f i.1)) ∧
      (∀ C z,
        ∑ f ∈ Set.finite_univ.toFinset,
            dist (b C) (push (σ C f) (anchor H C T ⊗ₑ x)) ^ 2 ≤
        ∑ f ∈ Set.finite_univ.toFinset,
            dist z (push (σ C f) (anchor H C T ⊗ₑ x)) ^ 2) ∧
      (∀ ε > 0, ∃ C : Lab finiteKit, ∀ D B : Lab finiteKit, Lab.Gate D (B.prod C) →
        dist (b D) (anchor H D T ⊗ₑ average A T x) < ε) := by
  refine ⟨op A, center A T x, fun _ _ _ => rfl, fun C z => ?_, fun ε h => ?_⟩
  · simpa only [orbit, geoEnergy, one_mul] using (orbit_mean A T x C).min z
  · let : Nonempty (Lab finiteKit) := ⟨finiteKit.unit⟩
    have h' := (tendsto_center A T x).eventually (gt_mem_nhds h)
    rw [larger, Filter.Eventually, mem_iInf_of_directed] at h'
    · obtain ⟨C, k⟩ := h'
      exact ⟨C, fun D B g => k ⟨B, ⟨g⟩⟩⟩
    · intro C D
      refine ⟨C.prod D, ?_, ?_⟩
      · exact principal_mono.mpr (fun _ => Extends.trans ⟨_, ⟨Lab.Gate.swap ..⟩⟩)
      · exact principal_mono.mpr (fun _ => Extends.trans ⟨_, ⟨Lab.Gate.refl _⟩⟩)

/-- The blend in `Box.state` really is the prescribed fraction between
the midpoint (of its two translates) and the unsmoothed input. -/
public theorem smooth {A : Lab finiteKit} (e : A.Gate A) (s : Scale)
    (x : State H A) :
    let y := blend e s.α x
    ∃ z,
       dist z (push e y) = 1 / 2 * dist (push e y) (push e.symm y) ∧
       dist z (push e.symm y) = 1 / 2 * dist (push e y) (push e.symm y) ∧
       dist y z = s.α * dist z x ∧
       dist y x = (1 - s.α) * dist z x := by
  dsimp
  refine ⟨interp _ _ _, dist_interp_left _ _ (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  · rw [dist_interp_right _ _ (by norm_num) (by norm_num)]
    norm_num
  · nth_rw 1 [blend_eq e s.α_pos s.α_le]
    exact dist_interp_left _ _ s.α_pos.le s.α_le
  · nth_rw 1 [blend_eq e s.α_pos s.α_le]
    exact dist_interp_right _ _ s.α_pos.le s.α_le

attribute [local instance] Closure.actAPI Closure.finiteAPI

/-- `extract` is exactly the nearest-product reading after joint heating. -/
public theorem extraction {A N M : Lab finiteKit} (x : State H ((A.prod N).prod M)) (T : ℝ) :
    ∃ ξ : Tits (State H ((A.prod N).prod M)),
      (∀ t : ℝ, 0 ≤ t → ξ.ray 0 t = (anchor H A t ⊗ₑ anchor H N (-t)) ⊗ₑ 0) ∧
      ∃ a, ∀ b c,
          dist (ξ.ray x (2 * T)) (a ⊗ₑ extract T x) ≤ dist (ξ.ray x (2 * T)) (b ⊗ₑ c) :=
  ⟨joint H A N M, fun _ => ActAPI.joint_spec _ _ _ _, _, splitProj_min _⟩

variable {w : ℝ} {ι B : Type} [Fintype ι] [AddCommGroup B] [Finite B]
  {M : Lab finiteKit} {D : ALab finiteKit}
  {m : Msg ι B M} {J : Mark ι B D}
  {T : ℝ} {x : State H D.lab}

/-- In any good trial the signal prescription is realized in actual charts. -/
public theorem signal (g : Good H w) (j : J.Valid) (h : Caps D x 0 T)
    {t : Trial ι B M} {δ} (p : t.Good m J δ) :
    let a := t.stage.a
    (∃ (R P : Lab finiteKit)
      (e : a.C.lab.Gate (R.prod (D.lab.prod P))), a.IsChart (t.mark J) e) ∧
    (∀ (R P : Lab finiteKit) (e : a.C.lab.Gate (R.prod (D.lab.prod P))),
      a.IsChart (t.mark J) e →
      push e (a.signal (t.mark J) T x) = anchor H R T ⊗ₑ x ⊗ₑ 0) := by
  have k := FiniteAPI.covers (t.mark_valid j) p.valid.covers
  exact ⟨k.chart, fun _ _ _ e => k.signal e g h⟩

/-- The operational limit `compress` is attained. -/
public theorem limit (g : Good H w) (hm : m.Valid) (j : J.Valid) (h : Caps D x 0 T) :
    (∀ ε > 0, ∃ t : Trial ι B M, t.Good m J ε ∧ t.stage.Full m.σ) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ t : Trial ι B M, t.Good m J δ →
      dist (extract T (t.input m J T x)) (compress m J T x) ≤ ε * T * √w) := by
  have k := FiniteAPI.trials hm j
  refine ⟨fun _ => k.full, fun ε he => ?_⟩
  obtain ⟨_, d, u⟩ := k.uniform he
  exact ⟨_, d, fun t p => (u t p g h).1⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Compression.Dictionary
