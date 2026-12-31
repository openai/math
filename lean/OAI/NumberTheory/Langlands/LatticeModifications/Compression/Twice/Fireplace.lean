module

import OAI.NumberTheory.Langlands.Tits.BusemannPairing
import OAI.NumberTheory.Langlands.EN.CapAlg
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ActAPI
public import OAI.NumberTheory.Langlands.EN.CanvasBasic
public import OAI.NumberTheory.Langlands.EN.HeatOps
public import OAI.NumberTheory.Langlands.EN.Direction
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.JointHeat
import OAI.NumberTheory.Langlands.EN.HeatSplitClosure

/-!
# Twice: heat algebra

Apply heat or cooling to tiles. Complementary activations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice

open EN

open Lab Canvas
variable {H : Geo finiteKit} {T r : ℝ}
variable {A B C D M : Lab finiteKit}

lemma dist_cool (p : Piece A B) (x y : State H A) (ht : 0 ≤ T) :
    dist (cool p x T) (cool p y T) ≤ dist x y := by
  rw [cool_eq _ p ht, cool_eq _ p ht, dist_warm]
  exact dist_heat_le ..

variable {x : State H A} {y : State H C} {f : A → C}

lemma chart (h : Close r (tile id x) (tile f y)) :
    ∃ e : Gate A C, (∀ a, e a = f a) ∧ dist (push e x) y ≤ r := by
  obtain ⟨z, hz, d⟩ := h.at_tile
  obtain ⟨e, he, hy⟩ := tile_eq_tile.mp hz.symm
  exact ⟨e, he, by rwa [← hy, dist_push]⟩

lemma of_chart (e : Gate A C) (he:∀ a, e a = f a) (h : dist (push e x) y ≤ r) :
    Close r (tile id x) (tile f y) := by
  rw [tile_gen id e, ← funext he]
  exact close_tile _ h

lemma fire (h : Close r (tile id x) (tile f y))
    (p : Piece A B) (q : Piece C D) (same:∀ i j, p i = p j ↔ q (f i) = q (f j)) (T : ℝ) :
    Close r (tile id (heat p x T)) (tile f (heat q y T)) := by
  obtain ⟨e, he, h⟩ := chart h
  apply of_chart e he
  rw [push_heat e p q (by simpa only [he])]
  exact (dist_heat_le ..).trans h

lemma ice (h : Close r (tile id x) (tile f y))
    (p : Piece A B) (q : Piece C D)
    (same:∀ i j, p.compl i = p.compl j ↔ q.compl (f i) = q.compl (f j))
    (ht : 0 ≤ T) :
    Close r (tile id (cool p x T)) (tile f (cool q y T)) := by
  obtain ⟨e, he, h⟩ := chart (fire h _ _ same T)
  apply of_chart e he
  rwa [cool_eq _ p ht, cool_eq _ q ht, push_warm, dist_warm]

lemma smoke (h : Close r (tile id x) (tile f y))
    (p : Piece A B) (q : Piece C D)
    (same:∀ i j, p i = p j ↔ q (f i) = q (f j)) :
    |entropy p x - entropy q y| ≤ √(rate H D) * r := by
  obtain ⟨e, he, h⟩ := chart h
  rw [← entropy_push_of e p q (by simpa only [he])]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
  rw [mul_comm]; exact abs_entropy_sub ..

lemma cool_fst (ht : 0 ≤ T) (x : State H A) (y : State H B) :
    cool (.fst ..) (x ⊗ₑ y) T = warm x (-T) ⊗ₑ y := by
  rw [cool_eq _ _ ht]
  change warm (heat (.snd A B) _ _) _ = _
  rw [heat_snd _ _ ht, warm_tens, warm_warm]
  simp

lemma cool_comp_fst (ht : 0 ≤ T) (p : Piece A C) (x : State H A) (y : State H B) :
    cool (p.comp (.fst ..)) (x ⊗ₑ y) T = cool p x T ⊗ₑ y := by
  rw [cool_eq _ _ ht, cool_eq _ _ ht,
    heat_eq (p.comp (.fst A B)).compl (p.compl.prod (.all _)) (fun _ _ => Iff.rfl),
    heat_prod, heat_all _ ht, warm_tens, warm_neg]

section Activation

variable {K N : ALab finiteKit} [Split H] {z: State H ((K.lab.prod N.lab).prod M)}

private lemma apart (h : Ready K N T z) :
    let e := Lab.Gate.assoc K.lab N.lab M
    ∃ y, dist (push e (heat (catPiece ..) z T))
      (anchor H K.lab T ⊗ₑ y) ≤ 2 * √(T* deficit T z) := by
  intro e
  let := heatSplitAPI
  have t := h.nonneg
  have a := HeatSplitAPI.heat_split K (h.low.push e _ _)
    (High.push h.catalyst e _ (fun _ _ => rfl)) t (by rw [sub_zero])
  dsimp only at a
  rw [zero_add, entropy_push_of e (catPiece ..) _ (fun _ _ => Iff.rfl),
    neg_zero, zero_mul, zero_sub] at a
  rw [push_heat e _ (.fst ..) (fun _ _ => Iff.rfl)]
  refine ⟨_, le_of_sq_le_sq (a.trans ?_) (by positivity)⟩
  have nh := h.deficit_nonneg
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h.cat_le_deficit t]

def firstHeat (z : State H ((A.prod B).prod M)) (T : ℝ) :=
  heat (catPiece ..) z T

def chill (z : State H ((A.prod B).prod M)) (T : ℝ) :=
  cool (noisePiece ..) (firstHeat z T) T

def flame (z : State H ((A.prod B).prod M)) (T : ℝ) :=
  heat (.snd ..) (firstHeat z T) T

lemma flame_cost (h : Ready K N T z) (u : State H M) :
    dist (flame z T)
      ((anchor H K.lab T ⊗ₑ anchor H N.lab T) ⊗ₑ warm u T) ≤
    dist (chill z T) ((anchor H K.lab T ⊗ₑ 0) ⊗ₑ u) + 4 * √(T * deficit T z) := by
  let e := Lab.Gate.assoc K.lab N.lab M
  let m := Piece.snd N.lab M
  let p := m.comp (.snd K.lab _)
  let q := (Piece.all K.lab).prod m
  let A := anchor H K.lab T
  let B := anchor H N.lab T ⊗ₑ warm u T
  let X := push e (firstHeat z T)
  have t := h.nonneg
  rw [flame, chill, cool_eq _ _ t, ← dist_push e, ← dist_warm (warm ..) _ T, warm_warm_neg,
    warm_tens, warm_tens, zero_warm, ← dist_push e (heat (noisePiece ..).compl ..),
    push_heat e _ p (fun _ _ => Iff.rfl), push_heat e _ q (fun _ _ => Iff.rfl),
    push_assoc, push_assoc]
  change dist (heat p X T) (A ⊗ₑ B) ≤ dist (heat q X T) (warm A T ⊗ₑ B) + _

  obtain ⟨y, hy⟩ := apart h
  change dist X (A ⊗ₑ y) ≤ _ at hy
  have d : dist (heat p (A ⊗ₑ y) T) (A ⊗ₑ B) =
      dist (heat q (A ⊗ₑ y) T) (warm A T ⊗ₑ B) := by
    rw [heat_comp_snd, heat_prod, heat_all _ t]
    simp
  linarith only [dist_triangle (heat p X T) (heat p (A ⊗ₑ y) T) (A ⊗ₑ B),
    dist_triangle_left (heat q (A ⊗ₑ y) T) (warm A T ⊗ₑ B) (heat q X T),
    d, hy, dist_heat_le p X (A ⊗ₑ y) T, dist_heat_le q X (A ⊗ₑ y) T]
end Activation

lemma chill_decay (p : Piece B D) (q : Piece A C) (x : State H (A.prod B)) (ht : 0 ≤ T) :
    entropy (p.comp (.snd ..)) (cool (q.comp (.fst ..)) x T) ≤
      entropy (p.comp (.snd ..)) x := by
  let u := readDir H (p.comp (.snd A B))
  let v := coolDir H (q.comp (.fst A B))
  have pair : -pairing u v = 0 := by
    refine tendsto_nhds_unique (u.tendsto_pairing v 0) (Filter.tendsto_congr' ?_ |>.mpr
      tendsto_const_nhds)
    filter_upwards [Filter.eventually_ge_atTop 0] with t ht
    change entropy (p.comp (.snd ..)) (cool (q.comp (.fst ..)) 0 t) / t = 0
    rw [← show (0 : State H A) ⊗ₑ (0 : State H B) = 0 from H.prod_zero ..,
      cool_comp_fst ht, entropy_comp_snd, entropy_zero, zero_div]
  rw [← sub_nonpos, entropy, entropy, Tits.busemann_sub]
  exact (u.busemann_ray_le v x ht).trans (by rw [neg_mul, ← mul_neg, pair, mul_zero])

lemma chill_commute (p : Piece A B) (q : Piece A D)
    (x : State H A) (ht : 0 ≤ T)
    (drop: ∀ y : State H A, entropy p (cool q y T) ≤ entropy p y) :
    dist (heat p (cool q x T) T) (cool q (heat p x T) T) ^ 2 ≤
      2 * T * (entropy p x - entropy p (cool q x T)) := by
  have d := sq_le_sq₀ dist_nonneg dist_nonneg |>.mpr (dist_cool q x (heat p x T) ht)
  rw [dist_comm x, dist_heat_self_sq _ _ ht] at d

  have e := drop (heat p x T)
  rw [entropy_heat _ _ ht] at e
  refine (dist_heat_sq_le p _ _ ht).trans ?_
  linarith only [d, mul_le_mul_of_nonneg_left e ht]

end OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice
