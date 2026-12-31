module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Diffusion
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Average
public import OAI.NumberTheory.Langlands.EN.CanvasBasic
import OAI.NumberTheory.Langlands.EN.CapAlg
public import OAI.NumberTheory.Langlands.EN.FinitePiece
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.CapMetric

/-!
# Thermal wave

Including the case of no smoothing: the sequence `W` of translates of the
optionally-smoothed thermal. It diffuses the sequence of translates `Z` of
the raw thermal.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN Lab

lemma Scale.α_pos (s : Scale) : 0 < s.α := by unfold Scale.α; positivity

lemma Scale.α_le (s : Scale) : s.α ≤ 1 := by
  have h : 1 ≤ (s.q.val : ℝ) := by exact_mod_cast s.q.property
  exact div_le_self (by norm_num) (one_le_pow₀ h)

variable {ι : Type} {M N : Lab finiteKit}

/-- Scale for optional smoothing (dummy if none). -/
def timing : Option (Smooth ι M) → Scale
| none => ⟨1,1⟩
| some s => s.scale

def pullSmooth (f : M → N) (u : Option (Smooth ι N)) : Option (Smooth ι M) :=
  u.map fun s => ⟨s.axis,s.scale,s.bit ∘ f⟩

@[simp] lemma timing_pullSmooth (f : M → N) (u : Option (Smooth ι N)) :
    timing (pullSmooth f u) = timing u := by cases u <;> rfl

namespace Box

variable [Fintype ι] (b : Box ι)

def kick (u : Option (Smooth ι M)) : M → b.Noise :=
  match u with
  | none => 0
  | some s => b.step s

omit [Fintype ι] in
@[simp] lemma kick_pullSmooth (f : M → N) (u : Option (Smooth ι N)) (m : M) :
    b.kick (pullSmooth f u) m = b.kick u (f m) := by cases u <;> rfl

def wind (u : Option (Smooth ι M)) (i : ℤ) :
    Gate (b.noise.lab.prod M) (b.noise.lab.prod M) :=
  match u with
  | none => .refl _
  | some s => b.shift s i

lemma wind_apply (u : Option (Smooth ι M)) (i : ℤ) (x) :
    b.wind u i x = (x.1 + i • b.kick u x.2,x.2) := by
  cases u
  · exact Prod.ext (by change x.1 = x.1 + i • (0 : b.Noise); rw [smul_zero, add_zero]) rfl
  · rfl

lemma wind_symm_apply (u : Option (Smooth ι M)) (i : ℤ) (x) :
    (b.wind u i).symm x = (x.1 - i • b.kick u x.2,x.2) := by
  cases u
  · exact Prod.ext (by change x.1 = x.1 - i • (0 : b.Noise); rw [smul_zero, sub_zero]) rfl
  · rfl

lemma wind_trans (u : Option (Smooth ι M)) (i j : ℤ) :
    (b.wind u i).trans (b.wind u j) = b.wind u (i+j) :=
  Gate.ext fun x => by rw [Gate.trans_apply, wind_apply, wind_apply, wind_apply, add_smul, add_assoc]

@[simp] lemma wind_zero (u : Option (Smooth ι M)) : b.wind u 0 = .refl _ :=
  Gate.ext fun x => by rw [wind_apply, zero_smul, add_zero]; rfl

variable (H : Geo finiteKit) (u : Option (Smooth ι M)) (T : ℝ)

def Z (i : ℤ) : State H (b.noise.lab.prod M) :=
  push (b.wind u i) (b.thermal H T ⊗ₑ 0)

/-- Translate with index i (sign convention opposite `W_i` in Paper 4). -/
def W (i : ℤ) : State H (b.noise.lab.prod M) :=
  push (b.wind u i) (b.state H u T)

lemma W_none (i : ℤ) :
    b.W H (none : Option (Smooth ι M)) T i = b.thermal H T ⊗ₑ 0 :=
  push_refl _

@[simp] lemma W_zero : b.W H u T 0 = b.state H u T := by
  rw [W, wind_zero, push_refl]

@[simp] lemma Z_zero : b.Z H u T 0 = b.thermal H T ⊗ₑ 0 := by
  rw [Z, wind_zero, push_refl]

lemma push_W (i j : ℤ) : push (b.wind u j) (b.W H u T i) = b.W H u T (i+j) := by
  rw [W, ← push_trans, wind_trans]
  rfl

lemma push_Z (i j : ℤ) : push (b.wind u j) (b.Z H u T i) = b.Z H u T (i+j) := by
  rw [Z, ← push_trans, wind_trans]
  rfl

lemma tile_Z {I : Type*} (i : ℤ) (n : I → b.Noise) (m : I → M) :
    tile (fun j => (n j, m j)) (b.Z H u T i) =
      tile (fun j => n j - i • b.kick u (m j)) (b.thermal H T) *
      tile m (0 : State H M) := by
  rw [Z,tile_push]
  simp only [wind_symm_apply]
  rfl

lemma diffused :
    Diffused (timing u).α (b.Z H u T) (b.W H u T) := by
  cases u with
  | none =>
    exact diffused_const (timing (none : Option (Smooth ι M))).α_pos
      (Scale.α_le _) (push (.refl _) (b.thermal H T ⊗ₑ (0 : State H M)))
  | some s =>
    refine diffused_blend s.scale.α_pos s.scale.α_le _ (b.wind (some s)) ?_
    exact fun i => by rw [wind_trans, add_comm]

lemma lon_W (i : ℤ) : lon (b.W H u T i) = lon (b.thermal H T) := by
  refine (b.diffused H u T).mem (S := {y | lon y = lon (b.thermal H T)})
    ?_ (isClosed_eq (by fun_prop) continuous_const) ?_ i
  · intro y (hy : lon y = _) z (hz : lon z = _) t ht ht'
    change lon _ = _
    rw [lon_interp _ _ ht ht', hy, hz]
    ring
  · intro j
    simp [Z,lon_tens]

lemma norm_W_le (i : ℤ) : dist (b.W H u T i) 0 ≤ dist (b.thermal H T) 0 := by
  refine (b.diffused H u T).mem (geoConvex_closedBall ..) Metric.isClosed_closedBall ?_ i
  intro j
  change dist _ _ ≤ _
  rw [Z,dist_push_zero,← zero_tens_zero, dist_tens_tens_right]

lemma lon_state : lon (b.state H u T) = lon (b.thermal H T) := by rw [← W_zero, lon_W]

section

variable [Split H]

lemma low_W [Control H] (h : 0 ≤ T) (i : ℤ) : LowAll (b.W H u T i) 0 := by
  intro B f
  refine (b.diffused H u T).mem (S := {y | Low B f y 0})
    (fun _ hx _ hy _ _ _ => Low.interp hx hy _) ?_ ?_ i
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro j
    exact (((b.caps_thermal h).lowAll.tens (lowAll_zero _ _)).push _) _ _

lemma high_W (i : ℤ) :
    High ((Shift.reg b.noise).onFst M) (b.W H u T i) T := by
  let v := (Shift.reg b.noise).onFst M
  refine (b.diffused H u T).mem (S := {y | High v y T})
    (fun _ hx _ hy _ _ _ => High.interp hx hy _) ?_ ?_ i
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro j
    rw [Z, thermal_eq]
    refine ((high_average ..).onFst _).push _ v (fun x t => ?_)
    rw [wind_apply, wind_apply]
    exact Prod.ext (add_right_comm ..) rfl

lemma low_state [Control H] (h : 0 ≤ T) : LowAll (b.state H u T) 0 := by
  rw [← W_zero]; exact low_W _ _ _ _ h _

lemma high_state : High ((Shift.reg b.noise).onFst M) (b.state H u T) T := by
  rw [← W_zero]; exact high_W ..

lemma W_mul [IsCone H] {r : ℝ} (hr : 0 ≤ r) (i : ℤ) :
    b.W H u (r*T) i = dilate r (b.W H u T i) := by
  have d := (b.diffused H u T).map_interp (dilate r) (fun _ _ _ => dilate_interp ..)
  refine (b.diffused ..).unique d (fun j => ?_) i
  rw [Z,Z,← push_dilate, dilate_tens,dilate_zero,b.thermal_mul hr]

lemma state_mul [IsCone H] {r : ℝ} (hr : 0 ≤ r) :
    b.state H u (r*T) = dilate r (b.state H u T) := by
  rw [← W_zero, W_mul _ _ _ _ hr, W_zero]

end

lemma pull_W (e : Gate N M) (i : ℤ) :
    b.W H (pullSmooth e u) T i =
      push ((Gate.refl _).prod e.symm) (b.W H u T i) := by
  have d := b.diffused H (pullSmooth e u) T
  rw [timing_pullSmooth] at d
  refine d.unique ((b.diffused ..).map (isometry_push ((Gate.refl _).prod e.symm)))
    (fun j => ?_) i
  apply tile_id_eq.mp
  rw [tile_push]
  erw [tile_Z _ _ _ _ _ Prod.fst Prod.snd, tile_Z _ _ _ _ _ Prod.fst (e <| ·.2)]
  simp only [kick_pullSmooth]
  rw [tile_gen Prod.snd e, push_zero]

lemma pull_W_pad {P : Lab finiteKit} (e : Gate N (M.prod P)) (i : ℤ) :
    push (((Gate.refl _).prod e).trans (Gate.assoc ..).symm)
      (b.W H (pullSmooth (fun v => (e v).1) u) T i) =
      b.W H u T i ⊗ₑ 0 := by
  let g := ((Gate.refl b.noise.lab).prod e).trans (Gate.assoc ..).symm
  have d := (b.diffused H (pullSmooth (fun v => (e v).1) u) T).map (isometry_push g)
  rw [timing_pullSmooth] at d
  refine d.unique ((b.diffused ..).map (Controller.Context.right _
    (0 : State H P)).isometry) (fun j => ?_) i
  change push g _ = _ ⊗ₑ _
  rw [←tile_iff_push, tile_tens]

  erw [tile_Z _ _ _ _ _ Prod.fst Prod.snd, tile_Z _ _ _ _ _ Prod.fst (fun x => (e x.2).1)]
  simp only [kick_pullSmooth]
  rw [mul_assoc, ←tile_zero_pair, tile_gen Prod.snd e, push_zero]
  rfl

lemma pull_tile_W_pad {P : Lab finiteKit} (e : Gate N (M.prod P))
    (i : ℤ) {I : Type*} (n : I → b.Noise) (m : I → N) :
    tile (fun j => (n j, m j)) (b.W H (pullSmooth (fun v => (e v).1) u) T i) =
      tile (fun j => (n j,(e (m j)).1)) (b.W H u T i) *
      tile (fun j => (e (m j)).2) (0 : State H P) := by
  rw [tile_gen _ (((Gate.refl b.noise.lab).prod e).trans (Gate.assoc ..).symm),
    pull_W_pad, tile_tens]
  rfl

lemma fills_W (p : Piece N M)
    (i : ℤ) {I : Type*} (n : I → b.Noise) (m : I → N) :
    Canvas.Fills
      (tile (fun j => (n j, m j)) (b.W H (pullSmooth p u) T i))
      (tile (fun j => (n j,p (m j))) (b.W H u T i)) :=
  ⟨p.rest,fun j => (p.coord (m j)).2,by rw [anchor_zero]; exact b.pull_tile_W_pad H u T p.coord i n m⟩

end Box

open FinLaw (unif)

namespace Smooth

lemma fair_iff (s : Smooth ι M) : s.Fair ↔ (unif M).map s.bit = unif Bool := by
  rw [FinLaw.map_unif_iff_card]
  refine ⟨?_,fun h => h true false⟩
  rintro h (_|_) (_|_)
  exacts [rfl, Eq.symm h, h, rfl]

/-- Bit-only version. -/
def bare (s : Smooth ι M) : Smooth ι (.ofFinite Bool) :=
  ⟨s.axis,s.scale,id⟩

def Fair.piece {s : Smooth ι M} (h : s.Fair) : Piece M (.ofFinite Bool) :=
  Piece.ofUnif s.bit ((s.fair_iff).mp h)

@[simp] lemma Fair.piece_apply {s : Smooth ι M} (h : s.Fair) (x : M) :
    h.piece x = s.bit x := rfl

lemma Fair.pull {s : Smooth ι M} (h : s.Fair) (f : N → M)
    (hf : (unif N).map f = unif M) :
    Fair (⟨s.axis,s.scale,s.bit ∘ f⟩ : Smooth ι N) := by
  rw [fair_iff]
  change (unif N).map (s.bit ∘ f) = _
  rw [FinLaw.map_comp, hf]
  exact (s.fair_iff).mp h

end Smooth

namespace Box

variable [Fintype ι] (b : Box ι) (H : Geo finiteKit)

lemma bit_W {s : Smooth ι M} (fair : s.Fair) (T : ℝ)
    (i : ℤ) {I : Type*} (n : I → b.Noise) (m : I → M) :
    tile (fun j => (n j, m j)) (b.W H (some s) T i) =
      tile (fun j => (n j,s.bit (m j))) (b.W H (some s.bare) T i) *
      tile (fun j => (fair.piece.coord (m j)).2) (0 : State H fair.piece.rest) :=
  pull_tile_W_pad b H (some s.bare) T fair.piece.coord i n m

lemma common_W (u : Option (Smooth ι M)) (fair : ∀ s, u = some s → s.Fair)
    (T : ℝ) (i : ℤ) {I : Type*} (n : I → b.Noise) (m m' : I → M)
    (he : ∀ s, u = some s → ∀ j, s.bit (m j) = s.bit (m' j)) :
    ∃ a : Canvas H I,
      Canvas.Fills (tile (fun j => (n j, m j)) (b.W H u T i)) a ∧
      Canvas.Fills (tile (fun j => (n j, m' j)) (b.W H u T i)) a := by
  cases u with
  | none =>
    rw [W_none]
    refine ⟨tile n (b.thermal H T),?_,?_⟩
    · exact ⟨M,m,by rw [anchor_zero]; rfl⟩
    · exact ⟨M,m',by rw [anchor_zero]; rfl⟩
  | some s =>
    simp_rw [bit_W b H (fair s rfl), he s rfl]
    exact ⟨_, (Canvas.fills_refl _).plus_right (Canvas.fills_zero ..),
      (Canvas.fills_refl _).plus_right (Canvas.fills_zero ..)⟩

end Box

namespace Msg

variable {B : Type} {w : Msg ι B M}

lemma Valid.pull_unif (h : w.Valid) (f : N → M) (hf : (unif N).map f = unif M) :
    (w.pull f).Valid := by
  refine ⟨h.pos, ?_⟩
  intro s hs
  obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp hs
  exact (h.fair t ht).pull f hf

lemma Valid.pull_gate (h : w.Valid) (e : Gate N M) : (w.pull e).Valid :=
  h.pull_unif _ (map_unif_gate e)

lemma Valid.pad [AddCommGroup B] (h : w.Valid) (P : Lab finiteKit) (f : P → G ι B) :
    (w.pad P f).Valid :=
  ⟨h.pos,(h.pull_unif (N := M.prod P) Prod.fst FinLaw.map_unif_fst).fair⟩

end Msg
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
