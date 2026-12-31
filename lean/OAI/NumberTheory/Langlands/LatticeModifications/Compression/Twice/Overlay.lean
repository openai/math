module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice.Pair.Slide
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.LevelTransfer
import OAI.NumberTheory.Langlands.EN.CapAlg

/-!
# Comparing the fine input

Moving from coarse thermal on ℓ+n to the matched message pair. At the
end the fine input uses a wound n-coordinate, compensating all small
remainders and offsets, and the correction in the signal is taken care
of by its low entropy.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice

open EN

open Canvas Budget

variable {ι B : Type} [Fintype ι] {d : Budget} {F C : Lab finiteKit}

variable [AddCommGroup B]
  {H : Geo finiteKit} {D : ALab finiteKit} {w T : ℝ}
  {s : Job ι B d F C}

open FinLaw

section Change

variable {I : Type}

lemma tile_change [ReadingComparisonResults]
    (g : Good H w) (ht : 0 ≤ T)
    {A : ALab finiteKit} {M : Lab finiteKit}
    {x : State H A.lab} (cap : Caps A x 0 T) {y : State H M} (lo : LowAll y 0)
    (δ : M → A) {r} (cost : (unif M).entropy δ ≤ r)
    {f f' : I → A} (k : I → M) (eq:∀ i, f i + δ (k i) = f' i) :
    Close (4 * √r * T * √w)
      (tile f x * tile k y) (tile f' x * tile k y) := by
  let := g.control
  rw [tile_mul, tile_gen _ (Controller.drift A δ), tile_mul,
    show (fun i => Controller.drift A δ (f i, k i)) = (fun i => (f' i, k i))
      from funext fun i => Prod.ext (eq i) rfl]
  refine close_tile _ ((g.change ht (cap.lowAll.tens lo)
    (cap.high.onFst y) (Controller.drift A δ)
      (fun z => δ ((Piece.snd ..) z)) (fun _ => rfl)).trans ?_)
  rw [entropy_piece_comp]
  gcongr

end Change

namespace Pair
variable (p : Pair s) (g : Game s H D w T) (m : Match s)

private def signal := p.a.signal (p.mark g) T g.x

private def edge : State H p.Side := push m.e (0 ⊗ₑ s.Z.thermal H T) ⊗ₑ 0

private def edgeTile := tile p.sideOf (p.edge (H := H) (T := T) m)

private def tileT := tile p.t (anchor H _ T)

/-- Input diagram, splitting off tiles and the edge coordinates.
Parametrized by where to read signal and fine noise. -/
private def panel (u : p.Room → p.A) (n : p.Room → p.N) :=
  tile u (p.signal g) * ((tile n (p.fb.thermal H T) * p.edgeTile (H := H) (T := T) m) *
    p.tileT (H := H) (T := T))

omit [AddCommGroup B] in
private lemma edgeTile_eq :
    p.edgeTile (T := T) m =
      (tile (p.v m) (0 : State H F) * tile p.z (s.Z.thermal H T)) *
        tile p.r (0 : State H p.Rix) := by
  unfold edgeTile edge sideOf
  erw [tile_tens, tile_push]
  simp only [p.v_z]
  rfl

omit [AddCommGroup B] in
private lemma z_edge [Control H] [Split H] (ht : 0 ≤ T) :
    tile p.z (s.Z.thermal H T) *
      (tile p.wRead (0 : State H C) *
        (tile p.pad (0 : State H s.P) * tile p.j (0 : State H s.J))) =
    tile (p.v m) (0 : State H F) * tile p.z (s.Z.thermal H T) := by

  let e : Lab.Gate (s.Z.noise.lab.prod (C.prod (s.P.prod s.J))) s.Guest := {
    toEquiv := {
      toFun v := (v.2.1, s.refine (v.1, v.2.2.2), v.2.2.1)
      invFun a := ((s.refine.symm a.2.1).1, a.1, a.2.2, (s.refine.symm a.2.1).2)
      left_inv := by intro v; simp
      right_inv := by intro a; simp
    }
    isMap' := trivial }
  let d := e.trans (m.e.symm.trans (.swap ..))
  rw [mul_comm (tile (p.v m) _), ← tile_zero_pair, ← tile_zero_pair,
    tile_mul, tile_mul, ← anchor_zero, ← anchor_zero]
  refine tile_eq_tile.mpr ⟨d, ?_, (s.Z.caps_thermal ht).lowAll.control _ ?_⟩
  · intro i
    change d (e.symm i.2) = (p.z i, p.v m i)
    simp [d, p.v_z]
  · intro a
    change (m.e.symm (e a)).2 = _
    rw [m.z]
    change (e.symm (e a)).1 = _
    rw [e.symm_apply_apply]

end Pair

private lemma tile_input [Split H] {M : Lab finiteKit} {I : Type}
    {a : Stage ι B} {m : Msg ι B M} {J : Mark ι B D}
    (v : a.Valid m J) (hy : m.smooth = none) (T : ℝ) (x : State H D.lab)
    (u : I → a.a.C) (n : I → a.b.Noise) (f : I → M) :
    tile (fun i => ((u i, n i), f i)) (a.input m J T x) =
      tile (fun i => u i + a.msgVal m (f i) + a.nodeVal m.σ (n i)) (a.a.signal J T x) *
      (tile n (a.b.thermal H T) * tile f (0 : State H M)) := by
  rw [v.tile_input, hy, ← Box.W_zero, Box.W_none]
  rfl

private lemma cut_frame {I : Type} {S U W N E P Z V G R J : Canvas H I} {r : ℝ}
    (h : Close r (U * N) ((G * (Z * (J * R))) * N))
    (z : Z * (W * (P * J)) = V * Z) (e : E = (V * Z) * R) :
    Close r (S * (U * W) * (N * P)) (S * ((N * E) * G)) := by
  rw [e, ← z]
  convert ((h.mul_right (W * P)).mul_left S) using 1 <;> ac_rfl

def overlayFee (d : Budget) :=
  ((shearFee d + cutFee d) + 4 * √(rareCost d))+
    128 * (d.L + 1) * ((d.L + 3) * d.ε) ^ (1 / 3 : ℝ)

lemma tiny_overlay : Tiny overlayFee :=
  ((tiny_shear.add tiny_cutFee).add (tiny_rareCost.sqrt.const_mul 4)).add
    (((tiny_ε.mul_left (tame_L.add (Tame.const 3))).rpow (1 / 3)).mul_left
      ((Tame.const 128).mul (tame_L.add (Tame.const 1))))

namespace Pair.Fit
variable {p : Pair s} {g : Game s H D w T} (h : p.Fit g) (m : Match s)
variable [ReadingComparisonResults]
include h

private lemma cut :
    Close ((shearFee d + cutFee d) * T * √w) (tile id (p.X g))
      (p.panel g m p.coarseSum p.n) := by
  let := g.good.split
  let := g.good.control
  have e := p.pack_coarse g.good g.time p.z p.t p.j p.r
  have l (i) : s.refine (p.z i, p.j i) = p.rest i := s.refine.apply_symm_apply _
  simp_rw [l] at e
  rw [p.tile_X, xc, tile_input h.c_valid s.setup.coarse_none, add_mul, add_mul]
  exact cut_frame ((p.shear g.good g.time p.ell p.n).trans (e.mul_right _))
    (p.z_edge m g.time) (p.edgeTile_eq m)

omit h [ReadingComparisonResults] [AddCommGroup B] in
private lemma low [Control H] [Split H] (ht : 0 ≤ T) :
    LowAll (p.edge (T := T) (H := H) m) 0 :=
  (((lowAll_zero _ _).tens (s.Z.caps_thermal ht).lowAll).push _).tens (lowAll_zero _ _)

omit h [ReadingComparisonResults] in
private lemma rearrange {I : Type} {A B C E N T : Canvas H I} {r : ℝ}
    (h : Close r (A * E) (B * E)) (k : T * C = T * B) :
    Close r (A * (N * E * T)) (C * (N * E * T)) := by
  rw [mul_comm (N * E) T, mul_left_comm C T,
    ← mul_assoc T C, k]
  convert h.mul_right (N * T) using 1 <;> ac_rfl

variable [Subsingleton B]

private lemma correct :
    Close (4 * √(rareCost d) * T * √w) (p.panel g m p.coarseSum p.n)
      (p.panel g m (p.fineSum m) p.n) := by
  let := g.good.split
  let := g.good.control
  have sig : Caps p.a.C (p.signal g) 0 T :=
    h.c_valid.covers.caps_signal (p.mark_valid g) g.active.fine.caps
  let δ (a : p.Side) := p.q (m.correction a.1)
  have cost : (unif p.Side).entropy δ ≤ rareCost d := by
    have a := ((unif s.Guest).refines_comp m.correction p.q).entropy_le.trans m.rare
    exact (entropy_piece_comp (.fst s.Guest p.Rix) (p.q ∘ m.correction)).trans_le a
  refine rearrange (tile_change g.good g.time sig (low m g.time) δ cost
    p.sideOf (h.agreement m)) ?_
  exact sig.high.tile_shift p.t ⟨fun t => p.q (p.top.atV t), trivial⟩ (fun _ => rfl)

omit h [ReadingComparisonResults] [Subsingleton B] in
private lemma bundle {I : Type} (S N Z V R T : Canvas H I) :
    S * (N * (((V * Z) * R)) * T) = S * (N * V) * (Z * (T * R)) := by ac_rfl

lemma overlay :
    Close (overlayFee d * T * √w)
      (tile id (p.X g))
      (tile (fun i => ((p.cat i, p.nn m i), p.v m i)) (p.xf g) *
        (tile p.z (s.Z.thermal H T) *
          (tile p.t (anchor H _ T) * tile p.r (0 : State H p.Rix)))) := by
  let := g.good.split
  let := g.good.control
  have move :
      Close (128 * (d.L + 1) * ((d.L + 3) * d.ε) ^ (1 / 3 : ℝ) * T * √w)
        (p.panel g m (p.fineSum m) p.n) (p.panel g m (p.fineSum m) (p.nn m)) := by
    have := d.positive; have := d.pos
    unfold panel
    refine Close.mul_left (Close.mul_right ?_ _) _
    exact tile_motion s.setup.dim g.good g.time p.fb (f_pos s)
      (low m g.time) (p.δ m) (h.δ_mem m) (by positivity)
      (h.δ_tiny m) p.sideOf (fun _ => rfl)

  have k := ((h.cut m).trans (h.correct m)).trans move
  rw [panel, p.edgeTile_eq, bundle] at k
  rw [overlayFee, xf, tile_input h.f_valid s.setup.fine_none]
  refine k.mono (by apply le_of_eq; ring)

end Pair.Fit
end OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice
