module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice.Job
public import OAI.NumberTheory.Langlands.EN.CanvasBasic
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.WarpTransfer

/-!
# Two noises on one torus

Geometry of the rectangular boxes, and cutting their thermal states into tiles,
smaller thermal states and offsets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice

open EN

open Canvas Budget

variable {ι B : Type} [Fintype ι] {d : Budget} {F C : Lab finiteKit}

omit [Fintype ι] in
lemma Slice.axes {c : Cell} {x σ y} (s : Slice c x σ y) :
    (box ι c).mesh (cube ι σ) = cube ι x ∧ (box ι c).side (cube ι σ) = cube ι y :=
  ⟨funext fun _ => s.mesh, funext fun _ => s.side⟩

/-- The layout for full rational trials. A common grid `mesh` refining both
`τ` and `g`, and a big common side. -/
structure Table (s : Job ι B d F C) where
  mesh : ℝ
  side : ℝ
  top : Strip s.b side
  rem : Strip mesh s.g
  fine : Cell
  coarse : Cell
  little : Cell
  f : Slice fine mesh s.σ₀ side
  c : Slice coarse mesh s.σ side
  l : Slice little mesh s.σ₀ s.τ

variable {s : Job ι B d F C}

namespace Table

variable (p : Table s)

abbrev fb := box ι p.fine
abbrev cb := box ι p.coarse
abbrev lb := box ι p.little
abbrev Tix := p.top.index ι
abbrev Rix := p.rem.index ι
def blocks := s.auxSlice.strip.trans p.top
abbrev Bix := p.blocks.index ι
abbrev Extra := p.Tix.prod p.Rix

def bridge : Lab.Gate p.fb.noise.lab p.cb.noise.lab where
  toEquiv :=
    let h : p.f.strip.count.val = p.c.strip.count.val :=
      Nat.cast_inj (R := ℝ) |>.mp (mul_right_cancel₀ p.rem.pos.ne'
        (p.f.strip.scale.trans p.c.strip.scale.symm))
    Equiv.piCongrRight (fun _ => finCongr h)
  isMap' := trivial

lemma bridge_at (x) : p.c.strip.atV (p.bridge x) = p.f.strip.atV x := rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma bridge_add (x y) : p.bridge (x + y) = p.bridge x + p.bridge y := by
  funext i
  simp [bridge]
  exact (show ∀ {m n : ℕ} (h : m = n) (x y : Fin m),
    Fin.cast h (x + y) = Fin.cast h x + Fin.cast h y by rintro m n rfl; intros; rfl) _ _ _

def pack : Lab.Gate (s.Rst.noise.lab.prod p.Extra) p.fb.noise.lab :=
  let inner := p.rem.trans s.restSlice.strip
  ((Lab.Gate.swap12 ..).trans
    ((Lab.Gate.refl _).prod (p.rem.join s.restSlice.strip inner))).trans
      (inner.join p.top p.f.strip)

lemma pack_at (l t r) :
    p.f.strip.atV (p.pack (l, t, r)) =
      p.top.atV t + (s.restSlice.strip.atV l + p.rem.atV r) :=
  let inner := p.rem.trans s.restSlice.strip
  (inner.join_at p.top p.f.strip t _).trans
    (congrArg _ (p.rem.join_at s.restSlice.strip inner l r))

def cut : Lab.Gate (p.Bix.prod p.lb.noise.lab) p.fb.noise.lab :=
  p.l.strip.join p.blocks p.f.strip

lemma cut_at (b n) :
    p.f.strip.atV (p.cut (b, n)) = p.blocks.atV b + p.l.strip.atV n := p.l.strip.join_at .. 

end Table

def cutFee (d : Budget) := 640 * (d.L + 1) * d.ε ^ (1 / 3 : ℝ)

lemma tiny_cutFee : Tiny cutFee :=
  (tiny_ε.rpow (1 / 3)).mul_left ((Tame.const 640).mul (tame_L.add (Tame.const 1)))

variable {H : Geo finiteKit} {w T : ℝ} {I : Type}

variable [ReadingComparisonResults]

private lemma cut_close (dim : (Nat.card ι : ℝ) ≤ d.L)
    (g : Good H w) (ht : 0 ≤ T) {c c': Cell} {x y x' y' σ : ℝ}
    (a : Slice c x σ y) (b : Slice c' x' σ y')
    (sm : (box ι c).Good d.ε) (t : Strip y y') {P : Lab finiteKit}
    (e: Lab.Gate ((box ι c).noise.lab.prod ((t.index ι).prod P)) (box ι c').noise.lab)
    (pos : ∀ k u v, ‖b.strip.atV (e (k, u, v)) - (a.strip.atV k + t.atV u)‖ ≤ 16 * d.ε * σ)
    (k : I → (box ι c).Noise) (u : I → t.index ι) (v : I → P) :
    Close (cutFee d * T * √w)
      (tile (fun i => e (k i, u i, v i)) ((box ι c').thermal H T))
      (tile u (anchor H _ T) * (tile k ((box ι c).thermal H T) * tile v (0 : State H P))) := by
  let l : Levels (box ι c) (box ι c') := ⟨_, _, e.symm⟩
  have de := d.positive
  have hf : l.IsFine d.ε := by
    constructor
    · intro i
      right
      unfold Cell.w
      linarith [(sm i).1]
    · have ca : Nat.card (box ι c').Bin = Nat.card (box ι c).Bin * Nat.card l.tile := by

        rw [Box.card_bin, Box.card_bin]
        change (∏ _i : ι, b.width.count.val) =
          (∏ _i : ι, a.width.count.val) * Nat.card (ι → Fin t.count.val)
        rw [Nat.card_fun]
        simp [← a.width.count_trans t b.width, mul_pow, mul_comm]
      rw [ca, Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr Nat.card_pos).ne'
          (Nat.cast_pos.mpr Nat.card_pos).ne']
      exact le_add_of_nonneg_right (by positivity)
    · intro i
      refine ⟨fun u => t.atV u i / σ, ?_⟩
      rintro n
      let k := l.k n
      let u := l.t n
      refine ⟨(b.strip.atV n i - (a.strip.atV k i + t.atV u i)) / σ, ?_, ?_, ?_⟩
      · rw [abs_div, abs_of_pos a.pos, div_le_iff₀ a.pos]
        have h := pos k u (e.symm n).2.2
        change ‖b.strip.atV (e (e.symm n)) - _‖ ≤ _ at h
        rw [e.apply_symm_apply] at h
        exact (norm_le_pi_norm (b.strip.atV n - (a.strip.atV k + t.atV u)) i).trans h
      · intro h
        rw [Cell.pitch, Cell.mesh, lt_div_iff₀ (by positivity)] at h
        linarith [(sm i).2]
      · convert Cell.at_pt _ (n i) using 1
        unfold Cell.pt
        rw [← Cell.point_one_div _ a.pos, ← Cell.point_one_div _ b.pos]
        change (box ι c).point (cube ι σ) k i / σ + t.atV u i / σ + _ =
          (box ι c').point (cube ι σ) n i / σ
        rw [a.point, b.point]
        ring

  have := g.split
  have h := l.state_tile (M := finiteKit.unit) (u := none) g ht de.le d.upper hf
    (by intro _ h; cases h) (by intro _ h; cases h) k u v (fun _ => ())
  erw [← Box.W_zero, ← Box.W_zero, Box.W_none, Box.W_none,
    tile_tens, tile_unit, mul_one, tile_tens, tile_unit, mul_one] at h
  exact h.mono (by unfold cutFee dimCost; gcongr)

namespace Table

variable (p : Table s) (g : Good H w) (ht : 0 ≤ T)
include g ht

lemma pack_fine (k : I → s.Rst.noise.lab) (u : I → p.Tix) (v : I → p.Rix) :
    Close (cutFee d * T * √w)
      (tile (fun i => p.pack (k i, u i, v i)) (p.fb.thermal H T))
      (tile u (anchor H _ T) * (tile k (s.Rst.thermal H T) * tile v (0 : State H p.Rix))) :=
  cut_close s.setup.dim g ht s.restSlice p.f s.rest_good p.top p.pack (by
    intro k u v
    erw [p.pack_at k u v]
    rw [show _ - _ = p.rem.atV v by abel]
    refine (p.rem.bound v).trans ?_
    linarith [s.setup.g_le, s.g_pos]) k u v

lemma cut_fine (u : I → p.Bix) (k : I → p.lb.noise.lab) :
    Close (cutFee d * T * √w)
      (tile (fun i => p.cut (u i, k i)) (p.fb.thermal H T))
      (tile u (anchor H _ T) * tile k (p.lb.thermal H T)) := by
  have sm := p.l.good (ι := ι) (p.rem.limit.trans s.setup.g_le) s.setup.fine_le
  let unit : Lab.Gate (p.Bix.prod finiteKit.unit) p.Bix := ⟨Equiv.prodPUnit _, trivial⟩
  let e : Lab.Gate (p.lb.noise.lab.prod (p.Bix.prod finiteKit.unit)) p.fb.noise.lab :=
    ((Lab.Gate.refl _).prod unit).trans ((Lab.Gate.swap ..).trans p.cut)

  have h := cut_close s.setup.dim g ht p.l p.f sm p.blocks e (by
    intro k u _
    erw [p.cut_at u k, add_comm, sub_self, norm_zero]
    have := d.positive; have := s.σ₀_pos
    positivity) k u (fun _ => ())
  rw [tile_unit, mul_one] at h
  exact h

lemma pack_coarse (z : I → s.Z.noise.lab) (u : I → p.Tix) (j : I → s.J) (r : I → p.Rix) :
    Close (cutFee d * T * √w)
      (tile (fun i => p.bridge (p.pack (s.refine (z i, j i), u i, r i))) (p.cb.thermal H T))
      (tile u (anchor H _ T) *
       (tile z (s.Z.thermal H T) * (tile j (0 : State H s.J) * tile r (0 : State H p.Rix)))) := by
  let e := ((Lab.Gate.refl _).prod (Lab.Gate.swap12 ..)).trans (
    (Lab.Gate.assoc ..).symm.trans (
    (s.refine.prod (Lab.Gate.refl _)).trans (p.pack.trans p.bridge)))
  have h := cut_close s.setup.dim g ht s.auxSlice p.c s.aux_good p.top e (by
    rintro z u ⟨j, r⟩
    change ‖p.c.strip.atV (p.bridge (p.pack (s.refine (z, j), u, r))) - _‖ ≤ _
    erw [p.bridge_at, p.pack_at, s.residue.join_at s.auxSlice.strip s.restSlice.strip z j]
    rw [show _ - _ = s.residue.atV j + p.rem.atV r by abel]

    refine (norm_add_le ..).trans ?_
    linarith [s.residue.bound j, p.rem.bound r, s.setup.mesh_le, s.residue.limit, s.g_pos]
    ) z u (fun i => (j i, r i))
  rw [tile_zero_pair] at h
  exact h

end Table
end OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice
