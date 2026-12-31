module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice.Game
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Atlas
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.LevelTransfer
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.StagePerturb

/-!
# Splitting fine noise into tiles, and small motion of a thermal

In particular one can add fine noise to coarse noise essentially
for free in the thermal factors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice

open EN

open Canvas Budget

variable {ι B : Type} [Fintype ι] {d : Budget} {F C : Lab finiteKit}

variable 
  {H : Geo finiteKit} {D : ALab finiteKit} {w T : ℝ}
  {s : Job ι B d F C}

open FinLaw
variable {I : Type}

lemma tile_motion (dim : (Nat.card ι : ℝ) ≤ d.L) [ReadingComparisonResults]
    (g : Good H w) (ht : 0 ≤ T)
    (b : Box ι) {σ : V ι} (hp : Vpos σ)
    {M : Lab finiteKit} {y : State H M} (lo : LowAll y 0)
    (δ : M → V ι) (mem:∀ m, δ m ∈ net (b.mesh σ))
    {r : ℝ} (hr : 0 ≤ r)
    (tiny:∀ j, (unif M).expect (fun m => ‖δ m‖) ≤ r * σ j)
    {n n' : I → b.Noise} (k : I → M) (move:∀ i, n i + b.loc hp (δ (k i)) = n' i) :
    Close (128 * (d.L + 1) * r ^ (1 / 3 : ℝ) * T * √w)
      (tile n (b.thermal H T) * tile k y)
      (tile n' (b.thermal H T) * tile k y) := by
  let τ m := b.loc hp (δ m)
  have cost (j) : (unif M).expect (fun m => |δ m j / σ j|) ≤ r := by
    apply le_of_mul_le_mul_right _ (hp j)
    rw [← expect_mul_const]
    refine (expect_mono _ ?_).trans (tiny j)
    intro m _
    rw [abs_div, abs_of_pos (hp j), div_mul_cancel₀ _ (hp j).ne']
    exact norm_le_pi_norm (δ m) j

  have step := b.drift_le g ht lo τ hr
    (fun j => ⟨_, fun m => b.at_loc hp (mem m) j, cost j⟩)
  rw [tile_mul, tile_gen _ (Controller.drift b.noise τ), tile_mul,
    show (fun i => Controller.drift b.noise τ (n i, k i)) = (fun i => (n' i, k i))
    from funext fun i => Prod.ext (move i) rfl]
  exact close_tile _ (step.trans (by gcongr))

namespace Pair

variable (p : Pair s)

abbrev netP := net (cube ι p.mesh)

lemma f_pos (s : Job ι B d F C) : Vpos s.f.σ := s.setup.fine.symm ▸ fun _ => s.σ₀_pos

lemma c_pos (s : Job ι B d F C) : Vpos s.c.σ := s.setup.coarse.symm ▸ fun _ => s.σ_pos

lemma fm_mesh : p.fb.mesh s.f.σ = cube ι p.mesh :=
  s.setup.fine.symm ▸ p.f.axes.1

lemma cm_mesh : p.cb.mesh s.c.σ = cube ι p.mesh :=
  s.setup.coarse.symm ▸ p.c.axes.1

lemma f_point (n : p.N) : p.fb.point s.f.σ n = p.f.strip.atV n :=
  s.setup.fine.symm ▸ p.f.point n

lemma c_point (l : p.L) : p.cb.point s.c.σ l = p.c.strip.atV l :=
  s.setup.coarse.symm ▸ p.c.point l

def inner (k : p.lb.Noise) : V ι := p.l.strip.atV k

lemma inner_mem (k) : p.inner k ∈ p.netP := p.l.strip.grid _

lemma inner_le (k) : ‖p.inner k‖ ≤ s.τ := p.l.strip.bound k

lemma outer_mem (b : p.Bix) : p.blocks.atV b ∈ p.netP :=
  fun i => ticks_le p.l.strip.tick (p.blocks.grid b i)

def bump (k : p.lb.Noise) : p.L := p.cb.loc (c_pos s) (p.inner k)

def hop (b : p.Bix) : p.L := p.cb.loc (c_pos s) (p.blocks.atV b)

lemma add_cut (l : p.N) (b k) :
    p.bridge l + p.bump k + p.hop b =
      p.bridge (l + p.cut (b, k)) := by
  have hi : p.inner k ∈ net (p.cb.mesh s.c.σ) := p.cm_mesh.symm ▸ p.inner_mem k
  have ho : p.blocks.atV b ∈ net (p.cb.mesh s.c.σ) := p.cm_mesh.symm ▸ p.outer_mem b
  rw [p.bridge_add, add_assoc, bump, hop, ← p.cb.loc_add _ hi ho,
    add_comm (p.inner k)]
  have a := p.cb.loc_point (c_pos s) (p.bridge (p.cut (b, k)))
  rw [p.c_point, p.bridge_at, p.cut_at] at a
  rw [inner]
  exact congrArg _ a

end Pair

def nudgeFee (d : Budget) := 128 * (d.L + 1) * d.ε ^ (1 / 3 : ℝ)

def shearFee (d : Budget) := cutFee d + nudgeFee d + cutFee d

lemma tiny_shear : Tiny shearFee :=
  (tiny_cutFee.add ((tiny_ε.rpow (1 / 3)).mul_left
    ((Tame.const 128).mul (tame_L.add (Tame.const 1))))).add tiny_cutFee

lemma Pair.shear [ReadingComparisonResults]
    (p : Pair s) (g : Good H w) (ht : 0 ≤ T)
    (l n : I → p.N) :
    Close (shearFee d * T * √w)
      (tile (fun i => p.bridge (l i + n i)) (p.cb.thermal H T) * tile n (p.fb.thermal H T))
      (tile (fun i => p.bridge (l i)) (p.cb.thermal H T) * tile n (p.fb.thermal H T)) := by
  let := g.split
  let := g.control
  let k i := (p.cut.symm (n i)).2
  let b i := (p.cut.symm (n i)).1
  let lo i := p.bridge (l i)
  let lid i := lo i + p.bump (k i)
  let hi i := p.bridge (l i + n i)
  have e i : p.cut (b i, k i) = n i := p.cut.apply_symm_apply _
  have cut := p.cut_fine g ht b k
  rw [funext e] at cut
  have high := (p.cb.caps_thermal (H:=H) ht).high
  rw [shearFee]
  simp only [add_mul]
  refine ((cut.mul_left _).trans ?_).trans (cut.symm.mul_left _)

  have drop : tile b (anchor H _ T) * tile hi (p.cb.thermal H T) =
      tile b (anchor H _ T) * tile lid (p.cb.thermal H T) := by
    symm
    refine high.tile_shift b ⟨p.hop, trivial⟩ ?_
    intro i
    have h := p.add_cut (l i) (b i) (k i)
    rwa [e] at h
  change Close _ (tile hi _ * _) _
  rw [mul_left_comm (tile hi _), ← mul_assoc, drop, mul_assoc (tile b _),
    mul_left_comm (tile (fun i => p.bridge (l i)) _)]
  apply Close.mul_left
  apply Close.symm
  refine tile_motion s.setup.dim g ht p.cb (Pair.c_pos s)
    (p.lb.caps_thermal ht).lowAll p.inner
    (by intro k; rw [p.cm_mesh]; exact p.inner_mem k) d.positive.le ?_ k (fun _ => rfl)
  intro j
  rw [s.setup.coarse]
  exact expect_le _ (fun k _ => (p.inner_le k).trans s.setup.mesh_le)

end OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice
