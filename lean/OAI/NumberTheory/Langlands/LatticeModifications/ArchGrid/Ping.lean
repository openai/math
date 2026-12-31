module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid.Listen
public import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid.Ruler
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.Fr.FramedBasic
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic

/-!
# Receive the probe signal in squared distance

At price duration d, displace the test point along the probe direction
through parameter L*d, for a fixed L much larger than any tick or speed
needed on that probe. The squared-distance comparison then reads the
Busemann comparison with negligible error.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid

open Langlands

noncomputable section
open Langlands.EN Compression _root_.Filter Real Mesh

section Square
variable {X : Type*} [MetricSpace X] [Zero X] [CAT0 X]

private lemma receive_aux (ξ : Tits X) (x y : X) {s e δ : ℝ}
    (hs : 0 < s) (b : ξ.busemann 0 y + δ ≤ ξ.busemann 0 x)
    (budget : e + dist 0 y ^ 2 ≤ 2 * s * δ) :
    dist (ξ.ray 0 s) y ^ 2 + e ≤ dist (ξ.ray 0 s) x ^ 2 := by
  have a := ξ.busemann_le_Q 0 x hs
  rw [Tits.Q, le_div_iff₀ (by positivity), dist_comm] at a
  linarith [ξ.dist_ray_sq_le 0 y hs.le,mul_le_mul_of_nonneg_left b hs.le]

private lemma receive (m : Micro) (ξ : Tits X) (x y : X) {d γ w k : ℝ}
    (hγ : 0 < γ) (hw : 0 < w) (hk : 0 < k) (hd : 0 < d) (hd' : d ≤ 1)
    (hξ : dist ξ 0 ≤ √w * m.lg ^ 10)
    (b : ξ.busemann 0 y + γ/2 * (k*d) * w ≤ ξ.busemann 0 x)
    (hy : dist 0 y ^ 2 ≤ w * ((k*d)^2 * m.lg^11))
    (budget : 2 * m.lg^10 * m.M ^ (0.001 : ℝ) ≤ γ/2 * (√w * k))
    (loss : m.lg^11 ≤ γ/2 * m.M) :
    let c := ξ.ray 0 (m.M*k)
    0 < dist c 0 ∧
      dist (interp 0 c d) y ^ 2 + 2 * d^2 * dist c 0 * m.M ^ (0.001 : ℝ) ≤
        dist (interp 0 c d) x ^ 2 := by
  have hp : 0 < m.M*k := by positivity
  dsimp only
  rw [ξ.dist_ray_base _ hp.le]
  constructor
  · have : ξ ≠ 0 := by
      rintro rfl
      simp only [Tits.zero_busemann, zero_add] at b
      exact b.not_gt (by positivity)
    exact mul_pos hp (dist_pos.mpr this)
  · have t := ξ.interp_ray_div 0 (mul_pos hd hp).le (mul_le_of_le_one_left hp.le hd')
    rw [mul_div_cancel_right₀ _ hp.ne'] at t
    rw [t]
    apply receive_aux _ _ _ (mul_pos hd hp) b
    have err : 2 * d^2 * (m.M*k*dist ξ 0) * m.M ^ (0.001 : ℝ) ≤
        γ/2 * m.M * (k*d)^2 * w := calc
      _ ≤ 2 * d^2 * (m.M*k*(√w * m.lg^10)) * m.M ^ (0.001 : ℝ) := by gcongr
      _ = 2 * m.lg^10 * m.M ^ (0.001 : ℝ) * (√w * m.M * k * d^2) := by ring
      _ ≤ γ/2 * (√w*k) * (√w * m.M * k * d^2) := by gcongr
      _ = _ := by linear_combination (γ/2 * m.M * (k*d)^2) * sq_sqrt hw.le
    exact (add_le_add err (hy.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left loss (sq_nonneg _)) hw.le))).trans
        (le_of_eq (by ring))

end Square

variable {K : LabelKit} {R : RateAtlas K} {H : Geo K}

section Wire
variable {F : KitFun finiteKit K} {M N P : Lab finiteKit}

private def wire (z : State (H.pull F) (M.prod P)) (y : State (H.pull F) N) :
    State H ((F (M.prod N)).prod (F P)) :=
  push (F.mul _ _).symm (repeated (push ((Lab.Gate.assoc M P N).trans
    (((Lab.Gate.refl M).prod (.swap P N)).trans (Lab.Gate.assoc M N P).symm))
    (z ⊗ₑ y)))

private lemma wire_dist (z z' : State (H.pull F) (M.prod P)) (y y' : State (H.pull F) N) :
    dist (wire z y) (wire z' y') ^ 2 = dist z z' ^ 2 + dist y y' ^ 2 := by
  rw [wire,wire,dist_push,dist_repeated,dist_push,dist_tens_sq]

private lemma wire_tens (x : State (H.pull F) M) (y : State (H.pull F) N) :
    wire (P := P) (x ⊗ₑ 0) y = repeated (x ⊗ₑ y) ⊗ₑ 0 := by
  rw [wire,push_trans,push_assoc,push_trans,push_prod,push_swap,push_refl,push_assoc_symm,
    repeated_tens,repeated_zero,push_symm_push]

private lemma wire_pair (x x' : State (H.pull F) M) (y : State (H.pull F) N)
    (c : State (H.pull F) (M.prod P)) {d : ℝ} (r : ℝ)
    (hq : 0 < dist c 0 ∧
      dist (interp 0 c d) (x' ⊗ₑ 0) ^ 2 + 2 * d^2 * dist c 0 * r ≤
        dist (interp 0 c d) (x ⊗ₑ 0) ^ 2) :
    let w := wire (N := N) c 0
    0 < dist w 0 ∧
      dist (interp 0 w d) (repeated (x' ⊗ₑ y) ⊗ₑ 0) ^ 2 + 2 * d^2 * dist w 0 * r ≤
        dist (interp 0 w d) (repeated (x ⊗ₑ y) ⊗ₑ 0) ^ 2 := by
  have hz : wire (F := F) (H := H) (M := M) (N := N) (P := P) 0 0 = 0 := by simp [wire]
  have g : Isometry (fun z : State (H.pull F) (M.prod P) => wire (N := N) z 0) := by
    refine Isometry.of_dist_eq fun z z' => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    simp [wire_dist]
  dsimp only
  rw [← hz,g.dist_eq]
  refine ⟨hq.1,?_⟩
  rw [← g.interp 0 c d, ← wire_tens,← wire_tens,wire_dist,wire_dist]
  linarith [hq.2]

end Wire

private lemma variance {M P : Lab finiteKit} (b : RayBeam (R.Family H M))
    {t u} (ht : 0 ≤ t) (hb : b.variance ≤ u) (w : PosReal) :
    dist 0 (b.point t w ⊗ₑ (0 : State _ P)) ^ 2 ≤ w * (t^2 * u) := by
  have h0 : ((0 : R.Family H M) w ⊗ₑ (0 : State _ P)) = 0 := by simp
  rw [← h0, dist_tens_sq, dist_self, zero_pow (by decide : 2 ≠ 0), add_zero,
    RateAtlas.Family.dist_sq_apply, ← b.start, b.ray le_rfl ht, zero_sub, neg_sq]
  have := w.property
  gcongr

open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]

public structure Headset (S : FieldSetup F) (q : Gears) (x : Chip)
    (m : Micro) (B γ : ℝ) : Prop where
  listener : Listener m S.Main (scale q x m) B γ
  budget : 2 * m.lg^10 * m.M ^ (0.001 : ℝ) ≤
    γ/2 * loud S.chassis x m none (.inr none)
  loss : m.lg^11 ≤ γ/2 * m.M

variable {S : FieldSetup F} {p : Nat.Primes}
  {Q : Choir R H p} {t : Tuner} {m : Micro} {q : Gears} {x : Chip}
  {B γ ℓ : ℝ}

private lemma separates_of {v : Vibe R H S.chassis m none}
    {s : Set (Vibe R H S.chassis m none)} {P : Lab K}
    (c : State H ((S.chassis.rowLab R x m none (.inr none)).prod P))
    (h : ∀ u ∈ s, ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < dist c 0 ∧
      dist (interp 0 c d) ((u.detVol x).point d ⊗ₑ 0) ^ 2 +
        2 * d^2 * dist c 0 * m.M ^ (0.001 : ℝ) ≤
        dist (interp 0 c d) ((v.detVol x).point d ⊗ₑ 0) ^ 2) :
    Separates x v s := by
  rintro ⟨u,hu⟩
  obtain ⟨_,p,_⟩ := (h u hu).exists
  exact ⟨_,c,p,fun v hv => (h v hv).mono fun _ h => h.2⟩

public theorem Drive.separates [ShellBaseAPI] [SpliceAPI]
    (cfg : Drive S.chassis t q x m Q)
    (cool : CoolLaw) (ruler : Ruler S q x m ℓ (toll B)) (ping : Headset S q x m B γ)
    {I : Type} {g} {T : I → S.chassis.Songs p m none}
    (ha : RealArray S x ℓ B g T) (i : I) :
    Separates x (Q.vibe t (T i))
      ((fun j => Q.vibe t (T j)) ''
        {j | sep m ≤ ‖Z S q x m (g i) - Z S q x m (g j)‖}) := by
  let r : S.chassis.ScannerRow := .inr none
  let w := S.chassis.rate x m none r
  obtain ⟨D,hD,e⟩ := ha.det i
  obtain ⟨E,hE,thick⟩ := e.bounds
  have : Nonempty (Fin S.g) := Fin.pos_iff_nonempty.mp S.g_pos
  have hv := cfg.ripe none r
  obtain ⟨P,ξ,hξ,gap⟩ := listen (dst := S.lie.dst) (src := S.lie.src)
    cool ping.listener cfg.valid cfg.big hv rfl rfl w E thick hE.ok
  apply separates_of (wire (N := m.spareLab S.Main) (ξ.ray 0 (m.M * tick x m none)) 0)
  rintro _ ⟨j,hz,rfl⟩
  have snug := (ruler.pair _ (ha.mem i) _ (ha.mem j)).2
  have hi := (ruler.pair _ (ha.mem j) _ (ha.mem i)).2.small
  rw [show (g i)⁻¹ * g j = ((g j)⁻¹ * g i)⁻¹ by group, map_inv] at hi
  have hk := tick_pos x m none
  filter_upwards [array_together x ha i j (r := r) trivial,
    Ioo_mem_nhdsGT (div_pos hD hk), Ioo_mem_nhdsGT zero_lt_one]
    with d hp hn hd
  have a := cfg.valid.inTune cfg.big hv hp.left.1 hp.left.2
  have b := cfg.valid.inTune cfg.big hv hp.right.1 hp.right.2
  have h := gap snug hz hi hp.left.1 hp.right.1 a b (mul_pos hk hd.1).le
    ⟨hE.eq,hE.bounds.mono ((le_div_iff₀' hk).mp hn.2.le)⟩ hp.see
  unfold Vibe.detVol
  rw [point,point]
  apply wire_pair
  exact receive _ _ _ _ ping.listener.gap w.property hk hd.1 hd.2.le hξ h
    (variance _ (mul_pos hk hd.1).le b.variance.2 w)
    (by simpa only [loud_eq] using ping.budget) ping.loss

end
end OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid
