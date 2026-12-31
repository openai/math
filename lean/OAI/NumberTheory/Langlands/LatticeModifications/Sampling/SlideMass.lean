module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Alto.Mass
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.AltoChart
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Melody
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LyricValue

/-! # Through a shortening leg: actual order -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s₀ : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s₀ d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
    {I : Type} {U : UFrame I} (T : TwoStage F U)

open UFrame Filter
open scoped Ultra
open MulOpposite _root_.Topology

variable {i : Fin d}
variable {c : Alto B i} {V : Finset c.K.Places} {e : ℝ}
    {t : Fin d → ℝ} (s : c.chart.Slide ct U V e)

lemma slide_order (v : Atrium H) (q : Face H) (f : q.A ⟶ U.up F.ring)
    (w : c.K.Places) (h : w ∈ V) (b : Mist.Focus U F c.K s.β w)
    (spec : Y.space.map T.vO (q.point f) = Y.spIncl.app
      (((Deck.Chart.Slide.Route.focus (s := s) w h b).fore.map T.vO).pt))
    (a : I → unitBall F.K) (ha : q.values f i = U.cls a) :
    ∀ᶠ n in U.f, ‖a n‖ ≤
      Real.exp (-((c.mass w : ℝ) * (s.x n).Γ.leg w (Berk.pt (s.z n)))) := by
  obtain ⟨d,nz,mass,r⟩ := c.mass_coeff v w
  let loc := CommAlgCat.ofHom b.loc
  have e : q.point (f ≫ T.vO) = Y.spIncl.app
      (Y.special.space.map (loc ≫ T.vO) (c.b.sat w).pt) := by
    rw [Face.point,Y.space.map_comp,Y.special.space.map_comp]
    exact spec
  obtain ⟨u,hu⟩ := (r q _ _ e).symm
  change T.reduce (b.loc d) * u.val = T.reduce (q.values f i) at hu
  let m := b.full h s.mistU
  have unit : IsUnit (m.gen T (c.K.locGen w d)) := (isUnit_iff_ne_zero.mpr nz).map _
  have red : T.spec (T.coarsen (q.values f i)) =
      T.frac u.val * T.spec (m.gen T (c.K.locGen w d)) := by
    have z : T.coarsen (b.loc d) = m.gen T (c.K.locGen w d) := b.coarsen T m d
    rw [← z, ← T.reduce_eq, ← T.reduce_eq, ← hu, map_mul,mul_comm]
  have cost := lyricVal_spec T _ _ unit u.val u.isUnit red
  rw [lyricVal_focus T m b nz,T.coarsen_eq,ha,F.vIn_cls,lyricVal,U.map_cls] at cost
  have l : ∀ᶠ n in U.f, (s.β n).w = w := b
  filter_upwards [U.cls_eq.mp cost,l] with n j hn
  rw [(s.x n).Γ.leg_pt h]
  change ((s.x n).Γ.branch (s.z n)).w = w at hn
  rw [ite_eq_left hn.symm,mass]
  rcases (norm_nonneg (a n)).eq_or_lt with n|n
  · exact n.symm.trans_le (Real.exp_pos _).le
  exact (Real.log_le_iff_le_exp n).mp (le_neg.mpr j.ge)

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
