module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anther.Bouquet
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Permit
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Permit.Draught

/-!
# Candle continuity in yaw
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Anther

open KH Supply PIT Filter
open scoped _root_.Topology

private lemma ranks {I : Type*} {α : I → Type*} [∀ i, Lattice (α i)] [∀ i, Ranked (α i)]
    {U : Filter I} {x y : ∀ i, α i} {a : ℝ} {s : I → ℝ}
    (hs : ∀ i, 0 < s i)
    (r : Tendsto (fun i => rk (x i) / s i) U (𝓝 a))
    (d : Tendsto (fun i => rdist (x i) (y i) / s i) U (𝓝 0)) :
    Tendsto (fun i => rk (y i) / s i) U (𝓝 a) := by
  apply r.congr_dist
  apply squeeze_zero (fun i => dist_nonneg) _ d
  intro i
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (hs i)]
  exact div_le_div_of_nonneg_right (abs_rk_sub_le_rdist ..) (hs i).le

private lemma gaps {I : Type*} {α : I → Type*} [∀ i, Lattice (α i)] [∀ i, Ranked (α i)]
    {U : Filter I} {x y : ∀ i, α i} {a b : ℝ} {s : I → ℝ}
    (l : Tendsto (fun i => rk (x i) / s i) U (𝓝 a))
    (r : Tendsto (fun i => rk (y i) / s i) U (𝓝 b))
    (d : Tendsto (fun i => gap (x i) (y i) / s i) U (𝓝 0)) :
    Tendsto (fun i => gap (y i) (x i) / s i) U (𝓝 (b-a)) := by
  have R := (r.sub l).add d
  rw [add_zero] at R
  apply R.congr
  intro i
  unfold gap
  rw [inf_comm]
  ring

open Filigree Wall Emission _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}]
  {B : Backdrop} [QLinear B.N]
  {p : Nat.Primes} {b : Foundry B S} {s : b.Shop}
  {o : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {g : Rise l Unit} {y : ℕ → S.QuakeShape}
  {K : Set S.clock.Color} {t : Terrain l y} {f : Face} {j : ℕ}
  {D : Daylight S} {r : Reservoir} {c : Census}
  {I : Type} {U : UFrame I} {d : Deck U} {u : Face}
  {h : o.Warranty s l H}

private theorem yaw (P : Permit D c h) {T : I → Terrain l y}
    {φ : Fleck (fun i => (T i).venue) j} {a x A n b b'}
    (fit : Terrain.Fitting U u T) (sub : f ⊆ u) (under : d.Under u) (cov : d.Covers f)
    (m : Morning D U T f φ a) (t : Tier d f 3 x A n)
    (live : XP.Live f a x b') (pos : 0 < b) (le : b ≤ b')
    {k k' : ∀ i, o.outpost.Cuts S (glyph d A i)}
    (w : WaxYears d T φ b k) (w' : WaxYears d T φ b' k') :
    Tendsto (fun i => gap (k i) (k' i) / (T i).unit B.gears (glyph d A i)) U.f (𝓝 0) ∧
    Tendsto (fun i => gap (k' i) (k i) / (T i).unit B.gears (glyph d A i))
      U.f (𝓝 (φ.blot.rent b' - φ.blot.rent b)) := by
  obtain ⟨v,rfl,rfl,rfl⟩ := P.feast fit sub m.slots under cov
  have lo := live_left live pos le
  have pos' := pos.trans_le le
  have cheap :
      Tendsto (fun i => gap (k i) (k' i) / (v.T i).unit B.gears (glyph v.d A i)) U.f (𝓝 0) := by
    obtain ⟨_,rfl⟩ := Stay.extend_labels _ k
    obtain ⟨_,rfl⟩ := Stay.extend_labels _ k'
    exact P.soft_wax m t.load lo pos le _ _ w w'
  refine ⟨cheap, gaps ?_ ?_ cheap⟩
  · exact ranks (fun i => Terrain.unit_pos ..)
      (P.seal_era m v.valid (v.winter.mono v.sub) t.load lo pos).2
      (P.wax_dist m t lo pos k w)
  · exact ranks (fun i => Terrain.unit_pos ..)
      (P.seal_era m v.valid (v.winter.mono v.sub) t.load live pos').2
      (P.wax_dist m t live pos' k' w')

public theorem waxLeft (P : Permit D c h) : WaxLeft o.outpost l D := by
  intro I U d y t f u j φ a A n x b be _ m tier live pos k wax
  have gap := fun (c : ℚ) (cp : 0 < c) (lt : c < b) =>
    yaw P (be.fits.const _) be.sub be.under be.covers m tier live cp lt.le
      (wax c cp lt.le) (wax b pos le_rfl)
  refine ⟨fun c cp lt ε pe => (gap c cp lt).1.eventually (gt_mem_nhds pe), ?_⟩
  intro ε pe
  have ct : Continuous (fun c : ℚ => φ.blot.rent b - φ.blot.rent c) :=
    continuous_const.sub (φ.blot.rent_continuous.comp Rat.continuous_coe_real)
  have lim : Tendsto (fun c : ℚ => φ.blot.rent b - φ.blot.rent c) (𝓝[<] b) (𝓝 0) := by
    simpa only [sub_self] using (ct.tendsto b).mono_left (nhdsWithin_le_nhds (s := Set.Iio b))
  filter_upwards [Ioo_mem_nhdsLT pos, lim.eventually (gt_mem_nhds pe)] with c cc fee
  exact (gap c cc.1 cc.2).2.eventually (gt_mem_nhds fee)

end OAI.NumberTheory.Langlands.LatticeModifications.Anther
