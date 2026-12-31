module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.MeshLease
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Ledger

/-!
# Mixed income: strong yaw estimates and era fusion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH
open Supply PIT Emission Filter Lander _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}

open Terrain

namespace Stay

variable (v : Stay h.plate U y)

/-- A ticket owed consideration. -/
structure Due (n : ℕ) (a : ℚ) (x : Qty) (z : ℚ) (A : I → Tokens) : Prop where
  live : XP.Live v.g a x z
  load : Load v.d v.g x A
  positive : 0 < z → ∃ t, Tier v.d v.g n x A t

abbrev blend {A C} (α : v.Panels A) (β : v.Panels C) (W) : v.Panels W :=
  fun i => knit m.outpost _ _ _ (α i) (β i)

/-- Valid as a mixed ingredient on all relevant moods. -/
abbrev Safe {j : ℕ} (φ : Fleck (fun i => (v.T i).venue) j)
    (k : v.labels) (A : I → Tokens) (z : ℚ) (i : I) (t : Terrain l y) :=
  (v.lease φ t A i).job.Strong (v.inner i) z (fun n => k n (v.lot A i n))

end Stay

variable [Serre.Available.{0}] {D : Daylight S}
    {v : Stay h.plate U y}
    {H' : Legend.Patch l} {j : ℕ}
    {R : Province l} {site : Site R} {r : I → Ribbon m.outpost S} {n : ℕ} {a : ℚ}
variable {M : Type} {φ : M → Fleck (fun i => (v.T i).venue) j}
    {k : M → I → Ribbon m.outpost S}
variable {A C W : I → Tokens} {x u : Qty} {z z' : ℚ}

namespace Endowed

open CategoryTheory.Langlands

variable (s₀ : Endowed D site v.d v.T v.g j a r φ k n)
include s₀

lemma safe (h : v.Due n a x z A) (μ : M) :
    ∀ᶠ i in U.f, ∀ t, v.Mood x A i t →
      v.Safe (φ μ) (fun n => r n z) A z i t := by
  rcases h.live.nonneg.eq_or_lt with e|e
  · subst z
    apply Eventually.of_forall
    intro i t d ε hε
    apply Eventually.of_forall
    intro j
    filter_upwards [eventually_ge_atTop 0] with D hd s _
    apply le_trans (gap_anti_right bot_le _)
    rw [gap,inf_bot_eq,Sb.rk_bot,rk_genRed,Rat.cast_zero,zero_mul,max_self,zero_mul,sub_zero]
    exact mul_nonneg (mul_nonneg hε.le ((Terrain.cap m.outpost v.T t v.zoom (A i).pay).mass_pos _).le) hd
  obtain ⟨_,q⟩ := h.positive e
  have secured := s₀.secures h.live e q
  filter_upwards [secured.wax μ, v.d.epoch.eventually_iff.mp (secured.includes μ)]
    with i w inc t d
  have sw : v.Safe (φ μ) (fun n => k μ n z) A z i t := by
    apply ((wax_pass_iff _ _ _ _ _ _ _ _ _).mp ?_).1
    intro c
    filter_upwards [d.lot, w c] with j hj wj
    change glyph _ _ _ = _ at hj
    rw [hj] at wj
    exact wj
  intro ε hε
  filter_upwards [sw ε hε,d.lot,inc] with j good hj inc
  change k μ j z (v.letters A j) ≤ r j z (v.letters A j) at inc
  rw [hj] at inc
  exact good.mono fun _ h s hs =>
    (gap_anti_right (genRed_mono _ inc) _).trans (h s hs)

end Endowed


namespace Canton
variable {standard : Bool}

variable {c : Census}

lemma fuse (g : Canton D H' v j site r n a standard) (e : Permit D c h)
    (a₀ : v.Due n a x z A) (b₀ : v.Due n a u z' C)
    (c₀ : v.Due n a (x+u) (z+z') W)
    (cat : ∀ᶠ i in U.f, CatWords (A i).pay (C i).pay (W i).pay) :
    v.Soft (v.gem r (z+z') W) (v.blend (v.gem r z A) (v.gem r z' C) W) := by
  rcases c₀.live.nonneg.eq_or_lt with p|p
  · rw [← p]; exact g.yaw_zero _
  obtain ⟨M,φ,k,s⟩ := g.secured
  obtain ⟨_,q⟩ := c₀.positive p
  have secured := s.secures c₀.live p q
  apply secured.earn
  intro μ
  apply tendsto_epoch v.d.epoch
  filter_upwards [cat, v.moods a₀.load a₀.live.white,v.moods b₀.load b₀.live.white,
    e.shifts (s.morn μ) c₀.load c₀.live p, s.safe a₀ μ,s.safe b₀ μ,secured.wax μ]
  rintro i cat ma mb ⟨t,w⟩ sa sb wk
  have a := ma t w.fits w.climate
  have b := mb t w.fits w.climate
  have strength := mesh_strong m.outpost v.T t v.zoom (φ μ) cat
    (by simp [a.slots,g.slots]) (by simp [b.slots,g.slots]) a.lunch.valid b.lunch.valid
    (Rat.cast_nonneg.mpr a₀.live.nonneg) (Rat.cast_nonneg.mpr b₀.live.nonneg)
    (sa _ a) (sb _ b)
  rw [← Rat.cast_add] at strength
  apply (w.achieves (fun n => k μ n (z+z')) wk _ strength).congr'
  filter_upwards [a.lot,b.lot,w.lot] with n a b c
  dsimp only [Stay.blend, Stay.gem, Stay.scale]
  rw [a,b,c]

end Canton

end OAI.NumberTheory.Langlands.LatticeModifications.KH
