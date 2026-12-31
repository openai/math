module

public import OAI.NumberTheory.Langlands.LatticeModifications.Estate
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-! Core crown economics: access for any bright light and price-independent gross. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

variable {l : S.Scope p} {I : Type}
variable [Fintype I] [DecidableEq I]
variable {g : Rise l I} {D : Diadem g} (k : Crown D)

open AG Filter
open scoped _root_.Topology

namespace Rise.Dye.Valid

open LinearAlgebra.Langlands

/-- Access is independent of palette. Move a small amount of a
chamber-polarising width into whichever sides are bright. This
only changes price by a vertical class. -/
theorem shift {O : Layer (g.shape g.base)} {X : Farm O}
    {d : g.Dye X} (h : d.Valid) (w e)
    (he : X.hrz w - X.cl e ∈ X.special.gd.positive)
    {x} (hx : g.Bright x) :
    ∃ v, d.price x - X.cl v ∈ X.special.gd.positive := by
  obtain ⟨s, hs⟩ := hx.carve ((g.width g.base).symm w)
  obtain ⟨t, ht, ht'⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (hs.filter_mono nhdsWithin_le_nhds)).exists
  let y := g.strip s ((g.width g.base).symm w)
  let v := d.right (y true)
  refine ⟨t • (v + e), ?_⟩
  have hy : d.price y = X.hrz w + X.cl v := by
    rw [d.price_def, sumPair_strip, LinearEquiv.apply_symm_apply]
  have eq : d.price x - X.cl (t • (v + e)) =
      t • (X.hrz w - X.cl e) + d.price (x - t • y) := by
    rw [map_smul, map_add, smul_add, smul_sub, map_sub, map_smul, hy, smul_add]
    abel
  rw [eq]
  exact PointedCone.add_mem_algInterior (X.special.gd.positive.smul_mem ht he) (h.weak ht')

theorem cell {A : Ordnance (g.shape g.base)} (b : A.Body)
    {O} (X : A.Cell O) {d : g.Dye X.farm} (h : d.Valid)
    {x} (hx : g.Bright x) :
    ∃ v, d.price x - X.farm.cl v ∈ X.farm.special.gd.positive := by
  obtain ⟨e, _, he⟩ := b.access X
  obtain ⟨t, _, ht⟩ := he (Shape.valid_principal _)
  rw [← map_smul] at ht
  exact h.shift _ _ ht hx

end Rise.Dye.Valid

namespace Crown

theorem access (X h) {x} (hx : g.Bright x) :
    ∃ v, k.price X h x - X.farm.cl v ∈ X.farm.special.gd.positive := by
  obtain ⟨e, _, he⟩ := k.epoch.armed.access X
  obtain ⟨t, _, ht⟩ := he (Shape.valid_principal _)
  rw [← map_smul] at ht
  exact (k.valid X h).shift _ _ ht hx

theorem weak_price (X h) {x} (hx : g.Bright x) :
    k.price X h x ∈ X.farm.special.gd.weak :=
  (k.valid X h).weak hx

include k in
theorem level (X : D.Rig) : (1 : ℕ∞) ≤ X.O.level := by
  exact_mod_cast k.epoch.armed.high.trans X.high

theorem pull_price {X Y : D.Rig} (a : X.Arrow Y) (hX hY x) :
    EPicR.pull a.transplant.map (k.price X hX x) = k.price Y hY x := by
  unfold price
  rw [k.compat a hX hY, Rise.Dye.pull_price _ _ (k.level X)]
  rfl

variable {σ : Type} (w : g.Wheel σ)

theorem estate_sound : (k.estate w).Sound where
  toPolicy := k.policy
  pull := by
    rintro i j _ ⟨a,rfl⟩ x
    exact k.pull_price a i.2 j.2 _
  wide_add {x y} hx hy := by
    change g.Bright (g.split (w (x+y)))
    rw [map_add, map_add]
    exact Rise.Bright.add hx hy
  wide_smul {x t} hx ht := by
    change g.Bright (g.split (w (t • x)))
    rw [map_smul, map_smul]
    exact Rise.Bright.smul hx ht
  access hx := by
    obtain ⟨X,hX⟩ := k.nonempty
    exact ⟨k.row X hX, k.access X hX hx⟩

theorem weak_zero {x} (hx : (k.O w).wide x) :
    (k.O w).weak x 0 := by
  obtain ⟨X,hX⟩ := k.nonempty
  exact Bunker.Estate.weak_hor (i := k.row X hX) (k.weak_price X hX hx)

theorem gross_price (X h x) :
    (k.crop X).gross (k.price X h x) =
      (g.shape g.base).volume (g.width _ (g.sumPair x)) := by
  rw [Rise.Dye.price_def, (k.crop_honest X).gross_add_cl, k.gross_hrz]

end Crown

namespace Rise

variable (g)

theorem volume_width (s) (w : g.Panel → ℝ) :
    (g.shape s).volume (g.width s w) =
      ∏ i, S.clock.volume (fun j => w (i,j)) := by
  unfold Shape.volume ClockData.volume
  rw [← Fintype.prod_prod_type']
  apply Fintype.prod_equiv (g.panel s)
  intro j
  have : (g.shape s).panelDim j = S.clock.dim (g.panel s j).2 := g.panelDim s j
  rw [width_apply, this]

theorem volume_split (s u) :
    (g.shape s).volume (g.width s (g.sumPair (g.split u))) =
      ∏ i, S.clock.lenRR 0 (S.clock.bleed (u i)) := by
  rw [volume_width]
  simp only [sumPair_split, ClockData.lenRR, ClockData.vol_zero, map_one, div_one]

end Rise

namespace Crown

theorem gross_split (X h u) :
    (k.crop X).gross (k.price X h (g.split u)) =
      ∏ i, S.clock.lenRR 0 (S.clock.bleed (u i)) :=
  (k.gross_price ..).trans (g.volume_split ..)

theorem gross {σ : Type} (w : g.Wheel σ) (x) :
    (k.O w).gross x = ∏ i, S.clock.lenRR 0 (S.clock.bleed (w x i)) := by
  obtain ⟨X,hX⟩ := k.nonempty
  exact ((k.estate_sound w).gross k.paid (k.row X hX) x).trans (k.gross_split X hX _)

end Crown

end OAI.NumberTheory.Langlands.LatticeModifications
