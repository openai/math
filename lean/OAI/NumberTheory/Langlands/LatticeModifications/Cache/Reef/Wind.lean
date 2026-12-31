module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Leeway
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Dial
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Meltem
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Mistral
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.CipherClip

/-!
# The regatta of leases
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
open Supply PIT Emission Cuisine Stereo DG _root_.CategoryTheory Seawall _root_.Filter Topology

set_option autoImplicit false

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {t : Twin} {m : S.Records}
variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
variable {M : Type} [GeneralizedBooleanAlgebra M]
variable (π : (W.bind Z).Reindex U) (h : Perch x U t.fx t.fy m)
  (p : x.Buttons) (s : ℕ → ℕ) (σ : Tide.Strait t)
  (r : Recipe U (x.lamp m) M)
  (rs : ∀ i, Recipe (Z i) (Tide.rowLamp π x m i) M)
  (Ω : M)

open Stand Drape

-- Cheaper through definitional seams in the venue and graph categories.
set_option backward.isDefEq.lazyProjDelta false

variable {π h σ r rs Ω} {l : Aglet I}
local notation "T₀" => h.cart σ r Ω l
local notation "Ts" => carts π h σ rs Ω l

variable {p s} {d : Daylot Unit}

open Lab in
omit [Serre.Available] in
private theorem high {J : Type} [Finite J] (d : Stencil Unit J)
    (z : d.origin = 0) (pos : ∀ j, 0 < d.dir () j) :
    Tendsto d.label atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have many : ∀ᶠ a : Unit → ℚ in atTop, ∀ j, b j / d.dir () j ≤ a () :=
    eventually_all.2 fun j =>
      (eventually_ge_atTop (fun _ => b j / d.dir () j)).mono fun _ h => h ()
  refine many.mono fun a ha => ?_
  have e : d.label a = a () • d.dir () := by
    simp [Stencil.label,Stencil.mat,z,Euler.columns_apply]
  rw [e]
  exact fun j => (div_le_iff₀ (pos j)).mp (ha j)

theorem bright (camp : Camp π h σ r rs Ω) (g : Spring π h l)
    (hd : RayOK s t.fx d) (n : Seawall.Rod h d) :
    (T₀).Bright n where
  zero := rfl
  pos := hd.pos
  high v := eventually_map.2 <|
    ((high (d.stencil t.fx) rfl hd.pos).eventually
      (camp.market.highX l v g)).mono fun i h => h _ (n.label i)

theorem meltem [Forge.DialLaw] [RoofLaw]
    (b : Border π h p s σ r rs Ω)
    (camp : Camp π h σ r rs Ω)
    (g : Spring π h l)
    (back : (T₀).Backing)
    (many : ∀ᶠ i in W.f, (Ts i).Backing)
    (hd : RayOK s t.fx d) :
    Nonempty (Meltem π h σ r rs Ω l d) := by
  have cx : h.ex.Choir π p s t.fx m :=
    ⟨b.ci,b.bij,b.listed.valid.gx,b.rows.mono fun _ j => j.valid.gx⟩
  let beacon := h.ex.beacon p d t.fx m
  have cal := (cx.full.choose_spec.beacon hd.ok).calibrated
  have large := many.and (cx.beaconRows hd.ok)
  exact ⟨{
    camp := camp
    spring := g
    dry := back
    ruler := beacon.ruler
    cal := cal
    bright := bright camp g hd _
    ok := _
    large := large
    wet := fun _ h => h.1
    run := fun _ h => h.2.calibrated
  }⟩

omit [Serre.Available] in
public theorem windLaw [Forge.DialLaw] : WindLaw where
  blows b camp _ g back many := {
    rowS := fun _ hd => by
      obtain ⟨z⟩ := meltem b camp g back many hd
      exact ⟨z.rod,z.ok,z.again,z.bright,z.large,z.regatta⟩
    rowT := windT camp g back many
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
