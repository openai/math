module

public import OAI.NumberTheory.Langlands.LatticeModifications.Medallion.ABI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Salesman
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Metered
import OAI.NumberTheory.Langlands.LatticeModifications.Medallion.Carrier

/-!
# Minting deals

Combines the issuers and carrier comparison.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Medallion

open Emission Supply PIT Cuisine DG Pair Pair.Illum Exchange.Borealis Tide Stereo
open scoped Ac

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

section

variable {I : Type} [Serre.Available.{0}] {f : Starlight}
  {U : UFrame I} {m : f.records I}
  {t : Twin} {Z : Type} [GeneralizedBooleanAlgebra Z]
  {p : (f.years I).Buttons} {s : ℕ → ℕ}
  {σ : Strait t} {a : ℚ}
  {r : Recipe U (f.lamp m) Z} {fee : Qty → Z → ℝ}
  {kY kX : XP.Narrow (f.years I)}
  {feeY feeX : Qty → ℚ → Z → ℝ} {cross : Qty → ℚ → ℚ → Z → Prop}

open Primetime in
private lemma earns {z : Zoom t Z} {k : Bool → XP.Narrow (f.years I)} {v : ℝ}
    (h : Treats σ a r kY kX feeY feeX cross z k v) (i : Bool)
    {pay : Qty → ℚ → Z → ℝ}
    (hp : ∀ q b, Aim σ.Wide (bay σ i) a q b → ∀ ω, pay q b ω = v * z.xi i q b ω)
    {k' : XP.Narrow (f.years I)} (ek : k i = k') :
    PaidPlan.Earned m t.face σ.Wide (bay σ i) k' a r (subface t (!i)) pay ∧
      (∀ b ω, ContinuousOn (pay · b ω) {q | Aim σ.Wide (bay σ i) a q b}) := by
  obtain rfl := h.strait.symm
  obtain rfl := h.aperture i
  obtain rfl := ek
  refine ⟨⟨?_, h.treaty.paid i, h.treaty.bare i⟩, fun b ω => ?_⟩
  · intro q b u y n w hx sw ω
    rw [hp q b hx ω]
    exact h.treaty.charges i hx sw ω
  · exact (continuousOn_const.mul (h.cont i b ω)).congr fun q hq => hp q b hq ω

omit [Serre.Available] in
private lemma wide {F : Face} {p : Bay F} (h : p.Sound) : ∃ q, p.Wide q := by
  classical
  obtain ⟨b, hb⟩ := exists_rat_gt p.bound
  have hb0 : 0 < b := by exact_mod_cast lt_of_le_of_lt h.nonneg hb
  let q : Qty := fun r => if r ∈ F then b else 0
  have hq : q p.hub = b := ite_eq_left h.mem
  refine ⟨q, ⟨fun _ hr => ite_eq_right hr, ?_, ?_⟩, by rwa [hq]⟩
  · intro r
    change 0 ≤ if r ∈ F then b else 0
    split <;> simp [hb0.le]
  · intro slot hs
    rw [h.slots] at hs
    obtain rfl : slot = p.hub.1 := Finset.mem_singleton.mp hs
    exact ⟨p.hub.2, hq.symm ▸ hb0⟩

variable [Db.Law]

private lemma coins [CoreLaw] [Metered] [Salesman] {c : Seal.Mode} (uc : c.up)
    (M : Minted p s σ a r fee)
    (C : Coined p s σ a r kY kX feeY feeX cross) :
    Coin s σ a r fee c kY kX feeY feeX cross := by
  obtain ⟨_, _, _, h⟩ := C.treats
  obtain ⟨earnY, contY⟩ := earns h false h.left_fee h.left
  obtain ⟨earnX, contX⟩ := earns h true h.right_fee h.right
  have av := strait_avenue M.sound
  obtain ⟨_, wy⟩ := wide av.run
  obtain ⟨_, wx⟩ := wide av.side
  obtain ⟨_, punch, high⟩ := M.punch
  have ny := CoreLaw.night M.inert C.left c
  have nx := CoreLaw.night M.inert C.right c
  refine
    { nightY := ny, nightX := nx
      left := exists_paid ny av.run M.pos wy
      right := exists_paid nx av.side M.pos wx
      playsY := fun v x => ?_
      playsX := fun y u => ?_
      pullX := fun y j => pullX r fee feeX y j
      pullY := pullY r fee feeY
      carrier := fun sx sy => (comparisons M C sx sy _).1
      cap := fun sx sy => (comparisons M C sx sy _).2 _ }
  · refine Salesman.left M.ready M.inert M.sound M.act.live M.act.switching punch C.left
      earnY contY uc uc v.mount x.mount v.lens v.isOpen x.isOpen ?_
    intro i j
    have pose := av.aim_sum i.ok.sel j.ok.sel
    exact ⟨pose, high _ pose.wide⟩
  · refine Salesman.right M.ready M.inert M.sound M.act.live M.act.switching punch C.right
      earnX contX uc uc y.mount u.mount u.lens y.isOpen u.isOpen ?_
    intro i j
    rw [add_comm]
    have pose := av.symm.aim_sum j.ok.sel i.ok.sel
    exact ⟨pose, high _ pose.wide⟩

private lemma mints [CoreLaw] [Metered] [Auctioneer] [Salesman]
    (M : Minted p s σ a r fee) (c : Seal.Mode) (uc : c.up) :
    Mint p s σ a r fee c := by
  obtain ⟨_, ageY, ageX, _⟩ := M.ready.age
  have dy := CoreLaw.day M.inert ageY c
  have dx := CoreLaw.day M.inert ageX c
  have av := strait_avenue M.sound
  obtain ⟨_, wy⟩ := wide av.run
  obtain ⟨_, wx⟩ := wide av.side
  obtain ⟨_, punch, high⟩ := M.punch
  refine ⟨dy, dx, exists_bare dy wy, exists_bare dx wx, ?_, coins uc M⟩
  intro e y x
  refine Auctioneer.bare M.ready M.inert M.sound M.act M.good punch uc uc
    y.mount x.mount y.isOpen x.isOpen ?_
  intro i j
  have wide := av.sum i.ok.sel j.ok.sel
  exact ⟨wide, high _ wide⟩

end

theorem api_of [CoreLaw] [Metered] [Auctioneer] [Salesman] : API where
  mint := mints

end OAI.NumberTheory.Langlands.LatticeModifications.Medallion
