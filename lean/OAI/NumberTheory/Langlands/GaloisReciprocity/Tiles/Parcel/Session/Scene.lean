module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ParcelAPI.ParcelAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Window
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Tower
public import OAI.Analysis.Langlands.Growth.Tactic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.WorldBuilder

/-!
# The experiment, set up at a hypothetical local packing counterexample
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
open scoped _root_.OAI.Analysis.Langlands

open Logic.Langlands.Pulse Real


namespace Session

open Analysis.Langlands ArithmeticGeometry.Langlands

section
variable [Scope] [Clock]

class Scene where
  T [Tick] : ℝ
  k [Tick] : ℝ
  ε : ℝ
  H [Tick] : ℝ
  S [Tick] : ℝ
  cost [Tick] : ℝ
  R [Tick] : Finset Nat.Primes
  ℓ [Tick] : Nat.Primes → Nat.Primes
  u [Tick] : ℝ
  box [Tick] : Pack.Box ℝ
  M : Mission
  L [Tick] : Stage M
  K : ℕ
  hk : Huge (glim k)
  hT : Huge (glim T)
  kb : PowerGap (glim k) base
  fT : PowerGap fuel (glim T)
  pos : 0 < ε
  hH : glim H ≺ₙ glim (k*T)
  s_top : glim S ≺ₙ glim (k*T)
  hS : Huge (glim S)
  s_bot : glim T ≺ₙ glim S
  hcost : glim cost ≺ₙ glim (k*T)
  hbox : glim box.m ≼ₙ glim (k*T)
  err : Limited (glim box.err)
  hK : 0 < K
  trial : Often (Pack.LocalTrial (M.value M.d) Pack.realBase T k ε H S cost R ℓ u box)
  mass : ¬Negligible (glim k) (glim (Pack.mass R))
  world : World L (exp (3*(30*T)))
  kit : Often (L.PackKit K (30*T))
  mesh : Often (L.Mesh (exp (3*(30*T))))

open Scene
variable [Scene]

/-- Sensor horizon. -/
abbrev F [Tick] := 30*T

/-- Working precision. -/
abbrev prec [Tick] := exp (15*T)

/-- Pixel precision. -/
abbrev px [Tick] := exp (3*F)

/-- Digit account. -/
abbrev cash [Tick] := k*T

lemma bT : PowerGap base (glim T) := between.trans (credit.trans fT)
lemma rT : PowerGap rate (glim T) := credit.trans fT
lemma kT : PowerGap (glim k) (glim T) := kb.trans bT

lemma bt : Huge base ∧ Huge (glim T) ∧ PowerGap base (glim T) := ⟨large,hT,bT⟩
lemma rt : Huge rate ∧ Huge (glim T) ∧ PowerGap rate (glim T) := ⟨rich,hT,rT⟩
lemma ft : Huge fuel ∧ Huge (glim T) ∧ PowerGap fuel (glim T) := ⟨flush,hT,fT⟩
lemma kt : Huge (glim k) ∧ Huge (glim T) ∧ PowerGap (glim k) (glim T) := ⟨hk,hT,kT⟩

scoped macro "pace" " [" hs:term,* "]" : tactic =>
  `(tactic| growth unfold [glim, Often, grep] [$hs,*])

lemma rich_cash : Huge (glim cash) := by pace [hk,hT]
lemma horizon : Huge (glim F) := by pace [hT]

end

lemma api_of_scene (laws : Band.Theorem) (no : ∀ [Scope] [Clock] [Scene], False) :
    ParcelAPI where
  localPack m sup := by
    intro I U t ε ht pos k _ H S cost R ℓ u box hH ss hs ts hc hb he ht'
    by_contra ng
    let : Scope := ⟨I,U⟩
    have slow : Huge (U.cls k) ∧ PowerGap (U.cls k) (U.cls t) := by
      constructor <;> growth unfold [Pack.slow] [ht]
    obtain ⟨b,bl,kb,bt⟩ := between_gap slow.1 ht slow.2
    obtain ⟨_,rfl,fT⟩ := start_clock bl ht bt
    have hr : Huge (glim (30*t Tick.val)) := by
      change Huge (U.cls (fun i => 30*t i))
      growth [ht]
    obtain ⟨K,hK,L,w,kit⟩ := sup.build_pack laws hr
    let : Scene := {
      T := t Tick.val, k := k Tick.val, ε := ε
      H := H Tick.val, S := S Tick.val, cost := cost Tick.val
      R := R Tick.val, ℓ := ℓ Tick.val, u := u Tick.val, box := box Tick.val
      M := m, L := L, K := K, hk := slow.1, hT := ht, kb := kb, fT := fT
      pos := pos, hH := hH, s_top := ss, hS := hs, s_bot := ts, hcost := hc
      hbox := hb, err := he, hK := hK, trial := ht', mass := ng
      world := w, kit := kit.imp fun h => h.2, mesh := kit.imp fun h => h.1
    }
    exact no

end Session

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
