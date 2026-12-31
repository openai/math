module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum.Bound
import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum.Lever
import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum.Rotor

/-! Applying matrix comparison, from a Dial and the tick input. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum

set_option autoImplicit false
open scoped Ac

open PIT Supply Dust

variable {I : Type} {M : Machine I} {i : I} (t : Tick M i)
  {ℓ : Lamp (M.bench i)}

local notation "CF" => (Tokens → Cell Badge)

variable {p r : Pkt (M.N i) Grade}

section

variable {κ : Type} (X : κ → CF) (Y : CF) (U : κ → Cell Badge)

private def arm (w : Fan (B := M.bench i) (fun k => t.w.v (U k)))
    (p : Pkt (M.N i) Grade) : Lever (M.bench i) κ p.idx w.D w.E where
  aux j := (p.term j).aux
  X k j := t.w.v (X k (word (p.term j)))
  Y j := t.w.v (Y (word (p.term j)))
  push k j :=
    let P := word (p.term j)
    Insert.one (t.w.mult (X k P) (U k) (Y P)) (w.g k)

private theorem flick [Fintype κ]
    (hp : t.Fits p) (hr : t.Fits r)
    (f : ∀ k, rows t (X k) p r) (g : rows t Y p r)
    (sq : ∀ k, Across t (X k) Y (U k) (f k) g)
    (w : Fan (B := M.bench i) (fun k => t.w.v (U k))) (δ : ℝ)
    (pay : ∀ P, t.dom P →
      w.Pays ℓ (fun k => t.w.mult (X k P) (U k) (Y P)) δ) :
    Tracks (∑ k, toll t _ ℓ (f k)) (toll t _ ℓ g)
      (∑ k, mass t (X k) p) (mass t Y p)
      (wt M i p * δ) (wt M i r * δ) :=
  Lever.compare (arm t X Y U w p) ℓ.eye (arm t X Y U w r)
    w.hd w.he (δ := δ) (fun j => pay _ (hp.dom j)) (fun j => pay _ (hr.dom j))
    f g (fun k => sq k (w.g k))

end

variable {t} {cap ε : ℝ} (h : t.Valid ℓ cap ε)
  (hp : t.Fits p) (hr : t.Fits r)
  {f : Mat (M.R i) (M.bench i).A p r} (d : Dial t ℓ f)

include h hp hr

theorem Dial.flickStart (a : Bool) :
    Tracks (toll t _ ℓ (d.start a)) (toll t _ ℓ (d.wide a))
      (mass t (t.start a) p) (mass t (t.wide a) p)
      (wt M i p * (ε * t.rate a)) (wt M i r * (ε * t.rate a)) := by
  obtain ⟨w, hw⟩ := fan_single h.lamp h.supply (t.w.v (t.push a))
  simpa using flick t (ℓ := ℓ) (fun _ : Unit => t.start a) (t.wide a) (fun _ => t.push a)
    hp hr (fun _ => d.start a) (d.wide a) (fun _ => d.push a) w (ε * t.rate a)
    (fun _ hP => hw _ ((h.fee hP).push a))

theorem Dial.flickBead (a : Bool) :
    Tracks (∑ j, (t.copies a j : ℝ) * toll t _ ℓ (d.bead j)) (toll t _ ℓ (d.wide a))
      (∑ j, (t.copies a j : ℝ) * mass t (t.bead j) p) (mass t (t.wide a) p)
      (wt M i p * (ε * t.rate a)) (wt M i r * (ε * t.rate a)) := by
  obtain ⟨w, hw⟩ := fan_row h.lamp h.supply (fun j => t.w.v (t.pull a j)) (t.copies a)
  simpa [Fintype.sum_sigma] using flick t (ℓ := ℓ)
    (fun k : (j : Fin t.n) × Fin (t.copies a j) => t.bead k.1)
    (t.wide a) (fun k => t.pull a k.1)
    hp hr (fun k => d.bead k.1) (d.wide a) (fun k => d.pull a k.1) w (ε * t.rate a)
    (fun P hP => hw (fun j => t.w.mult (t.bead j P) (t.pull a j) (t.wide a P))
      ((h.fee hP).pull a))

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum
