module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.GateStock.StockGate
public import OAI.NumberTheory.Langlands.BUP.Tempo
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Pull
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Fly
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Transmitting gate reserve through legs and BUPs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

namespace GateStock

open Filter Topology DSeries BUP

variable {X Y : Dial} {S : GateStock X} {z : ℍ} {b k η s : ℝ}

lemma Parked.fee {v} (p : S.Parked v)
    {g : Gate X} (t : g.Tiny (Homes S.home) η) :
    g.fee v ≤ η * (X.price I).mass v := by
  obtain ⟨u,h,⟨i⟩⟩ := p
  rw [Gate.fee_iso i,(X.price I).mass_iso i]
  exact t ⟨h,rfl⟩

/-- Plain leg. -/
theorem Has.pull {φ : X.C ⟶ Y.C} {S' : GateStock Y}
    (h : S'.Has z b k η) (d : X.Shows Y φ s)
    (park : ∀ v ∈ S.home, S'.Parked (φ.obj v))
    (ride : ∀ w v p, S'.risk w (φ.obj v) p = s * S.risk w v p) :
    S.Has z b k η := by
  obtain ⟨g,fg,r,t⟩ := h
  refine ⟨g.pull φ s,fg.pull (d z),?_,?_⟩
  · intro w wh wb v p
    rw [Gate.pull_fee (d z).pos,mul_left_comm k,le_inv_mul_iff₀ (d z).pos,← ride]
    exact r w wh wb _ p
  · rintro v _ ⟨hv,rfl⟩
    rw [Gate.pull_fee (d z).pos,inv_mul_le_iff₀ (d z).pos,mul_left_comm s,← (d I).mass]
    exact (park v hv).fee t


variable {ι : Type} {U : UFrame ι} [U.CI] {D : ι → Dial}
  {K : BUP U (fun i => (D i).C)} [BUP.Law]

abbrev aggregate
    (fare : ∀ z, K.MatchesNow (fun i => (D i).price z)) : Dial where
  C := K.cat
  price z := (fare z).fare

private theorem buy
    (fare : ∀ z, K.MatchesNow (fun i => (D i).price z))
    (g : ∀ i, Gate (D i)) (fit : ∀ᶠ i in U.f, (g i).Fits z η) :
    ∃ G : Gate (aggregate fare), G.Fits z η ∧
      ∀ v : K.pre.Obj,
        Tendsto (fun i => (g i).fee (v.1 i)) U.f (𝓝 (G.fee (K.ob v))) := by
  let L := BUP.now U (fun i => (g i).E) (fun i => (g i).Q)
  have m : L.MatchesNow (fun i => (g i).Q) := BUP.matches_now ..
  let f i := (g i).G
  have h : ∀ᶠ i in U.f, Spin ((D i).price z) (g i).Q (f i).h 3 η :=
    fit.mono fun i hi => ⟨(f i).exact,hi.lower,hi.upper,hi.mass,hi.charge⟩
  have moves := moves_of_spin h
  have via := (fare z).via_moves m tendsto_id moves
  have spin := fly h (via.gives (fare z) m tendsto_id moves)
  let G : Gate (aggregate fare) :=
    { E := L.cat, Q := m.fare, G := K.send L id f }
  refine ⟨G,⟨spin.lower,spin.upper,spin.mass,spin.charge⟩,?_⟩

  intro v
  let w : L.pre.Obj := ⟨_, ((fare z).admits m tendsto_id moves).bulk _ v.2⟩
  exact ((m.stamp w).of_iso (via.obj v w (fun _ => ⟨Iso.refl _⟩)).some.symm).tendsto_mass

/-- BUP leg: we only need some representative for transmitting risk
and some for placing a home. -/
theorem sample {φ : X.C ⟶ K.cat}
    (fare : ∀ z, K.MatchesNow (fun i => (D i).price z))
    (d : X.Shows (aggregate fare) φ s)
    {R : ∀ i, GateStock (D i)}
    (park : ∀ v ∈ S.home, ∃ w : K.pre.Obj, Nonempty (φ.obj v ≅ K.ob w) ∧
      ∀ᶠ i in U.f, (R i).Parked (w.1 i))
    (ride : ∀ y v p, ∃ w : K.pre.Obj, Nonempty (φ.obj v ≅ K.ob w) ∧
      Tendsto (fun i => (R i).risk y (w.1 i) p) U.f (𝓝 (s * S.risk y v p)))
    (has : ∀ᶠ i in U.f, (R i).Has z b k η) :
    S.Has z b k η := by
  let defaultG (i) : Gate (D i) := { E := (D i).C, Q := (D i).price z, G := 𝟙 _ }
  have defaultInst (i) : Nonempty (Gate (D i)) := ⟨defaultG i⟩
  choose! g act using fun i (hi : (R i).Has z b k η) => hi
  obtain ⟨G,fit,T⟩ := buy fare g (has.mono (fun i hi => (act i hi).1))
  refine ⟨G.pull φ s,fit.pull (d z),?_,?_⟩

  · intro y yh yb v p
    obtain ⟨w,⟨e⟩,t⟩ := ride y v p
    rw [Gate.pull_fee (d z).pos,mul_left_comm k,le_inv_mul_iff₀ (d z).pos,Gate.fee_iso e]
    exact le_of_tendsto_of_tendsto t ((T w).const_mul k) (has.mono fun i hi =>
      (act i hi).2.1 y yh yb _ p)
  · rintro v _ ⟨hv,rfl⟩
    obtain ⟨w,⟨e⟩,p⟩ := park v hv
    rw [Gate.pull_fee (d z).pos,inv_mul_le_iff₀ (d z).pos,mul_left_comm s,
      ← (d I).mass,Gate.fee_iso e]
    exact le_of_tendsto_of_tendsto (T w)
      ((((fare I).stamp w).of_iso e.symm).tendsto_mass.const_mul _)
      ((has.and p).mono (fun i h => h.2.fee (act i h.1).2.2))

end GateStock
end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
