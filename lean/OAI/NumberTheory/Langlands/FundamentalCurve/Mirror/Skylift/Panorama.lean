module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Skylift.Mount
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Pre

/-! Surface snapshots through a skylift. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Spindle Filter Topology
open scoped Ac

set_option autoImplicit false

variable {I : Type} {U : UFrame I}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
variable {D : Ac.{0}} [Abel D] [Tensor D] [Measured D]
variable {h : Hub U C D}
variable {κ : I → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)]

open ED Code Torsion Marker Matrix
open scoped Space

namespace Skylift

variable {X : I → C} {A : D} (s : Skylift h κ X A)
variable {n Λ : Type} (r : ∀ i, κ i → Λ) (T : Shifts Λ n)
variable (c : ∀ i, Glass n Λ (X i))

variable [Space C] [LengthComplete C]
variable [Phases] [Division] [TorsionData]
variable [Fintype n] [DecidableEq n]
variable {r T c}

variable [Fintype Λ] [PhaseLaws] [UnaryLaws] [TorsionLaws] [Random.API]
variable (f : Focus U T s.gr r c)
include f


lemma panorama {L B} (hb : Suitable T L B) :
    ∃ S, Survey.High (s.reels r c) L B S := by
  choose t mass lines using fun i => (f.valid i).aerial.sun hb
  refine ⟨s.piece r t,⟨s.piece_valid r t,?_,?_,?_⟩⟩
  · intro J K _ _ a b h
    exact le_of_tendsto_of_tendsto' (s.cost_pieces r t a) (s.cost_pieces r t b)
      fun i => Tray.growth _ h
  · have force j :
        let p := Pi.single j 1
        ∃ (J : Type) (_ : Fintype J) (a : J → P),
          ∀ i, ∀ x ∈ t i, ∀ b,
            (∀ k, x (along p b (a k)) = 0) → ∀ z, x (along p b z) = 0 := by
      intro p
      let N := (deg B p).toNat + 1
      let e := Infinite.natEmbedding DeckMod
      choose a ha using fun k : Fin N => red_surjective (e k.val)
      have hi : Function.Injective (red ∘ a) := by
        simpa [Function.Injective,ha] using
          (e.injective.comp (Fin.val_injective (n:=N)))
      have hle : deg B p < Fintype.card (Fin N) := by
        rw [Fintype.card_fin]; unfold N; omega
      exact ⟨_,inferInstance,a,fun i x hx b h z => congrFun
        ((f.valid i).aerial.see (f.valid i).wind (hb.pos.2 p (by simp [p])) _ hi hle.le
          (fun _ => hle) _ (lines i _ hx p b) h) z⟩
    obtain ⟨J,_,a,ha⟩ := force 0
    obtain ⟨K,_,b,hb⟩ := force 1
    let m (x y : P) := ![x,y]
    let e (z : J × K) := m (a z.1) (b z.2)
    have reads i : (t i).Reads e := by
      intro x hx h
      have A t y : along (Pi.single 0 1) (m 0 y) t = m t y := by
        funext i; fin_cases i <;> simp [along,m]
      have B t y : along (Pi.single 1 1) (m y 0) t = m y t := by
        funext i; fin_cases i <;> simp [along,m]
      have h' t k : x (m t (b k)) = 0 := by
        rw [←A]
        exact ha i x hx _ (fun j => by rw [A]; exact h (j,k)) _
      funext z
      rw [show z = m (z 0) (z 1) by funext i;fin_cases i <;> rfl, ←B]
      exact hb i x hx _ (fun k => by rw [B]; exact h' _ _) _
    refine ⟨_,inferInstance,e,le_of_tendsto_of_tendsto' ((s.cost_cells r).const_mul _) (s.cost_pieces r t e)
      (fun i => (mass i).trans (reads i |>.rk (Col.copies _ _)).ge)⟩
  · intro l p hp a J _ e y hy
    exact s.reframe r l (fun i x hx => lines i x hx p a) hy

end Skylift

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
