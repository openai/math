module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.FilmTilt
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Pivot.PivotStage

/-!
# Charged recovery through isomorphisms
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

variable {w : Tree} {J : Type} [Fintype J]

variable {D : Ac.{0}} [Abel D] [Measured D] [Tensor D]
namespace Camera.Harbor
variable {a : Camera U Λ H} {Z : D} (p : a.Harbor Z)
variable [U.CI] [LengthComplete D] [Axial S] [EnergyTheory.{0}] [LimAPI.{0,0,0}]

open scoped Matrix.Norms.Elementwise
variable {v : Tree} {c d : Col}

lemma iso
    (e : ∀ i, IsoA (c.eval (w.eval (a.Y i))) (d.eval (v.eval (a.Y i))))
    (f : IsoA (c.eval (w.eval Z)) (d.eval (v.eval Z)))
    (map : (p.pivotAt w c).map (p.pivotAt v d) (fun i => (e i).hom) = f.hom)
    (reg : ∀ i K, a.stake v d i ((e i).sub K) ↔ a.stake w c i K)
    (s : Angle M U w) (t : Angle M U v)
    (along : Test v.channel → Test w.channel)
    (price : ∀ i K, a.stake w c i K → ∀ A,
      a.price t.beam A i ((e i).sub K) = a.price s.beam (along A) i K)
    (pos : ∀ A ∈ tests v.channel, along A ∈ tests w.channel)
    {K} (hk : p.reg w c K) :
    p.reg v d (f.sub K) ∧ ∀ A, (p.film t d).deg (f.sub K) A = (p.film s c).deg K (along A) := by
  classical
  obtain ⟨x,rfl,h⟩ := p.flash hk
  let y : a.cord v d := fun i => (e i).sub (x i)
  have mapq (z : a.cord w c) : p.q (fun i => (e i).sub (z i)) = f.sub (p.q z) := by
    have j := (p.pivotAt w c).cut_push (p.pivotAt v d) (fun i => (e i).hom) z
    rw [map] at j
    exact j
  have b : a.Sound y := fun i => (reg ..).mpr (h.sound i)
  rw [← (show p.q y = _ from mapq x)]
  have val A : Tendsto (fun i => a.price t.beam A i (y i)) U.f
      (𝓝 ((p.film s c).deg (p.q x) (along A))) :=
    (h.price s (along A)).congr (fun i => (price i _ (h.sound i) A).symm)
  obtain ⟨k,l⟩ := p.via_value b t one_interior (val 1)
  suffices l' : (p.film t d).deg (p.q y) 1 ≤ (p.film s c).deg (p.q x) (along 1) by
    have u := p.via_flash b t one_interior (by rw [← l.antisymm l']; exact val 1)
    exact ⟨k,fun A => tendsto_nhds_unique (u.price t A) (val A)⟩
  obtain ⟨z,qz,g⟩ := p.flash k
  obtain ⟨u,hu⟩ : ∃ u : a.cord w c, (fun i => (e i).sub (u i)) = z :=
    ⟨fun i => (e i).sub.symm (z i),funext fun _ => OrderIso.apply_symm_apply ..⟩
  subst z
  have bu : a.Sound u := fun i => (reg ..).mp (g.sound i)
  have qu : p.q u = p.q x := f.sub.injective ((mapq u).symm.trans (qz.trans (mapq x)))
  have cap := p.cap bu (by rw [qu]; exact hk) s (pos _ (interior_subset one_interior))
  rw [qu] at cap
  rw [← qz]
  exact cap.ge (g.price t 1) (Eventually.of_forall fun i => (price _ _ (bu i) 1).le)

end Camera.Harbor

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
