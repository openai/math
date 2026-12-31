module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Square.Sleeve
public import OAI.NumberTheory.Langlands.LatticeModifications.TagsStandard

/-!
# Wrapping a square around actual lattices

Any two trajectories with the same endpoints enclose a square.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Square

open _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} {E : Type} [Fact p.Prime]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K

variable {x y : Step n E} {γ α : Tag p K}
  {X Y Z Y' : Coset n E (WittVector p (unitBall K)) (Witt.Frame p K)}

local notation "G" => Gauge.map (algebraMap A R)

structure Wraps (d : Square n E A) (x y : Step n E) (γ α : Tag p K)
    (X Y Z Y' : Coset n E A R) : Prop where
  valid : d.Valid x y γ.α α.α
  positions : ∃ f, Coset.mk A f = X ∧ Coset.mk A (f * x.diag γ.z) = Y ∧
    Coset.mk A (f * x.diag γ.z * G d.g * y.diag α.z) = Z ∧
    Coset.mk A (f * G d.a * y.diag α.z) = Y'

variable {d : Square n E (WittVector p (unitBall K))}

structure WrapFrames (d : Square n E A) (x y : Step n E) (γ α : Tag p K)
    (X Y Z Y' : Coset n E A R) (f g u v : Gauge n E R) : Prop where
  sleeve : d.Sleeve x y γ.z α.z f g u v
  fsrc : Coset.mk A f = X
  fdst : Coset.mk A (f * x.diag γ.z) = Y
  gsrc : Coset.mk A g = Y
  gdst : Coset.mk A (g * y.diag α.z) = Z
  usrc : Coset.mk A u = X
  udst : Coset.mk A (u * y.diag α.z) = Y'
  vsrc : Coset.mk A v = Y'
  vdst : Coset.mk A (v * x.diag γ.z) = Z

lemma WrapFrames.swap {f g u v} (h : d.WrapFrames x y γ α X Y Z Y' f g u v) :
    d.swap.WrapFrames y x α γ X Y' Z Y u v f g :=
  ⟨h.sleeve.swap,h.usrc,h.udst,h.vsrc,h.vdst,h.fsrc,h.fdst,h.gsrc,h.gdst⟩

lemma WrapFrames.wraps {f g u v} (h : d.WrapFrames x y γ α X Y Z Y' f g u v) :
    d.Wraps x y γ α X Y Z Y' :=
  ⟨h.sleeve.valid Frame.algebraMap_injective rfl rfl,
    _, h.fsrc, h.fdst, by rw [h.sleeve.g, h.gdst], by rw [h.sleeve.a, h.udst]⟩

lemma Wraps.frames (h : d.Wraps x y γ α X Y Z Y') :
    ∃ f g u v, d.WrapFrames x y γ α X Y Z Y' f g u v := by
  obtain ⟨f,rfl,rfl,rfl,rfl⟩ := h.positions
  have hs := h.valid.sleeve (γ := γ.z) (α := α.z) rfl rfl (f := f) rfl rfl rfl
  exact ⟨_,_,_,_, hs, rfl,rfl, Coset.mk_mul_map .., rfl,
    Coset.mk_mul_map .., rfl, Coset.mk_mul_map .., Coset.mk_eq_mk.mpr ⟨_,hs.c⟩⟩

lemma Wraps.swap (h : d.Wraps x y γ α X Y Z Y') :
    d.swap.Wraps y x α γ X Y' Z Y :=
  let ⟨_,_,_,_,h'⟩ := h.frames
  h'.swap.wraps

lemma exists_wraps
    (h₁ : x.Modifies γ.z X Y) (h₂ : y.Modifies α.z Y Z)
    (h₃ : y.Modifies α.z X Y') (h₄ : x.Modifies γ.z Y' Z) :
    ∃ d : Square n E A, d.Wraps x y γ α X Y Z Y' := by
  obtain ⟨f,hf,hf'⟩ := h₁
  obtain ⟨g,hg,hg'⟩ := h₂
  obtain ⟨u,hu,hu'⟩ := h₃
  obtain ⟨v,hv,hv'⟩ := h₄
  obtain ⟨d,hd⟩ := exists_sleeve (hf'.trans hg.symm) (hf.trans hu.symm)
    (hu'.trans hv.symm) (hv'.trans hg'.symm)
  exact ⟨_,WrapFrames.wraps ⟨hd,hf,hf',hg,hg',hu,hu',hv,hv'⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Square
