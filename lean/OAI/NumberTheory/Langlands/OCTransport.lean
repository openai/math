module

public import OAI.NumberTheory.Langlands.OC.Persistent
public import OAI.NumberTheory.Langlands.OC.Scale.Rescale
public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.Ribbon.Arith

/-!
# Persistence with designations (interface)

For Paper 1, ordinary realizations after positive degree scaling
(`amb:scaling`), passage to a strong extension, arithmetic ultralimit
(`amb:persistence`) and ultrafilter pushforward.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC


open ArithmeticIntersections

class Transport : Prop where
  rescale {s : Scale} {B : Base} {I : Ribbon B.R.B} (r : Realization s B)
      (hI : I.Valid) (c : {x : ℝ // 0 < x}) :
    Nonempty (Realization (s.rescale c) (B.scale c))
  strong {s : Scale} {A B : Base} (r : Realization s A) {m : Arith.Map A.R B.R}
      (hm : m.Strong) (h : A.Preserves B m) :
    Nonempty (Realization s B)
  relay {I : Type} {U : UFrame I} [U.CI] {A : I → Base} {B : Base}
      (p : Base.Relay U A B) {s : I → Scale} (r : ∀ i, Realization (s i) (A i)) :
    Nonempty (Realization (Scale.sigma U s) B)
  restrict {s : Scale} {B : Base} (r : Realization s B)
      (t : Scale) (e : s.ι → t.ι) (hU : Tendsto e s.U t.U)
      (hD : ∀ᶠ i in s.U, t.D (e i) = s.D i) :
    Nonempty (Realization t B)

namespace Realization

export Transport (rescale strong restrict)

end Realization

end OAI.NumberTheory.Langlands.OC

namespace OAI.NumberTheory.Langlands.Base

open OC ArithmeticIntersections

variable [OC.Transport]

theorem Ordinary.scale {B : Base} {I : Ribbon B.R.B} (h : B.Ordinary)
    (hI : I.Valid) (c : {x : ℝ // 0 < x}) : (B.scale c).Ordinary := by
  obtain ⟨_,⟨r⟩⟩ := h
  exact ⟨_, OC.Transport.rescale r hI c⟩

theorem Ordinary.push {A : Base} (h : A.Ordinary) {S : Arith}
    {m : Arith.Map A.R S} (hm : m.Strong) : (A.push m).Ordinary := by
  obtain ⟨_,⟨r⟩⟩ := h
  exact ⟨_, OC.Transport.strong r hm (A.preserves_push m)⟩

theorem Relay.ordinary {I : Type} {U : UFrame I} [U.CI] {A : I → Base} {B : Base}
    (p : Relay U A B) (h : ∀ i, (A i).Ordinary) : B.Ordinary := by
  choose s hs using h
  exact ⟨_, OC.Transport.relay p (s := s) (fun i ↦ Classical.choice (hs i))⟩

end OAI.NumberTheory.Langlands.Base
