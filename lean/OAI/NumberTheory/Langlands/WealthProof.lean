module

public import OAI.NumberTheory.Langlands.Base.Wealth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Uniform
public import OAI.NumberTheory.Langlands.OCTransport
public import OAI.NumberTheory.Langlands.OC.BaseAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HullAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SepAPI
public import OAI.NumberTheory.Langlands.RibbonAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleRow
import OAI.NumberTheory.Langlands.Base.Good
import OAI.NumberTheory.Langlands.PassRibbon
import OAI.NumberTheory.Langlands.Ribbon.Push
import OAI.NumberTheory.Langlands.Relay
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleFull

/-! # Persistence of arithmetic wealth -/

namespace OAI.NumberTheory.Langlands.Ribbon

open ArithmeticIntersections

public theorem Valid.scaleRows {R : Arith} {I : Ribbon R.B}
    (h : I.Valid) (c : {x : ℝ // 0 < x}) :
    (I.push (R.scaleRowsT c)).Valid where
  neutral e := ((I.bun e).scale_neutral c).mpr (h.neutral e)
  rank e := h.rank e

end OAI.NumberTheory.Langlands.Ribbon

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections Arith

variable {A B : Base} [OC.BaseAPI] [HaveTiltTrick]

lemma pack [B.R.Full] [B.R.Trimmed] (ho : B.Ordinary)
    {D} (h : B.R.SeparatesAbove D) {r : Ribbon B.R.B} (hr : r.Valid) : B.Wealth := by
  refine ⟨inferInstance, inferInstance, ?_, ho, OC.BaseAPI.regular ho, ⟨_, h⟩, _, hr⟩
  obtain ⟨_, ⟨a⟩⟩ := ho
  obtain ⟨_,p⟩ := OC.BaseAPI.many (a.good Classical.ofNonempty)
  exact HaveTiltTrick.ambient _ p

variable [SeparationTransport] [OC.Transport]

lemma pack_strong (h : A.Wealth) {m : A.R.Map B.R} [B.R.Full] [B.R.Trimmed]
    (hm : m.Strong) (hp : A.Preserves B m) : B.Wealth := by
  obtain ⟨_, ⟨a⟩⟩ := h.ordinary
  obtain ⟨_, d⟩ := h.separates
  obtain ⟨_, r⟩ := h.ribbon
  have := h.full
  exact pack ⟨_, a.strong hm hp⟩ (d.along hm) (r.push hm)

public theorem haveWealth_of [ExistsECAPI] [Ribbon.API] (uniform : Sep.UniformAPI) :
    HaveWealth where
  start B h := by
    obtain ⟨_, g⟩ := h.exists_good
    obtain ⟨_, r⟩ := B.exists_ec.choose_spec.ribbon
    exact pack B.ordinary g.separatesAbove r
  strong h _ _ := pack_strong h
  relay h _ _ _ p := by
    obtain ⟨D, v⟩ := uniform
    choose r hr using fun i => (h i).ribbon
    refine pack (p.ordinary (fun i => (h i).ordinary)) (D := D)
      (p.p.separatesAbove fun i => ?_) (p.p.ribbon_valid hr)
    have := (h i).full
    obtain ⟨_, d⟩ := (h i).separates
    obtain ⟨_, ⟨a⟩⟩ := (h i).ordinary
    exact v _ _ d _ _ _ (a.good Classical.ofNonempty)
  scale {A} h c := by
    have := h.full
    have := h.trimmed
    obtain ⟨_, d⟩ := h.separates
    obtain ⟨_, r⟩ := h.ribbon
    have : (A.scale c).R.Full := inferInstanceAs (A.R.scale c).Full
    have : (A.scale c).R.Trimmed := inferInstanceAs (A.R.scale c).Trimmed
    exact pack (h.ordinary.scale r c) (d.scale c) (r.scaleRows c)
  reach {A} h := by
    have := h.full
    have := h.trimmed
    obtain ⟨_, g, m⟩ := exists_ec_of A h.ordinary h.separates.choose_spec
    exact ⟨_, g.valid, m⟩

end OAI.NumberTheory.Langlands.Base
