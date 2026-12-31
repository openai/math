module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Venue.Medium.Packet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FiniteTestAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FiniteTest.TestDecode

/-!
# Recovering an optimizer by test decoding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

variable {S : WireSys B.R.N}

namespace Venue

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {r : ℝ} {t : Tape B.P r} {v : t.Valid} {w : ℝ}
  {e : Venue S} {s : Sample e.base.P G} {l : t.Label G}

namespace Medium

open FiniteTest

variable (H : e.Medium v s l)
include H

theorem exists_test (hw : 0 ≤ w) (p : S.pred X) (f : Profile G) (z : TimeGroup G) :
    ∃ q, e.model.pair X (tapeWire v hw) q =
      (e.lifted l).source.test s w (e.F.bundle X) (e.model.cut p) f z := by
  obtain ⟨a,ha⟩ := H.stable p z
  obtain ⟨b,hb⟩ := H.kernel hw (f.right z)
  exact ⟨_,(e.model.pair_boxPlus a b).trans (congrArg₂ Sb.boxPlus ha hb)⟩

private theorem placement (hw : 0 ≤ w)
    (p : Placement G (e.model.bundle X))
    (hp : ∀ i ∈ p.trial, i.target ∈ Set.range (e.model.cut (X := X))) :
    ∃ q, e.model.pair X (tapeWire v hw) q =
      p.cut (e.lifted l).source s w := by
  induction p with
  | nil => exact ⟨⊤,map_top _⟩
  | cons i p ih =>
    simp only [Placement.trial_cons,List.forall_mem_cons] at hp
    obtain ⟨x,hx⟩ := hp.1
    obtain ⟨q,hq⟩ := ih hp.2
    obtain ⟨r,hr⟩ := H.exists_test hw x i.f i.z
    refine ⟨r ⊓ q, ?_⟩
    rw [map_inf,hq,hr,hx]
    rfl

variable [T2Space G] [SecondCountableTopology G] [KernelAPI] [e.R.Ambient]
  [OptimizationAPI] [FiniteTestAPI] [S.Attained]

theorem exists_cut_hn_gt {L : CutTilt (e.model.bundle X).Cut}
    (hL : L.Uses (Set.range (e.model.cut (X := X)))) (hw : 0 < w) :
    ∃ q, e.model.cut q = ((e.model.bundle X).degree + L.charges).hn.gt (-w) := by
  have hn := H.neutral X
  have hl : L.Uses (s.Core _) := by
    intro i hi
    obtain ⟨q,hq⟩ := hL i hi
    rw [← hq]
    exact H.core q
  refine H.attain_packet _ (fun ε hε => ?_)
  have good := H.good
  obtain ⟨f,hf,hle,p,hp,h⟩ :=
    decode good hn hw hl (good.optimizerLaws.core_hn_gt hn hl _) hε
  obtain ⟨q,hq⟩ := H.placement hw.le p (hp.uses _ hL)
  obtain ⟨b,hb⟩ := H.kernel hw.le f
  refine ⟨w,hw.le,f,hf,hle,q ⊔ (S.ten.cyl (tapeWire v hw.le) (⊥ : S.pred X) ⊔
    S.ten.lcyl X b), ?_⟩
  rw [map_sup,hq,e.model.pair_boxPlus,show e.model.cut b = _ from hb,
    show e.model.cut (⊥ : S.pred X) = ⊥ from e.emb.app_bot]
  exact h

end Medium
end Venue
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
