module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.SoundBook
public import OAI.NumberTheory.Langlands.FundamentalCurve.WindowFlat
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.VerticalBook
import OAI.NumberTheory.Langlands.FundamentalCurve.Ledger.Page.PageKey
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics

/-!
# A flat merge from lower bounded data

One "rung" of a strong flat-approximation theorem.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal

namespace Atlas
variable {A : T.Atlas} [A.Valid] {w u : NNReal}
open Ledger WireSys


/-- Lower bounded inputs and a profile give a rung. -/
structure Rung (T : Tower B) (y : J) (H : Subgroup T.K) where
  q : Nat.Primes
  f : Profile T.K
  u : NNReal
  k : ℝ
  pos : 0 < f.mass
  hu : f.mass ≤ u
  hk : f.mass ≤ u + k
  invariant (h) : h ∈ H → f.right (1,h) = f
  smooth {X : _} : (T.prod J).pred X → (T.prod J).pred X
  lower {X : _} (x : (T.prod J).pred X) : T.SlopeLower y (smooth x) k
  mono {X : _} : Monotone (smooth (X := X))
  passive {X : _} {v} (hv : v y = 1) (x : (T.prod J).pred X) :
    T.act v (smooth x) = smooth (T.act v x)

namespace Rung

variable {H : Subgroup T.K} (l : Rung T y H) (A : T.Atlas) [A.Valid]

@[instance_reducible]
def width : NNReal := ⟨l.f.mass,l.pos.le⟩

theorem fit : l.f.mass ≤ l.width := le_rfl

abbrev Q := (A.ledger y).T l.width

abbrev rad := (A.ledger y).rad l.q l.width l.u

abbrev K := A.kernel y l.u.property l.f

abbrev left (x : (T.prod J).pred X) := (A.ledger y).sections l.u (l.smooth x)

theorem split : ∃ g, l.rad A ≫ₐ g = aid (l.Q A) := by
  obtain ⟨g,h⟩ := A.tapeValid.radT_split (show l.q ∈ _ from by rw [A.uses]; trivial)
    l.width.property l.hu
  exact ⟨g,h⟩

variable [ActiveWindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]


theorem mass_eq : (T.prod J).mass (l.Q A) = A.tape.mult * l.f.mass :=
  (A.ledgerOK y).mass l.width

theorem mass_pos : 0 < (T.prod J).mass (l.Q A) := by
  rw [mass_eq]; exact mul_pos A.tapeValid.mult_pos l.pos

theorem invariance {h} (hh : h ∈ H) : T.actAt y (1,h) (l.K A) = l.K A := by
  rw [K,A.actAt_kernel,l.invariant _ hh]

theorem K_mem : (T.axis y).range.mem (l.K A) :=
  ⟨_,(A.kernel_axis ..).symm⟩

theorem left_mem (x : (T.prod J).pred X) : (T.const y).mem (l.left A x) :=
  (A.ledgerOK y).sections_mem _ _

theorem left_mono : Monotone (l.left A (X := X)) :=
  ((A.ledgerOK y).mono _).comp l.mono

omit [SecondCountableTopology T.K] in
theorem left_passive {v} (hv : v y = 1) (x : (T.prod J).pred X) :
    T.act v (l.left A x) = l.left A (T.act v x) := by
  change T.act _ (A.sections ..) = _
  rw [← A.sections_act hv,l.passive hv]
  rfl

@[instance_reducible]
def merge (x : (T.prod J).pred X) :
    Merge (T.const y) (T.axis y).range (X ⊗ₒ l.Q A) :=
  ⟨_, X ◁ₐ l.rad A, l.left A x, (T.prod J).ten.lcyl X (l.K A),
   l.left_mem A x, (T.axis y).range.lcyl X (l.K_mem A)⟩

theorem K_eq : l.K A = (A.page y y l.f).K l.u :=
  ((A.vertical_book y).kernel _ _).symm

theorem K0 : (A.page y y l.f).K l.width = ⊥ := by
  symm; apply eq_of_le_of_rk_ge bot_le
  rw [((A.vertical_book y).holds l.f).rk_K l.fit,(T.prod J).rk_bot]
  rw [show (l.width : ℝ) = l.f.mass from rfl, sub_self,mul_zero]

theorem body (x : (T.prod J).pred X) :
    (l.merge A x).left ⊔ (l.merge A x).right = (A.page y y l.f).jet l.u (l.smooth x) := by
  change l.left A x ⊔ (T.prod J).ten.lcyl X (l.K A) = _
  rw [l.K_eq]
  exact (((A.vertical_book y).holds _).generated_eq l.hu (l.lower x) l.hk).symm

theorem out (x : (T.prod J).pred X) :
    (l.merge A x).out = (A.page y y l.f).jet l.width (l.smooth x) := by
  rw [Merge.out,l.body]
  exact (A.vertical_book y).travels l.f l.q l.fit l.hu (l.smooth x)

theorem flat {P : RawPP B.R.N}
    {σ : ∀ {X}, (T.prod J).pred X → P.pred X}
    (h : SoundBook (A.page y y) σ) (x : (T.prod J).pred X) :
    (l.merge A x).Flat σ := by
  have k : σ (l.merge A x).left ⊔ σ (l.merge A x).right =
      σ ((A.page y y l.f).jet l.u (l.smooth x)) := by
    change σ (l.left A x) ⊔ σ ((T.prod J).ten.lcyl X (l.K A)) = _
    rw [l.K_eq]
    exact (h.renders l.f l.hu (l.lower x) l.hk).symm
  refine ⟨by rw [l.body,k], ?_⟩
  rw [l.out,k]
  exact (h.travels l.f l.q l.fit l.hu (l.smooth x)).symm

theorem compl {P : RankPP B.R.N ℝ} (σ : Obs (T.prod J).toRankPP P)
    (h : SoundBook (A.page y y) σ.sp) :
    IsCompl (P.map (l.rad A) ⊤) (σ.sp (l.K A)) := by
  rw [l.K_eq]
  have k := (A.vertical_book y).holds l.f
  have t := h.travels l.f l.q
  constructor
  · rw [disjoint_iff, ← P.map_pre]
    rw [rad, t.pre_K k l.fit l.hu,l.K0,σ.sp_bot,P.map_bot]
  · rw [codisjoint_iff, sup_comm]
    exact t.fills_K k l.fit l.hu

end Rung
end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
