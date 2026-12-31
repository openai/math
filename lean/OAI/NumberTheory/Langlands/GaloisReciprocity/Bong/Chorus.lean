module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bong.Packet
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bong.Peak
public import OAI.NumberTheory.Langlands.PNT.Ideals
public import OAI.NumberTheory.Langlands.GaloisReciprocity.LiftAPI
public import OAI.NumberTheory.Langlands.GeomAPI
import OAI.NumberTheory.Langlands.FRep.WeightsInd
import OAI.NumberTheory.Langlands.PlacesRational

/-! # Near-identity using just forward and motion moments -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bong

open _root_.NumberField Filter

open PNT GlobalLanglandsGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  [PeriodRings] [IndGeomAPI] [IndFrobAPI] [LiftAPI K] [WeakBase K]

private lemma detects (e : ClosureHom ℚ ℚ)
    {p : ℕ} [Fact p.Prime] {A : Packet p} (h : A.Ok) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : Param (KF K e), ∀ᶠ v in cofinite,
      Q.dim - (Q.char (gFrob K e v).2).re < min (δ^2/2) 1 → A.Near δ v.p := by
  have hg : A.total.Geometric := h.1.galInd _
  have hw : A.total.HasWeight A.ι 0 := h.2.1.galInd h.1.finitelyRamified _
  have m := WeakBase.rat K e hg hw
  let P := aut K e A.ι A.total
  let Q := P.comp (ContinuousMonoidHom.inr ..)
  refine ⟨Q, ?_⟩
  filter_upwards [m.satake.trace_arithmetic, h.near A hδ] with v hv hv'
  have e₁ : P.char (aFrob K e v) = Q.char (aFrob K e v).2 :=
    m.timeTrivial_zero hw _ _
  have e₂ : P.char (aFrob K e v) = A.ι (A.total.aFrobTrace v) := hv
  have hd : A.total.dim = Q.dim := m.satake.dim.symm.trans (P.dim_comp _).symm
  rw [← e₂, e₁, hd] at hv'
  simpa [gFrob, Q.unitary_of_compact.char_inv] using hv'


theorem chorus (e : ClosureHom ℚ ℚ)
    (m : Moments (ideals ℚ) (fun v => (gFrob K e v).2)) :
    NearIdentity := by
  classical
  intro p _ I _ A h δ hδ ε hε
  let := Fintype.ofFinite I
  let g := fun v => (gFrob K e v).2
  choose Q hQ using fun i => detects (K := K) e (h i) hδ
  let P := ∑ i, Q i
  let η := min (δ^2/2) 1
  have hη : 0 < η := by dsimp [η]; positivity
  have hg : ∀ᶠ v in cofinite, P.dim - (P.char (g v)).re < η → ∀ i, (A i).Near δ v.p := by
    filter_upwards [eventually_all.mpr hQ] with v hv hv' i
    apply hv i
    calc
      _ ≤ ∑ j, ((Q j).dim - ((Q j).char (g v)).re) := by
        exact Finset.single_le_sum
          (f := fun j => (Q j).dim - ((Q j).char (g v)).re)
          (fun j _ => sub_nonneg.mpr <| (Complex.re_le_norm _).trans
            ((Q j).unitary_of_compact.norm_char_le _))
          (Finset.mem_univ i)
      _ < η := by simpa [P, Complex.re_sum, Finset.sum_sub_distrib] using hv'
  obtain ⟨c,hc,hits⟩ := m.hits P hη hg hε
  refine ⟨c,hc,?_⟩
  filter_upwards [hits] with t ht
  obtain ⟨T,hcard,hT⟩ := ht
  refine ⟨T.map FinPlace.ratEquiv.toEmbedding, by simpa, ?_⟩
  intro q hq
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hq
  simpa [Size.L] using hT v hv


end OAI.NumberTheory.Langlands.GaloisReciprocity.Bong

