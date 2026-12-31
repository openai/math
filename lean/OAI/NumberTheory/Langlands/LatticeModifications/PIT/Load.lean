module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FeeKit
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Air
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FusingTender
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Annual mixer budgets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac Topology

variable {I : Type} {J : I → Type} {M : Machine I}
  {s : Station I} {p : Lamps M}

abbrev stampUnits (s : Station I) (m : ∀ i, J i → Marker) (i) (j : J i) :=
  (s.s i).unit (m i j)

/-- Cost inputs for estimates. -/
abbrev charges (s : Station I) (p : Lamps M) (m : ∀ i, J i → Marker)
    (X : ∀ i, J i → (p i).C) (i) (j : J i) :=
  (p i).ν (X i j) / stampUnits s m i j

abbrev powerLine (h : ∀ i, (p i).Full) (i) :=
  (h i).runs.some

section
variable [∀ i, Fintype (J i)]

def LoadBound (s : Station I) (m : ∀ i, J i → Marker)
    (E : ∀ i, J i → M.N i) :=
  ∃ c, ∀ᶠ i in s.U.f, loadMass s m E i ≤ c

abbrev annualMix (w : ∀ i, (p i).eye.Power) (E : ∀ i, J i → M.N i) (i) :=
  (Lamp.mixer (w i) (E i)).fuse

namespace LoadBound

variable {m : ∀ i, J i → Marker} {E : ∀ i, J i → M.N i}
  (h : LoadBound s m E) (hp : ∀ i, (p i).Full)
include h hp

theorem balanced (w : ∀ i, (p i).eye.Power) :
    Balanced (air s p) (stampUnits s m) (loadMass s m E) (annualMix w E) where
  loose := h
  law i := by
    have pos (j) : 0 < stampUnits s m i j := Scale.unit_pos ..
    refine ⟨_, fun j => mul_nonneg (Bench.rank_nonneg ..) (pos j).le, rfl, ?_⟩
    intro X
    change (p i).ν ((Lamp.mixer (w i) (E i)).fuse.obj X) / 1 = _
    rw [div_one, (hp i).mix_ν]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm ((M.bench i).rank _) _, ← mul_assoc, div_mul_cancel₀ _ (pos j).ne']
    rfl

variable (X : ∀ i, J i → (p i).C) (x : ∀ i, (p i).C)
  (e : ∀ᶠ i in s.U.f, Nonempty (IsoA ((annualMix (powerLine hp) E i).obj (X i)) (x i)))

include e

theorem tender :
    Tender s.U (loadMass s m E) (charges s p m X) (fun i => (p i).ν (x i)) :=
  (h.balanced hp _).tender_haze X x e

theorem thin (k : Lightly s p m X) : Thin s p x :=
  (h.tender hp X x e).minute (fun i => (p i).film.nonneg _) k

end LoadBound

end

/-- Entry neutrality criterion via Budget. -/
theorem sails (s : Station I) (hp : ∀ i, (p i).Full) : Sails s p := by
  intro J _ A B m E a b f cell hb diag hk hc
  replace hb : LoadBound s m E := hb
  refine ⟨hb.thin hp _ _ ?_ hk, hb.thin hp _ _ ?_ hc⟩
  · filter_upwards [diag] with i ⟨_,_,d⟩
    exact (d.arrow (powerLine hp i)).ker.obj_iso
  · filter_upwards [diag] with i ⟨_,_,d⟩
    exact (d.arrow (powerLine hp i)).range.quot_iso

variable {a : Batch M.N} {x : Qty} {m : Stamping a}

abbrev Batch.termAux (a : Batch M.N) (i) (j) := ((a i).term j).aux

abbrev Batch.centers (a : Batch M.N) (p : Lamps M) (i) (j) :=
  (p i).eval (M.V i (a.words i j))

def Batch.Aligned (a : Batch M.N) (i) :=
  ∀ j, deg (a.words i j) = ((a i).term j).g

theorem Shoal.aligned (h : Shoal s x a) : ∀ᶠ i in s.U.f, a.Aligned i := by
  obtain ⟨_,_,e⟩ := h.width
  exact e.mono fun i hi j => (hi j).1

theorem Floats.loadBound (h : Floats s x m) : LoadBound s m a.termAux :=
  h.bound

theorem Floats.tender (h : Floats s x m) (hp : ∀ i, (p i).Full) :
    Tender s.U (Stamping.mass s m) (charges s p m (a.centers p))
      (fun i => (p i).ν (glow p a i)) := by
  apply h.loadBound.tender hp
  filter_upwards [h.aligned] with i e
  exact ⟨((Dial.basic e).seam (powerLine hp i)).iso⟩

theorem Margined.limited [∀ i, Finite (J i)]
    (h : Margined s p) {A : ∀ i, J i → Tokens} {m : ∀ i, J i → Marker} (k : Roll s x A m) :
    Limited s.U (charges s p m (fun i j => (p i).eval (M.V i (A i j)))) := by
  refine Limited.select (fun i j => (A i j,m i j))
    (fun i z => (p i).ν ((p i).eval (M.V i z.1)) / (s.s i).unit z.2) ?_ (fun _ => inferInstance)
  intro c e
  obtain ⟨mark,sp⟩ := k (fun i => (c i).1) (fun i => (c i).2) e
  exact h _ _ _ mark sp

theorem Margined.loaded (h : Margined s p) (g : s.Adjusted)
    (hp : ∀ i, (p i).Full) : Loaded s p where
  bounded sw := by
    obtain ⟨_,f⟩ := sw.floats
    exact (f.tender hp).limited (h.limited (f.roll g))
  dust f t :=
    (f.tender hp).dust (fun i => (p i).film.nonneg _) (h.limited (f.roll g)) t

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
