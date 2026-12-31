module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Chard
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SowAsh
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Loss
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-! # Turnip denominator after a trial -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open Supply Aglet Filter
open scoped Ac

variable {I : Type} {s : Station I} {M : Machine I}
  {p : Lamps M} {H : Hedge M} {m : I → Marker}

theorem Small.less_const {X Y : ∀ i, (p i).C} (h : Small s p m X) (c : ℝ)
    (e : ∀ᶠ i in s.U.f, (p i).ν (Y i) ≤ (p i).ν (X i) * c) : Small s p m Y := by
  have l := Tendsto.mul_const c h
  rw [zero_mul] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
    (.of_forall fun i => div_nonneg ((p i).ν_nonneg _) ((s.s i).unit_pos _).le) ?_
  filter_upwards [e] with i f
  erw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right f ((s.s i).unit_pos _).le


namespace Turnip

abbrev electrical (p : Lamps M) : ActiveTest M :=
  fun i _ _ f => (p i).eye.map f = 0

/-- Bare turnip. -/
@[instance_reducible]
def volts (p : Lamps M) (s : Station I) : Turnip M :=
  cash (electrical p) s.U (Vacant s p)

variable {T : Turnip M}

def Saves (p : Lamps M) (H : Hedge M) (T : Turnip M) :=
  ∀ x g, T.Nice H x g → Vacant H.st p g


theorem Sown.coker {a b : Grain M.N} {d : Shoot M a b}
    (h : T.Sown H d) (saves : Saves p H T)
    (adj : H.st.Adjusted) (good : ∀ i, (p i).Good) (grows : H.Grown a)
    (u : Pink H a.ag m) (v : Pink H b.ag m) :
    Small H.st p m (fun i => ((p i).eye.map (d.ash i)).range.quot) := by
  cases h
  rename_i x v₀ d n k e
  obtain ⟨c,l⟩ := grows.bound
  have sm := ((saves _ _ n).kick_mark (u.streak adj) (u.fits v k)).2
  apply sm.less_const c
  filter_upwards [k,e,l] with i k j z
  have eq : d.ash i = (M.bench i).A.wl (a.aux i)
      (put M i (a.w i) (x.w i) (a.w i ∪ x.w i) (v₀ i)) := by
    have d_eq : d.ash i = (sow v₀ a (a.ag+x)).ash i := by unfold Shoot.ash; rw [j]; rfl
    exact d_eq.trans (ash_sow v₀ i (grade_add i k).symm)
  erw [eq,(good i).ν_coker_wl]
  exact mul_le_mul_of_nonneg_left z ((p i).ν_nonneg _)


theorem Trial.small_drive {q : Petition M} {x}
    (t : Trial H q x m) (h : T.Asks H False q)
    (saves : Saves p H T)
    (adj : H.st.Adjusted) (good : ∀ i, (p i).Good) :
    Small H.st p m (fun i => ((p i).eye.map (q.drive x i)).range.quot) := by
  obtain (⟨f,-⟩|⟨-,d⟩) := h.d
  · contradiction
  exact (d.plus t.free_b).coker saves adj good
    (h.c.plus t.toReady t.free_c) (t.pink_c h) (t.pink_b h)

end Turnip
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
