module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.OrdinaryListing
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.ReadTriangle

/-!
# Ordinary score model
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type} [Fintype I]
variable {L : Type} [Lattice L] [Ranked L] [Window L] {o : L}
  {A : Label D I → Clip L} {z : Vec I} {E : Edges D I} {F : Family D}

/-- A model at one price vector. -/
structure Market (F : Family D) (z : Vec I) (E : Edges D I) : Prop extends Credible z E where
  continuous (p) (hp : Fits z p) : Continuous (value z E p)
  call (l : List (Label D I)) (hl : ∀ p ∈ l, Fits z p) (c : ℝ) :
    F.quote z l c = E.mean.expect (fun x => max (c - (l.map (value z E)).sum x) 0)

omit [Fintype I] in
theorem Reads.law {C : Chart o E.mean} (r : ∀ p, Fits z p → Reads C (A p) (value z E p))
    (l : List (Label D I)) (h : ∀ p ∈ l, Fits z p) :
    Reads C (l.map A).prod (l.map (value z E)).sum := by
  induction l with
  | nil => exact one
  | cons p l ih =>
    simp only [List.forall_mem_cons] at h
    simpa using (r _ h.1).mul (ih h.2)

/-- A fixed cofinal net. -/
def Vec.ultra (I : Type) : Ultrafilter (Vec I) := Ultrafilter.of atTop

omit [Fintype I] in
theorem wide : Tendsto (fun x : Vec I => x) (Vec.ultra I) atTop :=
  tendsto_id'.mpr (Ultrafilter.of_le _)

theorem Family.market (F : Family D) (z : Vec I) : ∃ E, Market F z E := by
  have v := F.listing _ z _ wide
  obtain ⟨E,g,d⟩ := render v.toValid z (fun _ => v.calibrated) (fun _ => v.self)
  refine ⟨E,g,d.continuous,fun l h c => ?_⟩
  obtain ⟨_,r⟩ := d
  exact (v.pay l c).symm.trans ((Reads.law r l h).pay c)

namespace Market

variable (m : Market F z E)
include m

/-- Rebuild the simultaneous reading system wherever the quote formula applies. -/
theorem displays_of (comm : ∀ p q, Commute (A p) (A q))
    (stat : ∀ p, (A p).Stationary)
    (h : ∀ l, (∀ p ∈ l, Fits z p) → ∀ c, (l.map A).prod.pay o c = F.quote z l c) :
    Displays o A z E := by
  have r : Recorded o (fun p : Test D z => A p) E.mean (fun p => value z E p) := by
    refine ⟨fun p => m.continuous _ p.property, fun l c => ?_⟩
    have k : ∀ p ∈ l.map Subtype.val, Fits z p := by
      intro _ hp; obtain ⟨p,-,rfl⟩ := List.mem_map.mp hp; exact p.property
    simpa [Function.comp_def] using (h _ k c).trans (m.call _ k c)
  obtain ⟨C,b⟩ := r.chart E.full (fun _ => stat _) (fun _ _ => comm _ _)
  exact ⟨C,fun p hp => b ⟨p,hp⟩⟩

theorem displays (v : Listing F z o A) : Displays o A z E :=
  m.displays_of v.commute v.stationary (fun l _ => v.pay l)

theorem good : E.Good z :=
  let v := F.listing _ z _ wide
  (m.displays v).good v.toValid m.toCredible

theorem mean {p : Label D I} (hp : Fits z p) (d : p.i ≠ p.j) :
    E.mean.expect (value z E p) = avg z p :=
  let v := F.listing _ z _ wide
  let ⟨_,r⟩ := m.displays v
  (r _ hp).mean (v.edge d hp)

theorem probe_avg (p : Probe D z) :
    E.mean.expect (E.read p) = avgTest (z p.i) (z p.j) p.f := by
  rw [← read_tag]
  exact m.mean (fit_tag p) p.distinct

theorem canonical : Canonical F z E where
  localOn := m.toCredible.zone_local
  integrable _ := m.toCredible.integrable
  continuous := m.continuous
  integrable_window w l c := by
    let o := F.cost w z
    have a := ((F.acts w l).img (roll c o) o).int o
    simp only [Family.acts,Ground.cut_img,Flag.cut_roll,gap_sup_left le_rfl] at a
    exact a
  call l h c := by
    have s (x) : (l.map (value z E)).sum x = (l.map (fun p => value z E p x)).sum := by
      clear h; induction l <;> simp_all
    simp_rw [← s]
    rw [← m.call l h]
    refine (F.tendsto_pay z l c).congr (fun w => ?_)
    rw [← F.vol_eq w,eq_div_iff (F.field w).pos.ne']
    exact (F.field w).pay_mul _ _ _

end Market

/-- Experiments given by the model at all positive prices. -/
def Broker (F : Family D) (E : Experiments D) : Prop :=
  ∀ ⦃I : Type⦄ [Fintype I] (z : Vec I), Market F z (E.atPrice z)

theorem Family.broker (F : Family D) : ∃ E, Broker F E := by
  classical
  choose e m using fun {I : Type} [Fintype I] => (F.market (I := I))
  refine ⟨⟨fun {I} _ z => @e I (.ofFinite _) (if h : ∀ i, 0 < z i then ⟨z,h⟩ else 1)⟩,?_⟩
  intro I a z; dsimp; rw [dite_eq_left z.pos,Subsingleton.elim (Fintype.ofFinite I) a]
  exact m z

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
