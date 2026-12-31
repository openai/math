module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip.Slide
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.SlideSquare
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Joints

/-!
# Joining matrix data locally
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip

open Exchange Slip

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [IsAlgClosed K]
  {A B D : Slip K}
  {p : ℕ} [Fact p.Prime] [CharP K p] {n : ℕ} {E : Type}
  {P : Profile n E} (π : Equiv.Perm E) (t : P.Tip)
  (c : P.Panel → Tag p K) (d : t.dst.Panel → Tag p K)
  {L : ℝ}
variable {π t c d}

lemma Slidable.locally_join (r : t.Slidable c d L) (sol : LocalSolve)
    (x : (A.tags π c).Framed) :
    A.Locally fun B f => ∃ y,
      t.Joins (B.tags π c).tag (x.map (along π c f)).data y := by
  cases h : t.info with
  | none => exact .self (joins_none h _ _)
  | some a =>
    obtain ⟨T,g,-⟩ := r.cross a h
    refine ((show Slitted _ _ from ⟨_,g⟩).local_square sol a.rx a.ry
      (x.data.before (.inl (t.snd h)))).mono ?_
    rintro B f ⟨z,e,k⟩
    exact (joins_some (tag := (B.tags π c).tag) h
      (x.map (along π c f)).data z k e).imp fun _ => And.left

/-- Lift a local exchange to a global one along pointwise graph. -/
lemma Slidable.arcs_of_join (r : t.Slidable c d L) (sol : LocalSolve)
    (w : ∀ {B : Slip K} {x : (B.tags π c).Framed} {y},
      t.Joins (B.tags π c).tag x.data y →
      ∃ z : (B.tags π d).Framed, t.Tied x.string z.string)
    (unique : ∀ x : (Tags.ofTag P π c).String,
      ∃! y : (Tags.ofTag t.dst π d).String, t.Tied x y)
    {v : A.pt → (Tags.ofTag P π c).String} {u : A.pt → (Tags.ofTag t.dst π d).String}
    (h : ∀ z, t.Tied (v z) (u z)) (hv : A.IsArc π c v) :
    A.IsArc π d u := by
  refine hv.bind ?_
  rintro B f ⟨x,hx⟩
  refine (r.locally_join sol x).mono ?_
  rintro D g ⟨y,hy⟩
  obtain ⟨z,hz⟩ := w hy
  refine ⟨z,fun pt => (unique _).unique ?_ (h _)⟩
  rw [← AlgHom.comp_assoc,← hx, sample_along, Tags.String.map_comp,← Tags.Framed.map_string]
  exact ⟨fun j k => congrArg (sample π c pt).coset (hz.lat _ k),
    funext fun i => congrArg (sample π c pt).coset (congrFun hz.aux i)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip
