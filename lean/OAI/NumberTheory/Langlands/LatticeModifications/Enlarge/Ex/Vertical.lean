module
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex.Payment
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Crop
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Crew
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Passport
import OAI.NumberTheory.Langlands.PaymentPayout
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Restriction via compatible vertical readings

Alternative to horizontal-payment criterion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex
open CategoryTheory DG Lab Filter Topology

variable {ι : Type} {L : Lab ι} {G : Graph} {A : Scene L} {c : Seal.Mode}
  {m : Mail (A.sec c)} {x : G.Rep m.room.C.Obj}
  {e : G.Map A.seed}
  {I : Type} {U : UFrame I} {W : I → Venue L}
  {f : (A.sec c).C ⟶ (Venue.mix U W).C}
  {g : m.room.C ⟶ (Venue.mix U W).C}
  {r s : ℝ}
  {μ : ∀ i, (W i).C.Obj → ℂ} {q : (A.sec c).C.Obj → ℂ}

/-- Pullback by vertical readings (use every representative). -/
def Reads (g : m.room.C ⟶ (Venue.mix U W).C) (s : ℝ)
    (μ : ∀ i, (W i).C.Obj → ℂ) (b : m.room.C.Obj → ℂ) : Prop :=
  ∀ (X : m.room.C.Obj) (l : (Catalog.family U W).bup.pre.Obj),
    ((Catalog.family U W).bup.ob l ≅ g.h.obj X) →
    Tendsto (fun i => s⁻¹ • μ i (l.1 i)) U.f (𝓝 (b X))

variable [SealLaw] [BookLaw]

theorem viaVertical (a : A.Ready) (d : A.Dense c e)
    (h : Retains m ((A.gen c).pre e) x)
    -- Domestic vertical measurement
    (v : (A.sec c).Staffed)
    (w : Venue.Crew U W)
    (pass : (A.sec c).Passport (Venue.mix U W) (.id _) r f)
    (priced : ∃ ν : (Venue.mix U W).C.Obj → ℂ,
      IsCharge (C := (Venue.mix U W).C.triCat) ν ∧
      (∀ l : (Catalog.family U W).bup.pre.Obj,
        Tendsto (fun i => μ i (l.1 i)) U.f (𝓝 (ν ((Catalog.family U W).bup.ob l)))) ∧
      (∀ X, r⁻¹ • ν (f.h.obj X) = q X))
    -- Applicant specialization arrow
    (showing : BP.Shows g s)
    (compat : Nonempty (x.post g.h ≅ ((A.gen c).pre e).post f.h)) :
    m.send ≫ g = f ∧
    (∀ X, ∃ l, Nonempty ((Catalog.family U W).bup.ob l ≅ g.h.obj X)) ∧
    ∃ b, Reads g s μ b ∧
      IsCharge (C := m.room.C.triCat) b ∧
      m.restrict b = q ∧
      ∀ b', Reads g s μ b' → b = b' := by
  have eqShow : BP.Shows (m.send ≫ g) (1 * s) :=
    fun _ hz => (h.shows hz).trans (showing hz)
  have direct : BP.Shows f r :=
    fun _ hz => pass.shows v.bench w.mix.bench hz (.self hz)
  have eqn : m.send ≫ g = f :=
    d.unique a (fun _ hz => c.complete (w.stock.inPrint.complete hz))
      ⟨eqShow,⟨(((A.gen c).pre e).postIso (m.send.hComp g)) ≪≫
        Graph.Rep.isoPost h.image.some g.h ≪≫ compat.some⟩⟩
      ⟨direct,⟨.refl _⟩⟩
  obtain ⟨ν,t,j,e⟩ := priced
  have read : Reads g s μ (g.collect s ν) := by
    intro X l i
    rw [DMap.collect_apply, ← t.iso i]
    exact (j l).const_smul _
  have reach X := w.stock.inPrint.valid.exists_rep (g.h.obj X)
  refine ⟨eqn,reach,_,read,t.collect ..,?_,?_⟩
  · obtain ⟨z,hz⟩ := Scene.tube_nonempty L
    subst f
    have step := (eqShow hz).collect_eq (direct hz) t
    rw [t.collect_comp,DMap.collect_one] at step
    exact step.trans (funext e)
  · intro b read'
    funext X
    obtain ⟨l,⟨i⟩⟩ := reach X
    exact tendsto_nhds_unique (read X l i) (read' X l i)

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex
