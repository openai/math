module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Link

/-!
# Additional geometry of normalized pullbacks
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

open _root_.CategoryTheory AG

variable {G : Ground}

open Job Space

variable {X X' : Job G} {Y : X.Lift} {Y' : X'.Lift}

structure Job.Lift.Modest (Y : X.Lift) : Prop where
  charted : Charted Y.space
  proper : PQPProper Y.map
  iso : IsoAbove Y.map X.nz
  ample : ∃ L : VLine Y.job.param, RelAmple Y.map L.line.val

lemma Job.Lift.Noble.modest (h : Y.Noble) : Y.Modest :=
  ⟨h.charted,h.proper,h.iso,h.ample⟩

class DeltaAPI (G : Ground) : Prop where
  pull {X X' : Job G} {Y' : X'.Lift} :
    Y'.Modest → X.Clean → X'.Clean →
      ∀ ⦃f⦄, X.param.Away X'.param f →
        ∃ Y g, Lift.Noble Y ∧ Pulled f Y Y' g
  unique {X W : Job G} {Y : X.Lift} :
    Y.Modest → X.Clean → W.Clean →
      ∀ ⦃f⦄, W.param.Away X.param f →
        ∀ ⦃a b⦄, a ≫ Y.map = f → b ≫ Y.map = f → a = b
  integral {X X' : Job G} {Y : X.Lift} {Y' : X'.Lift} {f g}
    (p : Pulled f Y Y' g) :
    X.Clean → X'.Clean → Y.Noble → Y'.Modest → X.param.Away X'.param f →
    IntegralMap (pb.lift Y.map g p.over.symm)
  ample {X X' : Job G} {Y : X.Lift} {Y' : X'.Lift} {f g} : Pulled f Y Y' g →
    X.Clean → X'.Clean → Y.Noble → Y'.Modest → X.param.Away X'.param f →
    ∀ ⦃L⦄, RelAmple Y'.map L → RelAmple Y.map (L.pull g)
  noble {X : Job G} {Y : X.Lift} {Z : Y.job.Lift} :
    Y.Noble → X.Clean → (Y.trans Z).Noble → Z.Noble
  pure_dim {X : Job G} {Y : X.Lift} :
    Y.Noble → X.Clean → ∀ ⦃n⦄, PureDim X.space n → PureDim Y.space n
  dim_root {X : Job G} : X.Clean → ∀ ⦃n⦄, PureDim X.space (n+1) →
    ∀ ⦃x⦄, (X.param.RootPoint x ↔ x ∉ X.nz ∧ dimCl x = n)
  rooted {X X' : Job G} {f : X.space ⟶ X'.space} :
    X.Clean → X'.Clean → IsOpenMap (ptMap f) → X.nz = ptMap f ⁻¹' X'.nz →
    ∀ ⦃x⦄, X.param.RootPoint x → X'.param.RootPoint (ptMap f x)

alias Job.Lift.Modest.pull := DeltaAPI.pull
alias Job.Lift.Modest.unique := DeltaAPI.unique
alias Pulled.integral := DeltaAPI.integral
alias Pulled.ample := DeltaAPI.ample
alias Job.Lift.Noble.noble := DeltaAPI.noble
alias Job.Lift.Noble.pure_dim := DeltaAPI.pure_dim
alias Job.Clean.dim_root := DeltaAPI.dim_root
alias Job.Clean.rooted := DeltaAPI.rooted

lemma Job.preimage_nz {f : X.space ⟶ X'.space} (e : f ≫ X'.t = X.t) :
    ptMap f ⁻¹' X'.nz = X.nz := by
  have : (Job.mk X.space (f ≫ X'.t)).nz = ptMap f ⁻¹' X'.nz :=
    congrArg (·ᶜ) (QC.Sec.zeroSet_pull X'.param.sec f)
  rw [e] at this
  exact this.symm

lemma Link.Fine.tended [DeltaAPI G] {L : Link X} (f : L.Fine)
    (x : X.Clean) (o : IsOpenMap (ptMap L.src)) : L.Tended :=
  fun _ h => f.toClean.rooted x o (Job.preimage_nz rfl).symm h

lemma Pulled.square [DeltaAPI G] {f g} (p : Pulled f Y Y' g)
    (x' : X'.Clean) (y' : Y'.Modest) (af : X.param.Away X'.param f)
    {W : Job G} (w : W.Clean) {a} (ha : W.param.Away X.param a)
    {b} (s : b ≫ Y'.map = a ≫ f) :
    ∃ c, c ≫ Y.map = a ∧ c ≫ g = b := by
  obtain ⟨c,hc⟩ := p.lift w a b ha s
  refine ⟨c,hc,y'.unique x' w ?_ ?_ s⟩
  · intro A x h
    exact af _ (ha x h)
  · rw [Category.assoc,p.over,← Category.assoc,hc]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed
