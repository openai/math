module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf.Match
public import OAI.NumberTheory.Langlands.HOneMap
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf.LeafUse

/-!
# Boundary, product and cycle maps for leaves
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf

open Analysis.Langlands

open CategoryTheory FundamentalCurve.Sites FundamentalCurve.Forms

variable {k : Type} [Field k] [Points k]
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable {U : Setup D P} {X : D.Test}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {l : U.Leaf V}

namespace Ready

variable (r : l.Ready X)

/-- Combined label inclusion (tensor and profile). -/
def enter : PSquare ℝ V × P →ₗ[ℝ] Γₘ U.ext.B :=
  U.ext.sectionsB l.label r.has

lemma enter_val (b Y) : ((r.enter b).app Y).val = ((l.tensor b.1).app Y,b.2) := rfl

/-- The connecting map. -/
def boundary : PSquare ℝ V × P →ₗ[ℝ] H1 D.J U.ext.A :=
  U.ext.seq.boundary ∘ₗ r.enter

lemma boundary_def (b) : r.boundary b = U.ext.boundary ⟨_,r.has b⟩ := rfl

/-- Pairing product. -/
def product : PSquare ℝ V →ₗ[ℝ] H1 D.J U.ext.A :=
  r.boundary ∘ₗ .inl _ _ _

/-- Cycle class. -/
def cycle : P →ₗ[ℝ] H1 D.J U.ext.A :=
  -(r.boundary ∘ₗ .inr _ _ _)

lemma boundary_eq (t p) : r.boundary (t,p) = r.product t - r.cycle p := by
  change _ = r.boundary (t,0) - -r.boundary (0,p)
  rw [sub_neg_eq_add,← map_add]
  congr 1
  exact Prod.ext (add_zero t).symm (zero_add p).symm

/-- The linear global lift. -/
def print : l.domain →ₗ[ℝ] Γₘ U.ext.C where
  toFun b := (r.globalLift b.prop).liftSection
  map_add' a b := Γₘ.ext fun Y => Subtype.ext (Prod.ext
    (congrArg (fun z => (z.app Y).val) (r.enter.map_add a.val b.val))
    (congrArg (fun z => z.app Y) (l.emit.map_add a.val b.val)))
  map_smul' c a := Γₘ.ext fun Y => Subtype.ext (Prod.ext
    (congrArg (fun z => (z.app Y).val) (r.enter.map_smul c a.val))
    (congrArg (fun z => z.app Y) (l.emit.map_smul c a.val)))

lemma print_π (b) : Γₘ.map U.ext.π (r.print b) = r.enter b.val := rfl

lemma print_val (b Y) :
    ((r.print b).app Y).val =
      (((l.tensor b.val.1).app Y,b.val.2),(l.emit b.val).app Y) := rfl

lemma print_presented (b : l.domain) :
    U.ext.Presented ((l.tensor b.val.1).app X) b.val.2 ((r.print b).app X).val.2 :=
  r.presented b.prop

lemma boundary_zero {b} (hb : b ∈ l.domain) : r.boundary b = 0 :=
  (r.boundary_def b).trans (U.ext.boundary_zero (x := ⟨_,r.has b⟩) (r.globalLift hb))

lemma boundary_zero_iff [IsSite D] [U.Good] (b) :
    r.boundary b = 0 ↔ ∃ d, U.ext.Global (l.label b) d :=
  U.ext.boundary_zero_iff U.ds_sheaf ⟨_,r.has b⟩

end Ready

namespace Match

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {wT : PSquare ℝ V →L[ℝ] W} {wP : P →ₗ[ℝ] W}

variable [IsSite D] [U.Good] (h : l.Match wT wP) (r : l.Ready X)

include h

lemma boundary_zero_iff (t p) : r.boundary (t,p) = 0 ↔ wT t = wP p :=
  (r.boundary_zero_iff _).trans (h.global t p)

lemma ker : LinearMap.ker r.boundary = l.domain := by
  ext ⟨t,p⟩
  rw [LinearMap.mem_ker,h.boundary_zero_iff r,h.domain]

lemma product_eq_cycle_iff (t p) : r.product t = r.cycle p ↔ wT t = wP p := by
  rw [← sub_eq_zero,← r.boundary_eq,h.boundary_zero_iff r]

end Match

namespace Transports

variable {D' : Display k} {P' : Type} [AddCommGroup P'] [Module ℝ P'] [Lattice P']
  {U' : Setup D' P'} {F : DisplayMap D' D} {φ : P →ₗ[ℝ] P'}
  {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℂ V']
  {l' : U'.Leaf V'} {X' : D'.Test}
  {c : U.Compare U' F φ} {g : V →L[ℝ] V'}
  [IsSite D] [IsSite D'] [U.Good] [U'.Good] [HaveOmega k]

variable (h : l.Transports l' c g) (r : l.Ready X) (r' : l'.Ready X')

include h

lemma enter (b) :
    c.cmp.onB.sections (r.enter b) = r'.enter (PSquare.map g b.1,φ b.2) :=
  Γₘ.ext fun Y => Subtype.ext (Prod.ext
    (congrArg (fun z => z.app Y) (h.tensor r r' b.1)) rfl)

lemma print (b : l.domain) :
    c.cmp.onC.sections (r.print b) = r'.print ⟨_,h.domain b.prop⟩ :=
  Γₘ.ext fun Y => Subtype.ext (Prod.ext
    (congrArg (fun z => (z.app Y).val) (h.enter r r' b.val))
    (congrArg (fun z => z.app Y) (h.emit b.prop)))

lemma boundary (b) :
    c.cmp.mapOne (r.boundary b) = r'.boundary (PSquare.map g b.1,φ b.2) :=
  (c.cmp.seq_boundary F.lifts (r.enter b)).trans
    (congrArg U'.ext.seq.boundary (h.enter r r' b))

lemma product (t) :
    c.cmp.mapOne (r.product t) = r'.product (PSquare.map g t) :=
  (h.boundary r r' (t,0)).trans (congrArg r'.boundary (Prod.ext rfl (map_zero φ)))

lemma cycle (p) :
    c.cmp.mapOne (r.cycle p) = r'.cycle (φ p) :=
  (map_neg _ (r.boundary (0,p))).trans (congrArg Neg.neg
    ((h.boundary r r' (0,p)).trans (congrArg r'.boundary
      (Prod.ext (map_zero (PSquare.map g)) rfl))))

end Transports
end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf
