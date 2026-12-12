module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Capture
public import OAI.NumberTheory.Transcendence.Geo.Deligne.AlgHodge
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-!
# Recording classes in algebraic de Rham cohomology

For a projective frame, recording from filtered log cohomology recovers
exactly the Hodge filtration. Captured classes give de Rham records
agreeing after restriction to the rim.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.IntegralSearch
open Cube
open LogFam Geo

attribute [local irreducible]
  TraySh.U TraySh.U.map CxSh.sectionCx CxSh.god
  CxSh.Arrow.rg CxSh.Hom.rg

namespace Frame

variable {I : Type} [SmallCategory I] (F : Frame I) (p : ℕ)

open DiffSpace
attribute [local irreducible] derived sections into derivedF incF

/-- Record filtered log classes. -/
def enter : Cx.NatX (F.logF p) (F.U.op ⋙ dR ℚ) :=
  ((dRunit ℚ).whisker F.U.op).comp (F.openLog p)

def record (A : Cell I) (i : ℤ) : F.LogH p A i →+ (A.map F.U).HD i :=
  (A.cohAlong F.U (F.enter p)).H i

section
variable (proj : F.projective)

def enterF : Cx.NatX (F.logF p) (F.U.op ⋙ dRF ℚ p) :=
  (dRFunit ℚ p).whisker (F.pair proj).op

lemma enter_pair_app (i : Iᵒᵖ) :
    ((LogToD ℚ).comp (Loginc ℚ p)).app ((F.pair proj).op.obj i) =
      (F.enter p).app i := rfl

lemma enterF_inc :
    ((dRinc ℚ p).whisker F.U.op).comp (F.enterF p proj) = F.enter p :=
  Cx.NatX.ext fun i => (congrArg (fun a => Cx.NatX.app a ((F.pair proj).op.obj i))
    (dRinc_unit ℚ p)).trans (F.enter_pair_app p proj i)

variable (A : Cell I) (i : ℤ)

lemma record_eval (x) : F.record p A i x =
    ((A.map F.U).cohNat (dRinc ℚ p)).H i
      ((A.cohAlong F.U (F.enterF p proj)).H i x) := by
  rw [record, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    Cell.cohAlong_post, enterF_inc]

include proj

lemma record_mem (x) : F.record p A i x ∈ (A.map F.U).FD i p :=
  (Cell.mem_FD ..).mpr ⟨_, (F.record_eval p proj A i x).symm⟩

lemma mem_record (q : (dRFunit ℚ p).Qiso) {x} (hx : x ∈ (A.map F.U).FD i p) :
    ∃ y, F.record p A i y = x := by
  have b : (A.cohAlong F.U (F.enterF p proj)).Qiso :=
    A.qiso_cohAlong _ fun j => q (.op ((F.pair proj).obj (A.X j)))
  obtain ⟨y,rfl⟩ := (Cell.mem_FD ..).mp hx
  obtain ⟨z,rfl⟩ := (b i).2 y
  exact ⟨z, F.record_eval p proj A i z⟩

end

namespace Room

variable {F} {L : ℕ} (h : F.Room L)

attribute [local semireducible] sections derived into
attribute [local irreducible] CxSh.Arrow.onSection CxSh.intoRsections

/-- Map to the complex of global ordinary forms, for computations. -/
def toForms : Cx.NatX (F.chartFil L p) (F.U.op ⋙ NΓ ℚ) := h.evalOpen p

private lemma into_app (i : Iᵒᵖ) :
    ((Ninto ℚ).app (F.U.op.obj i)) = ((coeffs F.lu).intoRsections.app i) := rfl

lemma toForms_into :
    ((Ninto ℚ).whisker F.U.op).comp (h.toForms p) =
      (F.openLog p).comp (h.eval p) :=
  Cx.NatX.ext fun i =>
    (congrArg (fun g => Cx.Hom.comp g ((h.toForms p).app i)) (into_app i)).trans
      (congrArg (fun f => Cx.NatX.app f i) (h.eval_open p))

lemma toForms_coh (A : Cell I) :
    ((A.map F.U).cohNat (dRforms ℚ)).comp (A.cohAlong F.U (h.toForms p)) =
      (A.cohAlong F.U (F.enter p)).comp (A.cohNat (h.eval p)) := by
  rw [Cell.cohAlong_pre, Cell.cohAlong_post, enter]
  congr 1
  exact congrArg ((dRunit ℚ).whisker F.U.op).comp (h.toForms_into p)

lemma record_forms (A : Cell I) (i : ℤ) (z) :
    F.record p A i ((A.cohNat (h.eval p)).H i z) =
      (A.map F.U).fromForms i ((A.cohAlong F.U (h.toForms p)).H i z) :=
  Cx.square_H_apply (h.toForms_coh p A).symm z

end Room

variable {F} {J : Type} [SmallCategory J] (t : J ⥤ I)

lemma enter_pre :
    (F.enter p).whisker t.op = (F.pre t).enter p :=
  congrArg ((dRunit ℚ).whisker (F.pre t).U.op).comp (openLog_pre _ _)

namespace Room

variable {ι : Type} [LinearOrder ι] [Fintype ι]
    {F : Frame (J × Cube ι)} {L : ℕ} {h : F.Room L} {p : ℕ}
    {A : Cell J} {i : ℤ}

lemma Captures.record {z : F.ChartH L p (rim ι A) i} {x : F.center.LogH p A i}
    (cap : h.Captures p A z x) :
    Cell.pullD i (rimAug A F.U) (F.center.record p A i x) =
      ((rim ι A).map F.U).fromForms i
        (((rim ι A).cohAlong F.U (h.toForms p)).H i z) := by
  rw [← h.record_forms]
  refine Eq.trans ?_ (congrArg _ cap).symm
  exact Cx.square_H_apply (toRim_along A F.U (F.enter p)) x

end Room
end Frame

namespace Setup

variable {X : Cell (SchFT ℚ)} {i : ℤ} (s : Setup X i) (p : ℕ)

/-- Rim cell, indexing all nonempty-indexed intersections. -/
abbrev minus := rim (Fin s.n) s.A
abbrev interior := s.minus.map s.F.U
abbrev aug := rimAug s.A s.F.U

abbrev chartCx := s.minus.coh (s.F.chartFil s.L p)

abbrev toForms := s.minus.cohAlong s.F.U (s.room.toForms p)

/-- Certificate condition, ultimately a search for a cocycle in
`s.chartCx p`. -/
def Certifies (x : X.HD i) : Prop :=
  ∃ z, s.interior.fromForms i ((s.toForms p).H i z) =
    Cell.pullD i s.aug (Cell.pullD i s.map x)

/-- Conclusion after descent: compatibility with a filtered
universal tray class on the center model. -/
def FromModel (x : X.HD i) : Prop :=
  ∃ y, s.F.center.record p s.A i
      ((s.A.cohNat (s.room.atCenter.evalTrayFil p)).H i y) =
    Cell.pullD i s.map x

lemma fromModel [CoverDescent.{0}] (inj : Function.Injective (Cell.pullD i s.aug))
    {x} (h : s.Certifies p x) : s.FromModel p x := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨y,cap⟩ := s.room.captures_model p s.A s.cech z
  exact ⟨y, inj (cap.record.trans hz)⟩

lemma fromModel_mem {x} (h : s.FromModel p x) :
    Cell.pullD i s.map x ∈ (s.A.map s.F.center.U).FD i p := by
  obtain ⟨y,hy⟩ := h
  rw [← hy]
  exact s.F.center.record_mem p s.cech.projective ..

lemma certifies_mult (kit : Deep.AffineU.Theorem.{0,0}) (q : (dRFunit ℚ p).Qiso)
    (g : s.F.Good) (x : X.HD i) (hx : x ∈ X.FD i p) :
    ∃ d : ℕ, 0 < d ∧ s.Certifies p (d • x) := by
  obtain ⟨y,hy⟩ := s.F.center.mem_record p s.cech.projective s.A i q
    (Cell.pullD_mem_FD s.map hx)
  obtain ⟨d,hd,z,cap⟩ := s.room.captures_mult p s.A kit g y
  refine ⟨d,hd,z, cap.record.symm.trans (congrArg (Cell.pullD i s.aug) ?_)⟩
  rw [map_nsmul, map_nsmul, hy]

end Setup

/-- The search condition. -/
def Ticket {X : Cell (SchFT ℚ)} {i : ℤ} (r p : ℕ) (x : X.HD i) : Prop :=
  ∃ s : Setup X i, r ≤ s.L ∧ s.Certifies p x

class Accounting : Prop where
  zero (X : Cell (SchFT ℚ)) (i : ℤ) : X.FD i 0 = ⊤
  model {X : Cell (SchFT ℚ)} {i : ℤ} (s : Setup X i) (p : ℕ) (x : X.HD i) :
    s.Certifies p x → s.FromModel p x
  mem (X : Cell (SchFT ℚ)) (i a : ℤ) (x : X.HD i) (r : ℕ) :
    x ∈ X.FD i a ↔ ∃ d : ℕ, 0 < d ∧ Ticket r a.toNat (d • x)

end OAI.NumberTheory.Transcendence.IntegralSearch
