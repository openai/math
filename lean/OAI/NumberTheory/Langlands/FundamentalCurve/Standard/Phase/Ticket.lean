module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Focus
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Consult
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Stair

/-!
# A single-cell witness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ArithmeticIntersections Arith Tower
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] (T : Tower B) [SecondCountableTopology T.K]
variable [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]

open ED
open scoped InnerProductSpace

variable {T} [Division]

set_option backward.isDefEq.respectTransparency.types false in
/-- Single-cell witness before framing. The negative on D's width zero
supports a phase projector functorial through the family. The important
cell comes with a family A overlaid on its part of D and a family E on
the complement. This lets us test the *actual* vector on that cell. -/
structure Ticket (s : Stair T) (S : Cof) (y : T.high.height)
    {d : Type} [Fintype d] (D : Diagram d T.low.H.B) where
  horiz : T.low.hScalar.Horizontal D
  a : Negative s (D 0)
  p : Set T.K → EndD (dub s.i.toAddMap D)
  zero e : Thin e → p e 0 = a.proj e
  slides e : Thin e → Slides (p e)
  cell : Set (T.canvas.GroupAt S)
  thin : Thin cell
  A : Diagram d T.high.H.B
  E : Diagram d T.high.H.B
  left : Part (p (T.canvas.proj S ⁻¹' cell)) A
  right : Part (other (p (T.canvas.proj S ⁻¹' cell))) E
  x : d → GaussRat
  v : T.high.height
  photo : T.high.Photo A (GaussRat.toComplex ∘ x) v
  back : StageFamily T.high E
  hit : ⟪y,v⟫_ℂ ≠ 0

/-- Criterion for the standard harmonic comparison: tickets on one
stair. No Points or frames assumed. -/
def Festival (s : Stair T) : Prop :=
  (∃ A, 0 < A.rank ∧ Nonempty (Negative s A)) ∧
    ∀ S (y : T.high.height), y ≠ 0 →
      (∀ u, T.canvas.proj S u = 1 → T.high.hPull (1,u) y = y) →
        ∃ (d : Type) (_ : Fintype d), ∃ D, Nonempty (Ticket s S y (d := d) D)

variable {s : Stair T} {S : Cof} {y : T.high.height}
  {d : Type} [Fintype d] {D : Diagram d T.low.H.B}

omit [Division] in
lemma opening [T.low.Stock] [T.high.WindowDepth] [B.R.Spot]
    {A} (a : Negative s A) (p : 0 < A.rank) :
    ∃ l u, Stock T l u := by
  obtain ⟨_,_,_,_,_,_,r,_,h⟩ := flash T.low A p
  exact ⟨_,_,a.stock h r⟩

abbrev Ticket.cellUp (m : Ticket s S y D) : Set T.K := T.canvas.proj S ⁻¹' m.cell

lemma Ticket.shown (m : Ticket s S y D) : Shown T.canvas S m.cellUp :=
  .pull m.thin

variable [Algebra K0 B.k]

structure Show (s : Stair T) (S : Cof) (y : T.high.height)
    {d : Type} [Fintype d] (D : Diagram d T.low.H.B) where
  m : Ticket s S y D
  w : B.pool.Word
  l : B.pool.I
  rows : w.rows = {l}
  Z : T.low.H.B
  pos : 0 < brank Z
  t : Mor Z Z
  b : Palm T.low.scalarHom (token D t) (T.low.wire w.baseObj)

namespace Show

variable (U : Show s S y D)

abbrev j := U.b.g.e 0
abbrev dial := U.m.a.dial U.j
abbrev play := U.m.a.play U.j
abbrev g := U.b.ascend (X := U.w.baseObj) s.i
abbrev coeff := U.b.coeff (X := U.w.baseObj) s.i
abbrev spect := s.i.bundle U.Z

lemma stock [T.high.WindowDepth] [B.R.Spot] :
    Stock T U.l U.dial :=
  U.m.a.stock (U.b.strict 0) U.rows

lemma played {e} (h : Thin e) :
    Tunes U.g (epad (U.m.p e) U.spect) (U.play e) ∧
    ∀ r, U.play e ≫ₐ U.coeff r = U.coeff r ≫ₐ U.play e := by
  obtain ⟨u,v,c⟩ := U.b.align (X := U.w.baseObj) s.i (U.m.slides _ h)
  have i : u = U.play e := by
    have f := v 0
    erw [epad,U.m.zero _ h] at f
    apply (U.g.e 0).inv_isIso.cancel_right.mp
    rw [f]
    change _ = stroke (U.g.e 0) (U.g.e 0) _ ≫ₐ _
    simp [stroke]
  exact i ▸ And.intro v c

abbrev event := U.play U.m.cellUp

def dual (r : U.b.B × U.b.B) :=
  (U.coeff r.1 ≫ₐ U.event) + (U.coeff r.2 ≫ₐ (aid _ - U.event))

abbrev scene :=
  splice (pad U.m.A U.spect) (pad U.m.E U.spect)

lemma reads [Division.Laws] :
    ∃ g : ED.Gauge U.scene (T.high.wire U.w.baseObj),
      ClearGain g ∧ g.Reads (twinFrame U.b.x) U.dual :=
  (U.played U.m.shown.thin).1.splice_reads
    (U.b.gain (X := U.w.baseObj) s.i) (U.b.reads_ascend (X := U.w.baseObj) s.i)
    (U.m.left.padded _) (by rw [← epad_other]; exact U.m.right.padded _) _ (fun _ _ => rfl)

lemma scene_hit [Division.Laws] [PencilExtension.{0}] [T.high.Outlook] [B.R.Coherent] :
    T.high.hScalar.Horizontal U.scene ∧
      ∃ v : T.high.height, snaps T.high U.scene (GaussRat.toComplex ∘ U.m.x) = v ∧
        ⟪y,v⟫_ℂ ≠ 0 := by
  have z : 0 < brank U.spect.inB :=
    U.pos.trans_eq (s.i.toMap.rank_eq _).symm
  have a := Level.Outlook.spect U.m.photo z
  have b := pad_ok U.m.back U.spect
  obtain ⟨c,p,q⟩ := focus a.horizontal b (GaussRat.toComplex ∘ U.m.x)
  refine ⟨splice_ok a.horizontal b,c • U.m.v,q.trans (congrArg (c • ·) a.vec),?_⟩
  rw [inner_smul_right]
  exact mul_ne_zero p U.m.hit

end Show

lemma production [Division.Laws] [PencilExtension.{0}] [T.low.Stock] [T.low.Outlook]
    [HaveDiffuse] (he : ∀ a, B.R.kEnd (algebraMap K0 B.k a) = B.scalar a)
    (m : Ticket s S y D) : Nonempty (Show s S y D) :=
  let ⟨_,_,_,_,z,r,⟨p⟩⟩ := mounts _ he m.horiz
  ⟨⟨m,_,_,r,_,z,_,p⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
