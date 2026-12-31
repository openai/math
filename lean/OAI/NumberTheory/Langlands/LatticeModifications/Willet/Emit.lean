module

public import OAI.NumberTheory.Langlands.LatticeModifications.Willet.Rep
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Whistle

/-!
# Through emission

At an old year, along a given witness of Carry, how does one specialize a
cut in the graded piece of an ordinary word? Here is the answer on cuts
given by scores. The scores just transfer along the horizontal embedding.
In particular one doesn't have to choose the comparison of grade coordinates
in response to the scores.

See also `../Direct/Carry`; the witness hypotheses used below come from there.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Willet

open Supply PIT Emission KH Couture
open Filter WireSys ArithmeticShtukas.Provenance
open scoped Ac

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} {X Y : WireSys B.N} {g : Foundry B S}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op}
  {I J : Type} {U : UFrame I} {V : UFrame J}

private lemma local_rep (x : Tailor Y) (v : x.a.View) (s : g.Shop)
    (m : (B.script S Y).Record) (A : Tokens) {T : Tray}
    (e : T = m.tray) (K : ∀ z, B.Cuts S Y z) :
    ((x.a.eye v).eval.map ((x.actor s).billAt m T A)).push
      (voucher x v g _ (K (T.currencyWord A))) =
      rep x v s m A K := by
  rw [e, Costume.billAt_self]
  rfl

variable (h : Hallway M g) (d : RankDress X.op M)
  (b : U.Branch V) (w : J → Look M Y) (e : X.Emb Y) (i : I)
  [Reamp.{0}]

/-- Computing the pipe on vouchers. -/
lemma rel_voucher (z : Sigils) (K : B.Cuts S X z) :
    (pipe h d b w (fun _ _ => e.spec) i).rel
      (voucher (h.look d).y (h.look d).v g z K)
      (fun j => voucher (w j).y (w j).v g z (e.app K)) := by
  have through : e.spec.op.sp (g.dye z K) = g.dye z (e.app K) :=
    e.op.app_cyl _ _
  apply (piper0 h d b w _ i _ (g.dye z K) _).mpr
  refine tendsto_const_nhds.congr (fun j => ?_)
  rw [through]
  exact (dist_self _).symm

variable [Serre.Available.{0}]

/-- Specializing a score's cut on an old ordinary word.
Uses just one bill comparison from Carry.
-/
lemma tints_rep (m : (B.script S X).Record)
    (n : ((B.script S Y).theme J).Records)
    (f : Emission.Foot ((h.year (h.look d)).rod m) (b.over i) ((h.years w).rod n))
    (A : Tokens)
    (tray : ∀ᶠ j in (b.over i).f, m.tray = (n j).tray)
    (compare : ∀ Z p q, (pipe h d b w (fun _ _ => e.spec) i).rel p q ↔
      (f.lens.clasp (f.src.cross Z)).Tints p q)
    (bill : f.lens.Pas (f.src.cross (g.costumer.currency m.tray A)) (f.grade.v (deg A))
      ((h.actor (h.look d)).bill m A)
      (fun j => (h.actor (w j)).billAt (n j) m.tray A))
    (K : ∀ z, B.Cuts S X z) :
    (f.lens.clasp (f.grade.v (deg A))).Tints
      (rep (h.look d).y (h.look d).v h.shop m A K)
      (fun j => rep (w j).y (w j).v h.shop (n j) A fun z => e.app (K z)) := by
  have tint := (compare (g.costumer.currency m.tray A) _ _).mp
    (rel_voucher h d b w e i _ (K (word m A)))
  refine (tint.push bill.rel.clasp f.lens.scales.exact).congr ?_
  filter_upwards [tray] with j hj
  exact local_rep (w j).y (w j).v h.shop (n j) A hj (fun z => e.app (K z))

end OAI.NumberTheory.Langlands.LatticeModifications.Willet
