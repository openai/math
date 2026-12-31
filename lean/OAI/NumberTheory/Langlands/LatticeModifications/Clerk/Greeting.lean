module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Mix
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Air
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-! A speaker expressed as a one-element swarm. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open Filter PIT Supply Custodian
open scoped Topology Ac

variable {I : Type} {M : Machine I} {p : Lamps M}
variable {r : PIT.Station I} {x : Qty} {m : I → Marker} {c : ℝ}

variable {i : I}

-- As in Pillar.valid_inventory, the unit component of a
-- graded machine is the unit of the corresponding book.
private lemma units (M : Machine I) (i) (A) :
    (M.book i).unit.IsIso ∧
    (M.book i).v A ◁ₐ (M.book i).unit ≫ₐ (M.book i).mul A ∅ A = (tRUnit _).hom := by
  have h (g : Grade) (p : 0 = g) (e : deg A + g = deg A) :
      let u := castArrow rfl (congrArg (M.R i).v p) (M.R i).unit.hom
      u.IsIso ∧ _ ◁ₐ u ≫ₐ (M.R i).mul e = (tRUnit _).hom := by
    subst g
    exact ⟨(M.R i).unit.hom_isIso,(M.R i).runit _⟩
  have e : deg A + deg ∅ = deg A := by simp
  simp only [Machine.book,Graded.book,dite_eq_left e]
  exact h _ deg_empty.symm e

private def token (M : Machine I) (i) (A : Tokens) : Slip M i :=
  ⟨A,∅,(M.bench i).F.map (M.book i).unit⟩

private lemma ticket {A} (h : Tokens.Plain A) : (token M i A).Valid A where
  principal := ⟨le_rfl,h,rfl,fun _ a _ _ _ => a⟩
  rest := sdiff_self.symm
  mint := Or.inr ⟨rfl,(M.bench i).F.map_isIso (units M i A).1⟩

private lemma signed (P : Plate p) (A) :
    P.signed i A (token M i A) = P.cut i A := by
  dsimp only [token,Plate.signed,Slip.map,put]
  rw [Active.wl_passive,← AF.map_seq,← AF.map_seq]
  rw [(units M i A).2,IsoA.inv_hom,AF.map_aid,Bench.Eye.map_aid,Mor.aid_push]

private lemma splice (p : Lamps M) (t : Atom (M.N i) Grade) {A} (e : deg A = t.g) :
    ∃ f : Mor ((p i).eval (M.V i A ⊗ₒ t.aux)) ((p i).eval (M.base i t)),
      f.IsIso ∧ ∀ P : Plate p, P.atom i t (token M i A) = f.push (P.wr i A t.aux) := by
  obtain rfl : word t = A := word_of e
  refine ⟨_,(p i).eval.map_isIso (f := M.orient i t) ?_,fun P => ?_⟩
  · rw [Machine.orient,dite_eq_left e]
    refine (tBraid _ _).hom_isIso.seq ?_
    have h (X Y : M.N i) (k : X = Y) :
        (t.aux ◁ₐ (k.rec (aid _) : Mor X Y)).IsIso := by
      subst Y
      rw [tMap_aid]
      exact (IsoA.refl _).hom_isIso
    exact h _ _ _
  rw [Plate.atom,signed]; rfl

private lemma into_one {C : Ac.{0}} (X : Unit → C) :
    (bipro.incl X ()).IsIso :=
  ⟨bipro.proj X (),by simp,by simpa using bipro.total X⟩

abbrev Client.box (a : Client M) := Batch.word a.A a.E

private lemma align (p : Lamps M) (a : Client M) (i : I) :
    ∃ f : Mor (a.obj p i) (glow p a.box i),
      f.IsIso ∧ ∀ P : Plate p, f.push (a.sees P i) =
        P.packet i (a.box i) (fun _ => token M i (a.A i)) := by
  obtain ⟨f,h,v⟩ := splice p ((a.box i).term ()) (A := a.A i) rfl
  let g := (p i).eval.map (M.into i (a.box i) ())
  refine ⟨f ≫ₐ g,h.seq ?_,fun P => ?_⟩
  · exact (p i).eval.map_isIso (into_one _)
  rw [Mor.seq_push,Plate.packet,show Finset.univ = ({()} : Finset Unit) from rfl,
    Finset.sup_singleton,v]
  rfl

lemma Speaking.echo (p : Lamps M) [Serre.Available.{0}] {a : Client M}
    (h : Speaking r x a m c) :
    ∃ (f : Mor (voice r p a) (house r p a.box)) (R : Receipts M a.box),
      f.IsIso ∧ Receipts.Valid r.U R ∧ ∀ P, f.push (heard r a P) = entry r R P := by
  choose f iso map using align p a
  exact ⟨_,fun i _ => token M i (a.A i),(room r p).map_isIso (.of_forall iso),
    h.ord.plain.mono (fun _ h _ => by rw [Batch.word_term]; exact ticket h),
    fun P => ((room r p).fuse.cut_push f (a.sees P)).symm.trans
      (congrArg _ (funext fun i => map i P))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
