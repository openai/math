module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Moor
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Rebracket

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}


/-!
Change of context for evaluation.
-/

open Program
open scoped Ac

namespace Permit

variable {t : Stamp M} {h : Heading D ι} {r : Reader M D} {a : Passage M D}

lemma relayed {x : Moor e t} {p q f} (g : a.PermissionAt e h t)
    (u : x.dom h p) (v : x.dom h q) (s : e.program.Go false p.val q.val f) :
    a.pass false (x.sheet*p.val) (x.sheet*q.val) (f.wl x.sheet.box) :=
  g.go _ x.at_stamp x.ok u.1 v.1 p.ok q.ok u.2 v.2 s

variable (s : a.ReadsAt r e.st h t)

omit [AddCommGroup D] in
include s in
lemma inverse {A B f g} (u : t.LitAt e.st h A) (v : t.LitAt e.st h B)
    (i : a.pass false A B f) (j : a.pass false B A g)
    (k : f.seq g = MX.id M _) :
    r.map A B f ≫ₐ r.map B A g = aid _ := by
  rw [← (s.seq u v u i j).2,k,(s.id A u).2]

variable (w : Permit e h t r) (x : Moor e t)
variable {C : Type*} [Category* C] {m : e.Packet} (b : x.has m)

lemma tie (F : C ⥤ e.Packet)
    (d : ∀ i, Compatible m (F.obj i))
    (u : ∀ i, (x.add b).dom h (F.obj i))
    (v : ∀ i, x.dom h (pair (d i))) :
    Nonempty (w.see (x.add b) F u ≅ w.see x (acted F d) v) := by
  obtain ⟨a,g,s⟩ := w.via
  let y := x.add b

  let A i := y.sheet * (F.obj i).val
  let B i := x.sheet * (pair (d i)).val
  let z i : MX M (A i).box (B i).box := Rebracket.hom _ _ _ _
  let z' i : MX M (B i).box (A i).box := Rebracket.inv _ _ _ _
  have live i := y.lit (u i)
  have live' i := x.lit (v i)
  have go i : a.pass false (A i) (B i) (z i) :=
    g.level _ _ _ (live i) (live' i) (x.tag_pair b _) (Rebracket.guard _ _ _ _ w.basic.good).1
  have go' i : a.pass false (B i) (A i) (z' i) :=
    g.level _ _ _ (live' i) (live i) (x.tag_pair b _).symm (Rebracket.guard _ _ _ _ w.basic.good).2
  refine ⟨NatIso.ofComponents (fun i => ⟨r.map _ _ (z i),r.map _ _ (z' i),
    inverse s (live i) (live' i) (go i) (go' i) (Rebracket.hom_inv ..),
    inverse s (live' i) (live i) (go' i) (go i) (Rebracket.inv_hom ..)⟩) ?_⟩
  intro i j f
  change r.view e y.toContext (F.map f) ≫ₐ r.map _ _ (z j) =
    r.map _ _ (z i) ≫ₐ r.view e x.toContext (whisk (d i) (d j) (F.map f))
  have hf := e.program.go_rep (F.map f)
  have k := Program.Go.wl (F.obj i).ok (F.obj j).ok m.ok hf

  rw [Program.whisk,(w.proper x).arrow (v i) (v j) k, Reader.view, Reader.raw,Reader.raw]
  rw [← (s.seq (live i) (live j) (live' j) (relayed g (u i) (u j) hf) (go j)).2,
      ← (s.seq (live i) (live' i) (live' j) (go i) (relayed g (v i) (v j) k)).2]
  exact congrArg (r.map _ _) (Rebracket.natural ..).symm

end Permit

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
