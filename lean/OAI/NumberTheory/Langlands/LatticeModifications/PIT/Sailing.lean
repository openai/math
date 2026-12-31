module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tabulate
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

/-!
# Sailing

Voyage variant local to a single stamp. Only requires permissions on sheets
with *that marker*. Supersedes the broader readings assumptions in
`Reader.Voyage`. To avoid disturbing existing interfaces, this adds
parallel definitions.
-/

open Supply Cube _root_.CategoryTheory
open scoped Ac

variable {I D ι : Type} {M : Machine I}

def Stamp.LitAt (t : Stamp M) (s : Station I) (h : Heading D ι) (p : Sheet M.N D) :=
  Marked s t.mark p ∧ h.Live p.tag

lemma Stamp.LitAt.lit {t : Stamp M} {s} {h : Heading D ι} {p} (k : t.LitAt s h p) :
    Lit s h p :=
  ⟨⟨_,k.1⟩,k.2⟩

namespace Passage

variable (a : Passage M D) (r : Reader M D)

structure ReadsAt (s : Station I) (h : Heading D ι) (t : Stamp M) : Prop where
  zero (p q) : t.LitAt s h p → t.LitAt s h q →
    a.pass false p q 0 ∧ r.map p q 0 = 0
  id (p) : t.LitAt s h p →
    a.pass false p p (MX.id _ _) ∧ r.map p p (MX.id _ _) = aid _
  add {p q f g} : t.LitAt s h p → t.LitAt s h q →
    a.pass false p q f → a.pass false p q g →
    a.pass false p q (f+g) ∧ r.map p q (f+g) = r.map p q f + r.map p q g
  seq {p q u f g} : t.LitAt s h p → t.LitAt s h q → t.LitAt s h u →
    a.pass false p q f → a.pass false q u g →
    a.pass false p u (f.seq g) ∧ r.map p u (f.seq g) = r.map p q f ≫ₐ r.map q u g
  kill {p q f} : t.LitAt s h p → t.LitAt s h q →
    a.pass true p q f → a.pass false p q f ∧ r.map p q f = 0
  same {p q f g} : t.LitAt s h p → t.LitAt s h q → a.pass false p q f → f.Same s.U g →
    a.pass false p q g ∧ r.map p q f = r.map p q g

end Passage

lemma Passage.Reads.atStamp {a : Passage M D} {r : Reader M D}
    {s} {h : Heading D ι} (w : a.Reads r s h) (t) : a.ReadsAt r s h t where
  zero _ _ x y := w.zero _ _ x.lit y.lit
  id _ x := w.id _ x.lit
  add x y := w.add x.lit y.lit
  seq x y z := w.seq x.lit y.lit z.lit
  kill x y := w.kill x.lit y.lit
  same x y := w.same x.lit y.lit

variable [AddCommGroup D]

structure Passage.PermissionAt (a : Passage M D) (e : Edict M D ι)
    (h : Heading D ι) (t : Stamp M) : Prop where
  level (p q f) : t.LitAt e.st h p → t.LitAt e.st h q → p.tag = q.tag →
    e.guard.OK e.st.U f → a.pass false p q f
  go (x : Context M D) {k p q f} :
    x.stamp = t → x.OK e.st →
    x.Use e.st p.box.use → x.Use e.st q.box.use →
    e.loom.OK p → e.loom.OK q →
    h.Live (x.sheet * p).tag → h.Live (x.sheet * q).tag →
    e.program.Go k p q f →
      a.pass k (x.sheet*p) (x.sheet*q) (f.wl x.sheet.box)

lemma Passage.Permission.atStamp {a : Passage M D} {e : Edict M D ι}
    {h t} (w : a.Permission e h t) : a.PermissionAt e h t where
  level _ _ _ x y := w.level _ _ _ x.lit y.lit
  go := w.go

structure Reader.Sailing (r : Reader M D) (e : Edict M D ι)
    (h : Heading D ι) (t : Stamp M) : Prop where
  fine : t.Normal e.st
  via : ∃ a : Passage M D, a.PermissionAt e h t ∧ a.ReadsAt r e.st h t
  rank_zero (p) (x : Context M D) :
    e.loom.OK p → rank M e.st.U p.box = 0 →
    x.stamp = t → x.OK e.st → x.Use e.st p.box.use →
    h.Live (x.sheet * p).tag →
      aid (r.obj (x.sheet * p)) = 0
  pulse (c : Convoy M D 1) (x : Context M D) :
    e.loom.Candidate c → e.head.lab c.fee = 0 →
    x.stamp = t → x.OK e.st → (∀ v, x.Use e.st (c.board.obj v).box.use) →
    (c.board.wl x.sheet).Live h → r.Exact (c.board.wl x.sheet)
  climbs : Voyage.Climbs e h t (Voyage.Pivot e h t r)

namespace Reader

variable {e : Edict M D ι} {r : Reader M D} {h : Heading D ι}
variable {t : Stamp M} {x : Context M D}

lemma Voyage.sailing (w : r.Voyage e h t) : r.Sailing e h t :=
  let ⟨_,a,b⟩ := w.via
  ⟨w.fine,⟨_,a.atStamp,b.atStamp _⟩,w.rank_zero,w.pulse,w.climbs⟩

-- Same proof as in Tabulate, keeping the stamp fixed.
private theorem of_readsAt (c : x.OK e.st) {a : Passage M D}
    (s : a.ReadsAt r e.st h x.stamp)
    (g : ∀ {p q b f}, x.domain e h p → x.domain e h q →
      e.program.Go b p.val q.val f →
        a.pass b (x.sheet*p.val) (x.sheet*q.val) (f.wl x.sheet.box)) :
    r.Proper e x (x.domain e h) := by
  have L {p} (hp : x.domain e h p) : x.stamp.LitAt e.st h (x.sheet*p.val) :=
    ⟨c.marked_mul (show e.loom.OK _ from p.ok).toParcel hp.1,hp.2⟩
  have add {p q f f'} (hp : x.domain e h p) (hq : x.domain e h q)
      (hf : e.program.Go false p.val q.val f)
      (hf' : e.program.Go false p.val q.val f') :
      r.raw e x p q (f+f') = r.raw e x p q f + r.raw e x p q f' := by
    unfold raw; rw [MX.wl_add]
    exact (s.add (L hp) (L hq) (g hp hq hf) (g hp hq hf')).2
  have key {p q f} (hp : x.domain e h p) (hq : x.domain e h q)
      (hf : e.program.Go false p.val q.val f) :
      r.view e x (e.program.arrow p q f) = r.raw e x p q f := by
    have k := e.program.go_rep_arrow_sub p q hf
    have hz : r.raw e x p q _ = 0 := (s.kill (L hp) (L hq) (g hp hq k)).2
    have ha := add hp hq k.soft hf
    rw [hz, zero_add, sub_add_cancel] at ha
    exact ha
  refine ⟨?_, ?_, ?_, key⟩
  · intro p hp
    rw [← e.program.arrow_id, key hp hp (.id _), raw, MX.wl_id]
    exact (s.id _ (L hp)).2
  · intro p q k f f' hp hq hk
    have u := e.program.go_rep f
    have v := e.program.go_rep f'
    rw [e.program.comp_eq, key hp hk (.seq q.ok u v), raw, MX.wl_seq]
    exact (s.seq (L hp) (L hq) (L hk) (g hp hq u) (g hq hk v)).2
  · intro p q f f' hp hq
    rw [view,map_add]
    exact add hp hq (e.program.go_rep f) (e.program.go_rep f')

theorem proper_of_passage {a : Passage M D} (u : a.PermissionAt e h t)
    (s : a.ReadsAt r e.st h t) (m : x.stamp = t) (c : x.OK e.st) :
    r.Proper e x (x.domain e h) := by
  subst t
  exact of_readsAt c s fun {p q _ _} v w => u.go x rfl c v.1 w.1 p.ok q.ok v.2 w.2

theorem Sailing.proper (v : r.Sailing e h x.stamp) (c : x.OK e.st) :
    r.Proper e x (x.domain e h) :=
  let ⟨_,a,b⟩ := v.via
  proper_of_passage a b rfl c

theorem Sailing.global (v : r.Sailing e h x.stamp) (c : x.Global e) :
    r.Proper e x (x.live e h) :=
  (v.proper c.toOK).mono fun _ => c.domain_of_live

end Reader

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
