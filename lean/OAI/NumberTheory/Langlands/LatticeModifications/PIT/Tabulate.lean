module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Checks
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Voyage
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Arrow
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules

/-!
# Reader packet tables

At each domain of packets. Low data proving additive functor laws.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply _root_.CategoryTheory
open scoped Ac

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable (e : Edict M D ι) (h : Heading D ι)
variable (x : Context M D)

def Context.live (p : e.Packet) :=
  h.Live (x.sheet*p.val).tag

def Context.domain (p : e.Packet) :=
  x.Use e.st p.val.box.use ∧ x.live e h p

variable {e h x}

theorem Context.Global.domain_of_live (c : x.Global e) {p} (a : x.live e h p) :
    x.domain e h p :=
  ⟨c.use _ p.ok, a⟩

namespace Reader

variable (r : Reader M D) (e x)

abbrev see (p : e.Packet) := r.obj (x.sheet*p.val)

abbrev raw (p q : e.Packet) (f : MX M p.val.box q.val.box) :
    Mor (r.see e x p) (r.see e x q) :=
  r.map _ _ (f.wl x.sheet.box)

def view {p q : e.Packet} (f : p ⟶ q) :
    Mor (r.see e x p) (r.see e x q) :=
  r.raw e x p q (e.program.rep f)

/-- Proper functor laws on a domain of packets. -/
structure Proper (d : e.Packet → Prop) : Prop where
  id (p) : d p → r.view e x (𝟙 p) = aid _
  comp {p q k} (f : p ⟶ q) (g : q ⟶ k) : d p → d q → d k →
    r.view e x (f ≫ g) = r.view e x f ≫ₐ r.view e x g
  add {p q} (f g : p ⟶ q) : d p → d q →
    r.view e x (f+g) = r.view e x f + r.view e x g
  arrow {p q f} : d p → d q → e.program.Go false p.val q.val f →
    r.view e x (e.program.arrow p q f) = r.raw e x p q f

variable {e x r}

theorem Proper.mono {d d'} (a : r.Proper e x d) (b : ∀ p, d' p → d p) :
    r.Proper e x d' where
  id _ hp := a.id _ (b _ hp)
  comp f g hp hq hk := a.comp f g (b _ hp) (b _ hq) (b _ hk)
  add f g hp hq := a.add f g (b _ hp) (b _ hq)
  arrow hp hq := a.arrow (b _ hp) (b _ hq)

private theorem of_reads (c : x.OK e.st) {a : Passage M D}
    (s : a.Reads r e.st h)
    (g : ∀ {p q b f}, x.domain e h p → x.domain e h q →
      e.program.Go b p.val q.val f →
        a.pass b (x.sheet*p.val) (x.sheet*q.val) (f.wl x.sheet.box)) :
    r.Proper e x (x.domain e h) := by
  have L {p} (hp : x.domain e h p) : Lit e.st h (x.sheet*p.val) :=
    c.lit (show e.loom.OK _ from p.ok).toParcel hp.1 hp.2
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

theorem Verified.proper (v : r.Verified e) (c : x.OK e.st) :
    r.Proper e x (x.domain e e.head) := by
  obtain ⟨_,a,b⟩ := v.via
  apply of_reads c b
  exact fun {p q _ _} u w => a.go x c u.1 w.1 p.ok q.ok u.2 w.2

theorem Verified.global (v : r.Verified e) (c : x.Global e) :
    r.Proper e x (x.live e e.head) :=
  (v.proper c.toOK).mono fun _ => c.domain_of_live

theorem Voyage.proper (v : r.Voyage e h x.stamp) (c : x.OK e.st) :
    r.Proper e x (x.domain e h) := by
  obtain ⟨_,a,b⟩ := v.via
  apply of_reads c b
  exact fun {p q _ _} u w => a.go x rfl c u.1 w.1 p.ok q.ok u.2 w.2

theorem Voyage.global (v : r.Voyage e h x.stamp) (c : x.Global e) :
    r.Proper e x (x.live e h) :=
  (v.proper c.toOK).mono fun _ => c.domain_of_live

end Reader

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
