module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastVenue
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastSolution
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling

/-!
# Casting under office laws

Trial visits secure passage. A reader solution lifts to preview.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι} {x : TestCase M D}

theorem Passage.Admits.sees {a : Passage M D} (b : a.Admits e)
    (r : x.Ready e.st e.roles)
    {p q} (u : x.Sees e p) (v : x.Sees e q) {k f}
    (g : e.program.Go k p q f) :
    a.pass k (x.ctx.sheet * p) (x.ctx.sheet * q) (f.wl x.ctx.sheet.box) :=
  b.go _ r.context u.useCtx v.useCtx u.ok v.ok u.ctxLive v.ctxLive g

namespace Challenge

variable {t : Term I D} {c : Challenge M t}

theorem Placed.visit {a : Passage M D} (h : c.Placed e x) (v : c.Valid e)
    (b : a.Admits e) :
    a.Visit (Lit e.st e.head) c x.ctx.sheet where
  start := h.start.lit h.ready
  port j := (h.port j).lit h.ready
  dest k := (h.dest k).lit h.ready
  aim k := b.sees h.ready h.start (h.dest k) (v.aim k)
  via j k := b.sees h.ready (h.port j) (h.dest k) (v.via j k)

end Challenge

omit [AddCommGroup D] in
theorem TestCase.Ready.fresh {s r} (a : x.Ready s r) :
    ∀ᶠ i in s.U.f, x.Fresh i :=
  a.before.disjoint.mono fun _ d => d.symm

namespace Office

variable [Serre.Available.{0}]
variable {o : Office M D} {t : Term I D} {c : Challenge M t}

theorem cast_from_screen (l : o.Laws e)
    (pad : 0 ≤ e.st.pad) (k : e.head.Valid e.st.F)
    (h : c.Placed e x)
    (b : (o.screen e.st).solves c x.ctx.sheet) :
    c.Preview e.st o (x.caster.sheet M) x.stamp.mark :=
  TestCase.preview h.ready.stamp h.ready.fresh (.of_forall l.full)
    (l.rules ((h.start.lit h.ready).valuable pad k))
    (fun j => l.rules (((h.port j).lit h.ready).valuable pad k))
    (fun j => l.rules (((h.dest j).lit h.ready).valuable pad k)) b

theorem Laws.preview (l : o.Laws e)
    (pad : 0 ≤ e.st.pad) (k : e.head.Valid e.st.F)
    (v : c.Valid e) (h : c.Placed e x)
    (b : c.Solved (o.reader e.st.U) x.ctx) :
    c.Preview e.st o (x.caster.sheet M) x.stamp.mark :=
  cast_from_screen l pad k h
    (((o.monitor e.st fun d => l.rules (Lit.valuable pad k d)).solved
      (h.visit v l.valid.toAdmits)).mp b)

end Office

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
