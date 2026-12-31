module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Kin
import OAI.NumberTheory.Langlands.LatticeModifications.Stocks
import OAI.NumberTheory.Langlands.LatticeModifications.ChartAgreement

/-! # Jackets grow literally -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac
open Supply Dust

variable {K N : Ac.{0}} [Tensor K] [Tensor N] {E : Costumer K} {S : Script} {T T' : Tray}

lemma Graded.Covers.moveAlong {r r' : Graded K PIT.Grade} {t : Tokens}
    (h : r.Covers r' t) (F : TFun K N) :
    (r.moveAlong F).Covers (r'.moveAlong F) t where
  obj a := congrArg _ (h.obj a)
  unit := ArrowEq.seq .rfl (h.unit.map F.toAF)
  mul e a b := ArrowEq.seq
    (by dsimp only [Graded.moveAlong]; rw [h.obj a,h.obj b]; exact .rfl)
    ((h.mul e a b).map F.toAF)

variable [JacketKit]

private lemma covers {m m' : Mill K Badge} (n : T'.Names) (s : T ⊆ T')
    (v : m.Valid T.badges) (v' : m'.Valid T'.badges)
    (agr : Book.Agrees T.kit.tokens (m.columnBook T) (m'.columnBook T')) :
    ((m.columnBook T).grade T.kit.tokens).Covers
      ((m'.columnBook T').grade T'.kit.tokens) T.kit.tokens :=
  let a := JacketKit.cols (n.mono s) v
  let b := JacketKit.cols n v'
  Graded.covers_of_focused (Book.grade_focused a) (Book.grade_focused b)
    (Tray.tokens_mono s) (((Book.grade_spec a).2.trans agr).trans
      ((Book.grade_spec b).2.symm.mono (Tray.tokens_mono s)))

lemma Costumer.On.ambient_covers (e : E.On) (n : T'.Names) (s : T ⊆ T') :
    (E.ambient T).Covers (E.ambient T') T.kit.tokens :=
  let h := e.agrees n s
  covers n s (e.mill (n.mono s)).valid (e.mill n).valid
    (Tray.colBook_agrees n s h.base h.carrier)

namespace Costume.Ready

variable {x : Costume E S} {a b : S.Record}

lemma pigment_covers (r : x.Ready) (s : a.Sound) (t : b.Sound) (h : b.Enlarges a) :
    (x.pigment a).Covers (x.pigment b) a.tray.kit.tokens :=
  let k := (r.agrees s t h).weave
  _root_.OAI.NumberTheory.Langlands.LatticeModifications.covers t.names h.sub (r.valid _ s).signed.toValid (r.valid _ t).signed.toValid
    (Tray.colBook_agrees t.names h.sub k.base k.carrier)

omit [JacketKit] in
lemma same_degree (r : x.Ready) (s : a.Sound) (t : b.Sound) (h : b.Enlarges a)
    (j : x.Jacket a a.tray) (k : x.Jacket b b.tray)
    {A} (u : A ⊆ a.tray.kit.tokens) :
    j.coat.Same k.coat (deg A) := by
  have v := u.trans (Tray.tokens_mono h.sub)
  have w := r.agrees s t h
  have f := s.names.fits u
  constructor
  · refine (j.π_deg u).trans (ArrowEq.trans ?_ (k.π_deg v).symm)
    rw [← Tray.cell_eq t.names h.sub u]
    exact (w.col f).down
  · refine (j.σ_deg u).trans (ArrowEq.trans ?_ (k.σ_deg v).symm)
    rw [← Tray.cell_eq t.names h.sub u]
    exact (w.col f).up
  · refine (j.i_deg u).trans (ArrowEq.trans ?_ (k.i_deg v).symm)
    rw [← Tray.cell_eq t.names h.sub u]
    exact w.weave.inc f
  · refine (j.ρ_deg u).trans (ArrowEq.trans ?_ (k.ρ_deg v).symm)
    rw [← Tray.cell_eq t.names h.sub u]
    exact w.weave.retract f

omit [Tensor K] [JacketKit] in
private lemma gap {X X' Y Y' : K} (z : IsZeroA X) (a : X = X') (b : Y = Y')
    {f : Mor X Y} {g : Mor X' Y'} {h : Mor Y X} {k : Mor Y' X'} :
    ArrowEq f g ∧ ArrowEq h k := by
  subst X' Y'
  exact ⟨.ofEq ((z.eq_from f).trans (z.eq_from g).symm),
    .ofEq ((z.eq_to h).trans (z.eq_to k).symm)⟩

lemma kin [ChartKit] (r : x.Ready) (e : E.On)
    (s : a.Sound) (t : b.Sound) (h : b.Enlarges a) (et : a.tray = T) (et' : b.tray = T')
    (j : x.Jacket a T) (k : x.Jacket b T') :
    j.coat.Kin k.coat T.kit.tokens := by
  subst T T'
  have amb := (e.ambient_covers t.names h.sub).moveAlong x.wire
  have pig := r.pigment_covers s t h
  have gear := r.covers s t h
  refine ⟨amb,pig,gear,?_⟩
  intro g u
  by_cases hg : IsDeg a.tray.kit.tokens g
  · obtain ⟨A,d,rfl⟩ := hg
    exact r.same_degree s t h j k d
  have z : IsZeroA ((x.pigment a).v g) := by
    have q := Book.grade_focused (JacketKit.cols s.names (r.valid _ s).signed.toValid)
    erw [Costume.pigment,q _ hg]; exact .zero _
  have ⟨d,d'⟩ := gap z (pig.obj u) (amb.obj u)
    (f := j.σ g) (g := k.σ g) (h := j.π.app g) (k := k.π.app g)
  have ⟨c,c'⟩ := gap z (pig.obj u) (gear.obj u)
    (f := j.ρ g) (g := k.ρ g) (h := j.i.app g) (k := k.i.app g)
  exact ⟨d',d,c',c⟩

end Costume.Ready
end OAI.NumberTheory.Langlands.LatticeModifications
