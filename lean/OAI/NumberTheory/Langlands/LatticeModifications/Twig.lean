module

public import OAI.NumberTheory.Langlands.LatticeModifications.Spool
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Row
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ordinary
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Swarm
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# Passing to the principal words

`shadow`: switch out each word of an evaluable packet (swarm) for a
principal subword. This operation commutes with taking a lens-strip;
plain-word matching via `Row` now identifies high strips on these
shadow packets with ordinary receipts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open PIT Supply

/-- Chosen principal subword (correct on words of nonnegative width). -/
def Supply.Tokens.pith (A : Tokens) : Tokens :=
  open Classical in if h : ∃ X, Principal A X then h.choose else ∅

lemma Supply.Tokens.pith_spec {A : Tokens} (h : 0 ≤ A.width) :
    Principal A A.pith := by
  rw [pith,dite_eq_left (has_principal h)]
  exact (has_principal h).choose_spec

section
variable {C : Ac.{0}}

def Atom.shadow (t : Atom C Grade) : Atom C Grade :=
  { t with g := deg (word t).pith }

def Pkt.shadow (p : Pkt C Grade) : Pkt C Grade :=
  { p with term := fun j => (p.term j).shadow }

lemma Atom.word_shadow (t : Atom C Grade) :
    word t.shadow = (word t).pith :=
  undeg_deg _

end

namespace PIT
variable {I : Type} {N : I → Ac.{0}} {M : Machine I} {s : Station I}

def Batch.shadow (p : Batch N) : Batch N := fun i => (p i).shadow

lemma Batch.word_shadow (p : Batch N) (i j) :
    PIT.word ((p.shadow i).term j) = (PIT.word ((p i).term j)).pith :=
  Atom.word_shadow _

/-- No coin needed on the shadow packet. -/
def Receipts.straight (M : Machine I) (p : Batch M.N) : Receipts M p :=
  fun i j => .ordinary M i (word ((p i).term j))

private lemma keep {K : Kit} {m : Marker} {A B}
    (h : K.Marked A m) (p : Principal A B) : K.Marked B m where
  subset := by
    intro t ht
    obtain ⟨i,-,rfl⟩ := Marker.mem_word.mp ht
    exact p.marks _ (h.subset ht) _ _ rfl
  before := h.before.mono (sdiff_le_sdiff p.subset le_rfl) (by rfl)

variable {p : Batch M.N} {x : Qty}

lemma Swarm.principal_shadow (hp : Swarm s x p) :
    ∀ᶠ i in s.U.f, ∀ j,
      Principal (word ((p i).term j)) (word ((p.shadow i).term j)) := by
  obtain ⟨y,hy,h⟩ := hp.width
  filter_upwards [hy.le,h] with i hi hi' j
  erw [Batch.word_shadow]
  refine Tokens.pith_spec ?_
  rw [(hi' j).2]
  exact hp.white.nonneg.trans hi

lemma Swarm.straight_shadow (hp : Swarm s x p) :
    (Receipts.straight M p.shadow).Valid s.U := by
  filter_upwards [hp.principal_shadow] with i hi j using Slip.valid_ordinary (hi j).plain

lemma Swarm.shadow (hp : Swarm s x p) : Swarm s x p.shadow := by
  have sub : ∀ᶠ i in s.U.f, p.shadow.use i ⊆ p.use i := by
    filter_upwards [hp.principal_shadow] with i hi t ht
    obtain ⟨j,hj,ht⟩ := Finset.mem_biUnion.mp ht
    exact Finset.mem_biUnion.mpr ⟨j,hj,(hi j).subset ht⟩
  refine ⟨⟨?_,hp.allowed.mono sub, hp.spare.mono sub⟩,hp.white,?_⟩
  · obtain ⟨y,hy,h⟩ := hp.width
    refine ⟨y,hy,?_⟩
    filter_upwards [h,hp.principal_shadow] with i hi hi' j
    refine ⟨?_, (hi' j).width.trans (hi j).2⟩
    exact congrArg deg (Batch.word_shadow ..)
  · obtain ⟨t,h⟩ := hp.markers
    refine ⟨t,?_⟩
    filter_upwards [h,hp.principal_shadow] with i hi hi'
    obtain ⟨m,hm,ht⟩ := hi
    exact ⟨m, fun j => ⟨keep (hm j).1 (hi' j), (hm j).2⟩, ht⟩

end PIT

namespace Lens

section

variable [Serre.Available.{0}] {J : Type} {V : UFrame J}
variable {B : Bench} {H : Heart} {B' : J → Bench} {H' : J → Heart}
variable {e : B.Eye H} {e' : ∀ j, (B' j).Eye (H' j)} {L : Lens e V e'}

def Atom.shadow (t : L.Atom PIT.Grade) : L.Atom PIT.Grade :=
  { t with g := deg (word t.left).pith }

def Pkt.shadow (p : L.Pkt PIT.Grade) : L.Pkt PIT.Grade :=
  { p with term := fun j => (p.term j).shadow }
end

end Lens

namespace PIT.Plate

open scoped Ac

variable {I : Type} {M : Machine I} {a : Lamps M} (P : Plate a) (i : I)

abbrev rawAtom (t : Atom (M.N i) Grade) :=
  P.atom i t (.ordinary M i (word t))

abbrev raw (p : Pkt (M.N i) Grade) :=
  P.packet i p (fun j => .ordinary M i (word (p.term j)))

lemma rawAtom_eq (A : Tokens) (E : M.N i) :
    P.rawAtom i ⟨deg A,E⟩ =
      ((a i).eval.map (tBraid (M.V i A) E).hom).push ((a i).wr (P.cut i A) E) := by
  rw [rawAtom,Plate.atom,Plate.signed_ordinary,Machine.orient,
    dite_eq_left (congrArg deg (show word (Atom.mk (deg A) E) = A from undeg_deg _))]
  suffices ∀ B, B = A → ∀ h : M.V i B = M.V i A,
      ((a i).eval.map ((tBraid (M.V i B) E).hom ≫ₐ
        (E ◁ₐ (h.rec (aid _) : Mor _ (M.V i A))))).push ((a i).wr (P.cut i B) E) =
      ((a i).eval.map (tBraid (M.V i A) E).hom).push ((a i).wr (P.cut i A) E) from
    this _ (undeg_deg _) (congrArg (M.V i) (undeg_deg _))
  rintro B rfl h
  change ((a i).eval.map ((tBraid (M.V i B) E).hom ≫ₐ
    (E ◁ₐ aid _))).push _ = _
  simp

end PIT.Plate

namespace Lens.Grade

variable [Serre.Available.{0}]
  {I J : Type} {M : Machine I} {N : Machine J} {i : I} {V : UFrame J}
  {a : Lamps M} {b : Lamps N}
  {L : Lens (a i).eye V (fun j => (b j).eye)}
  (C : L.Grade (M.R i) N.R)
  (P : Plate a) (Q : Plate b)

/-- Payment match with spectators on one word. -/
def Line (A : Tokens) :=
  Row (a i) V b L (C.v (deg A)) (P.cut i A) (fun j => Q.cut j A)

lemma tint_rawAtom (t : L.Atom PIT.Grade) (h : C.Line P Q (word t.left).pith) :
    (L.clasp (C.value t.shadow)).Tints (P.rawAtom i t.shadow.left)
      (fun j => Q.rawAtom j (t.shadow.right j)) := by
  let A := (word t.left).pith
  change Heart.Clasp.Tints _ (P.rawAtom i ⟨deg A,t.aux⟩)
    (fun j => Q.rawAtom j ⟨deg A,t.aux' j⟩)
  simp only [Plate.rawAtom_eq]
  exact (h.wr t.cross).push (L.braid (C.v _) t.cross).rel.clasp L.scales.exact

lemma tint_raw (p : L.Pkt PIT.Grade)
    (h : ∀ k, C.Line P Q (word (p.term k).left).pith) :
    (C.clasp p.shadow).Tints (P.raw i p.left.shadow) (fun j => Q.raw j (p.right j).shadow) :=
  C.tints_clasp p.shadow (fun _ => P.rawAtom _ _) (fun _ _ => Q.rawAtom _ _)
    (fun k => C.tint_rawAtom P Q (p.term k) (h k))

end Lens.Grade

namespace Emission.Projector

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type}
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}

/-- Coupon match on all plain words in the inventory. -/
def Lines (P : Projector x y b) (S : Plate x.v.lamp) (T : Plate y.v.lamp) :=
  ∀ᶠ i in x.U.f, ∀ h, ∀ A ⊆ (x.hedge.st.K i).tokens, A.Fits x.hedge.st.F → A.Plain →
    (P.scope.foot i h).grade.Line S T A

variable {P : Projector x y b} {u : P.Band}
  {p : Batch x.M.N} {q : Batch y.M.N}
  (s : Strip u p q)

def Strip.shadow : Strip u p.shadow q.shadow where
  pkt i h := (s.pkt i h).shadow
  left i h := congrArg Pkt.shadow (s.left i h)
  right i h := (s.right i h).mono fun _ e => congrArg Pkt.shadow e

lemma Strip.tint_shadow {z} (hp : Swarm x.hedge.st z p)
    {S : Plate x.v.lamp} {T : Plate y.v.lamp} (h : P.Lines S T) :
    s.shadow.Tints (S.claim (.straight _ _)) (T.claim (.straight _ _)) := by
  filter_upwards [hp.allowed.fits,hp.allowed.valid,hp.principal_shadow,h]
    with i fit valid principal hi hu
  have goal : ∀ k, (u.foot i hu).grade.Line S T (word (((s.pkt i hu).left).term k)).pith := by
    rw [s.left]
    intro k
    have g := principal k
    erw [Batch.word_shadow] at g
    have sub : (word ((p i).term k)).pith ⊆ p.use i := fun v hv =>
      Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,g.subset hv⟩
    exact hi _ _ (sub.trans valid) (fit.mono sub) g.plain
  have arg {α : Type} {β : α → Type} (f : ∀ a, β a) {c d} (e : c = d) : f c ≍ f d := by
    subst d; rfl
  refine ⟨_,_,(u.foot i hu).grade.tint_raw S T (s.pkt i hu) goal, ?_, ?_⟩
  · exact arg (fun a => S.raw i (Pkt.shadow a)) (s.left i hu)
  · filter_upwards [s.right i hu] with j e
    exact arg (fun a => T.raw j (Pkt.shadow a)) e

end Emission.Projector

end OAI.NumberTheory.Langlands.LatticeModifications
