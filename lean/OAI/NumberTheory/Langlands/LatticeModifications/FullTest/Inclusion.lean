module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.LooseSyntax
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Arrows
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage

/-!
# Same arrows; inclusion of tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT Program _root_.CategoryTheory Filter

variable {I : Type} {M : Machine I}

theorem Wide.relax {N : I → Ac.{0}} {s : Station I} {p : Sheet N Idle}
    (h : Wide s p) : WideL s p where
  approaches := h.approaches
  allowed := h.allowed
  term := by
    filter_upwards [h.term] with i t j
    obtain ⟨e,l,r⟩ := t j
    exact ⟨e, sub_le_iff_le_add.mpr (add_le_add l (l.trans r)), r⟩

namespace Stock

variable {S : Stock M}

lemma okL {p : Sheet M.N Idle} (h : S.book.ok p) : S.bookL.ok p := by
  replace h : S.OK p := h
  exact ⟨⟨h.relax, h.usage, h.bound⟩,h.policy⟩

section
variable {b : Bool} {p q : Sheet M.N Idle} {f : MX M p.box q.box}

theorem goL_iff :
    S.bookL.Go b p q f ↔
    f.Uses S.U S.w.region ∧
    (b = true → S.Null f) ∧
    (¬ p.tag.width ≤ q.tag.width → f.Same S.U 0) := by
  refine ⟨fun h => ?_, ?_⟩
  · induction h with
    | invited h => exact ⟨h.2.1,h.2.2,fun n => (n h.1).elim⟩
    | soft _ i => exact ⟨i.1,by simp,i.2.2⟩
    | id _ => exact ⟨MX.uses_id,by simp,by simp⟩
    | zero h => exact ⟨MX.uses_zero.congr h.symm,fun _ => .same h,fun _ => h⟩
    | add _ _ i j =>
      exact ⟨i.1.add j.1,fun h => (i.2.1 h).add (j.2.1 h),
        fun n => by simpa using (i.2.2 n).add (j.2.2 n)⟩
    | smul _ _ i =>
      refine ⟨i.1.smul _,fun h => (i.2.1 h).smul _,fun n => ?_⟩
      filter_upwards [i.2.2 n] with _ a j
      rw [MX.smul_val,a,MX.zero_val,smul_zero]
    | @seq _ _ p q _ f g _ _ _ i j =>
      refine ⟨i.1.seq j.1,fun h => ?_,fun n => ?_⟩
      · rcases Bool.or_eq_true_iff.mp h with h|h
        · exact (i.2.1 h).seq _
        · exact (j.2.1 h).pre _
      · by_cases e : p.tag.width ≤ q.tag.width
        · simpa using (MX.Same.refl f).seq (j.2.2 (fun h => n (e.trans h)))
        · simpa using (i.2.2 e).seq (.refl g)
    | @wl _ _ _ _ r _ _ _ _ i =>
      refine ⟨i.1.wl _,fun h => (i.2.1 h).wl _,fun n => ?_⟩
      have h := i.2.2 (fun h => n (add_le_add (le_refl r.tag.width) h))
      simpa using h.wl r.box
  · rintro ⟨u,v,w⟩
    by_cases e : p.tag.width ≤ q.tag.width
    · exact .invited ⟨e,u,v⟩
    · exact .zero (w e)

theorem goL : S.book.Go b p q f ↔ S.bookL.Go b p q f :=
  go_iff.trans goL_iff.symm

end

@[implicit_reducible] def wider (p : S.Packet) : S.PacketL := ⟨p.val,okL p.ok⟩

namespace Inclusion

variable {p q : S.Packet}

def widen (f : p ⟶ q) : wider p ⟶ wider q :=
  S.bookL.arrow _ _ (S.book.rep f)

lemma widen_arrow {x} (h : S.book.Go false p.val q.val x) :
    widen (S.book.arrow p q x) = S.bookL.arrow _ _ x := by
  rw [widen, ← sub_eq_zero, ← map_sub]
  exact S.bookL.arrow_zero _ _ (goL.mp (S.book.go_rep_arrow_sub p q h))

@[implicit_reducible]
def functor (S : Stock M) : S.Packet ⥤ S.PacketL where
  obj := wider
  map := widen
  map_id p := by rw [← S.book.arrow_id, widen_arrow (.id _)]; exact S.bookL.arrow_id _
  map_comp {p q r} f g := by
    rw [S.book.comp_eq f g]
    rw [widen_arrow (.seq q.ok (S.book.go_rep f) (S.book.go_rep g))]
    exact (S.bookL.arrow_comp (p := wider p) (q := wider q) (r := wider r) (goL.mp (S.book.go_rep f)) (goL.mp (S.book.go_rep g))).symm

variable {n : ℕ} {X : Board M Idle n}

lemma runs (r : S.book.Runs X) : S.bookL.Runs X :=
  ⟨fun _ => okL (r.ok _),fun _ => goL.mp (r.go _), r.comm⟩

lemma cube (r : S.book.Runs X) : r.cube ⋙ functor S = (runs r).cube := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro v w f
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact widen_arrow (p := r.cube.obj v) (q := r.cube.obj w) (r.go _)

lemma tile (t : S.book.Tile X) : S.bookL.Tile X := by
  induction t with
  | root r g => exact .root (runs r) g
  | wl r g _ i => exact .wl (runs r) (okL g) i

end Inclusion

open Inclusion DG

@[implicit_reducible]
def inclusion (S : Stock M) : S.test.Morphism S.testL where
  f := functor S
  add := ⟨fun {p q} f g => show widen _ = _ from by rw [widen,map_add,map_add]; rfl⟩
  preserves := by
    rintro _ ⟨n,X,r,t,rfl⟩
    rw [Cube.map_tot, Inclusion.cube]
    exact ⟨_,_,_,tile t,rfl⟩

instance : S.inclusion.f.Full where
  map_surjective {p q} f :=
    ⟨S.book.arrow _ _ (S.bookL.rep f), 
     (widen_arrow (p := p) (q := q) (goL.mpr (S.bookL.go_rep f))).trans
       (S.bookL.arrow_rep _)⟩

instance : S.inclusion.f.Faithful where
  map_injective {p q} f g e := by
    have h : S.inclusion.f.map (f-g) = 0 := by rw [Functor.map_sub,e,sub_self]
    rw [← sub_eq_zero, ← S.book.arrow_rep (f-g)]
    refine S.book.arrow_zero _ _ (goL.mpr ((S.bookL.arrow_zero_iff
      (p := wider p) (q := wider q) (goL.mp (S.book.go_rep _))).mp h))

end Stock

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
