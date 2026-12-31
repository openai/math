module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Packet
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.Reroute

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}

/-!
A single-year criterion to license a static matrix (or isomorphism).
-/

open Program Filter
open scoped Ac

section

variable {i : I} {x y : Atom (M.N i) Grade}

structure Warrant (G : Guard M) (r : Region M) (i : I) {x y}
    (f : Ent (M.R i) (M.bench i).A x y) : Prop where
  guarded : G.accepts i f
  uses : (Guard.ofRegion r).accepts i f
  static : x.g ≠ y.g → f = 0

namespace Warrant

variable {G : Guard M} {r : Region M}

lemma ofEq (d : x.g = y.g) {f} (h : G.Safe i f)
    (u : (M.bench i).s.Supports (r i) f) :
    Warrant G r i (Ent.ofEq _ _ d f) :=
  ⟨h.ofEq d,(Guard.ofRegion_safe r u).ofEq d,fun n => (n d).elim⟩

lemma passive (d : x.g = y.g) {f} (h : G.Safe i ((M.bench i).F.map f)) :
    Warrant G r i (Ent.ofEq _ _ d ((M.bench i).F.map f)) :=
  ofEq d h ((M.bench i).s.supports_passive ..)

lemma zero (b : G.Coherent i) : Warrant G r i (x := x) (y := y) 0 :=
  ⟨b.zero ..,(Guard.coherent_ofRegion r).zero ..,fun _ => rfl⟩

lemma id (b : G.Coherent i) : Warrant G r i (Ent.id _ _ x) :=
  ofEq _ (b.id _) ((M.bench i).s.supports_aid ..)

end Warrant

abbrev YMat (M : Machine I) (i : I) := Mat (M.R i) (M.bench i).A

def Seal (G : Guard M) (r : Region M) (i : I) {P Q} (f : YMat M i P Q) :=
  ∀ j k, Warrant G r i (f.at j k)

structure Seals (G : Guard M) (r : Region M) (i : I) {P Q}
    (f : YMat M i P Q) (g : YMat M i Q P) : Prop where
  forth : Seal G r i f
  fro : Seal G r i g
  to_fro : f.seq g = Mat.id _ _ _
  fro_to : g.seq f = Mat.id _ _ _

variable {G : Guard M} {r : Region M} {P Q : Pkt (M.N i) Grade}

lemma Seal.rows (b : G.Coherent i) {φ f} (h : ∀ j, Warrant G r i (f j)) :
    Seal G r i (P := P) (Q := Q) (Mat.rows φ f) := by
  intro j k
  rcases eq_or_ne (φ j) k with rfl|d
  · rw [Mat.rows_same]; exact h j
  · rw [Mat.rows_ne _ _ d]; exact .zero b

lemma Seal.cols (b : G.Coherent i) {φ f} (h : ∀ k, Warrant G r i (f k)) :
    Seal G r i (P := P) (Q := Q) (Mat.cols φ f) := by
  intro j k
  rcases eq_or_ne (φ k) j with rfl|d
  · rw [Mat.cols_same]; exact h k
  · rw [Mat.cols_ne _ _ d]; exact .zero b

lemma Seals.perm (b : G.Coherent i) (p : PktPerm P Q)
    (h : ∀ j, G.Clear i (p.iso j)) :
    Seals G r i (p.hom _ _) (p.inv _ _) where
  forth := Seal.rows b (fun j => .passive _ (h j).1)
  fro := Seal.cols b (fun j => .passive _ (h j).2)
  to_fro := PktPerm.hom_inv ..
  fro_to := PktPerm.inv_hom ..

end

def LocalZone (e : Edict M D ι) (r : Region M) :=
  ∀ᶠ i in e.st.U.f, r i ≤ e.region i

def Sealed (e : Edict M D ι) (r : Region M) {p q} (f : MX M p q) :=
  ∀ᶠ i in e.st.U.f, ∀ mask, Seal e.guard r i (f.val i mask)

variable {r : Region M}

omit [AddCommGroup D] in
lemma Sealed.uses {p q} {f : MX M p q} (h : Sealed e r f) :
    f.Uses e.st.U r :=
  h.mono fun _ a j k l => (a j k l).uses

lemma Sealed.go {p q : Sheet M.N D} {f : MX M p.box q.box}
    (h : Sealed e r f) (b : LocalZone e r) (t : p.tag = q.tag) :
    e.program.Go false p q f :=
  .invited ⟨.static t (h.mono fun _ a j k l => (a j k l).static),
    h.uses.mono b,h.mono fun _ a j k l => (a j k l).guarded⟩

/-- A packet isomorphism, both ways supported within r. -/
structure Bridge (r : Region M) (p q : e.Packet) where
  f : MX M p.val.box q.val.box
  g : MX M q.val.box p.val.box
  go : e.program.Go false p.val q.val f
  go' : e.program.Go false q.val p.val g
  uses : f.Uses e.st.U r
  uses' : g.Uses e.st.U r
  fg : (f.seq g).Same e.st.U (MX.id _ _)
  gf : (g.seq f).Same e.st.U (MX.id _ _)

variable {p q : e.Packet}

@[instance_reducible]
def Bridge.iso (h : Bridge r p q) : p ≅ q :=
  Program.arrowIso h.go h.go' h.fg h.gf

omit [AddCommGroup D] in
private lemma select_two {X Y : I → Type} [∀ i, Zero (X i)] [∀ i, Zero (Y i)]
    {P : ∀ i, X i → Y i → Prop} {F : Filter I} (h : ∀ᶠ i in F, ∃ x y, P i x y) :
    ∃ (x : ∀ i, X i) (y : ∀ i, Y i), ∀ᶠ i in F, P i (x i) (y i) := by
  have this (i) : ∃ x y, (∃ x y, P i x y) → P i x y := by
    by_cases e : ∃ x y, P i x y
    · obtain ⟨x,y,a⟩ := e; exact ⟨x,y,fun _ => a⟩
    · exact ⟨0,0,fun w => False.elim (e w)⟩
  choose x y w using this
  exact ⟨x,y,h.mono w⟩

lemma bridgeVia (t : p.val.tag = q.val.tag) (b : LocalZone e r)
    (P : ∀ i, YMat M i (p.val.box i) (q.val.box i) → Prop)
    (h : ∀ᶠ i in e.st.U.f, ∃ x y, Seals e.guard r i x y ∧ P i x) :
    ∃ k : Bridge r p q, ∀ᶠ i in e.st.U.f, ∀ j, P i (k.f.val i j) := by
  obtain ⟨x,y,h⟩ := select_two h
  let f : MX M p.val.box q.val.box := fun i _ => x i
  let g : MX M q.val.box p.val.box := fun i _ => y i
  have u : Sealed e r f := h.mono fun _ a _ => a.1.forth
  have v : Sealed e r g := h.mono fun _ a _ => a.1.fro
  exact ⟨⟨_,_,u.go b t,v.go b t.symm,u.uses,v.uses,
    h.mono (fun _ a _ => a.1.to_fro),h.mono (fun _ a _ => a.1.fro_to)⟩,
    h.mono (fun _ a _ => a.2)⟩

lemma bridge (t : p.val.tag = q.val.tag) (b : LocalZone e r)
    (h : ∀ᶠ i in e.st.U.f, ∃ (x : YMat M i (p.val.box i) (q.val.box i)), ∃ y,
      Seals e.guard r i x y) :
    Nonempty (Bridge r p q) := by
  obtain ⟨u,_⟩ := bridgeVia t b (fun _ _ => True)
    (h.mono fun _ ⟨x,y,s⟩ => ⟨x,y,s,trivial⟩)
  exact ⟨u⟩

lemma bridgePerm (b : e.Basic) (t : p.val.tag = q.val.tag)
    (h : ∀ᶠ i in e.st.U.f, ∃ z : PktPerm (p.val.box i) (q.val.box i),
      ∀ j, e.guard.Clear i (z.iso j)) :
    Nonempty (p ≅ q) := by
  have k : LocalZone e e.region := .of_forall fun _ => le_rfl
  refine Nonempty.map Bridge.iso (bridge t k ?_)
  filter_upwards [h,b.good] with i ⟨z,h⟩ g
  exact ⟨_,_,.perm g z h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
