module

public import OAI.NumberTheory.Langlands.LatticeModifications.Apron
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.PowerRetract
import OAI.NumberTheory.Langlands.AcReassociation
public import OAI.NumberTheory.Langlands.LatticeModifications.Column
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FireSupport

/-!

Work a year at a time with a fixed starting packet s. Roll out a
seed atom x at a test packet p. There are arrows rolling in x (edges)
or p (rays). We give the step for attaching an auxiliary. Reduced to
some tools from raw matrix calculus gathered here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout

open Bench Supply
open scoped Ac

variable {I : Type} (M : Machine I) (i : I)

local notation "B" => M.bench i
local notation "R" => M.R i
local notation "Pkt'" => Pkt (M.N i) Grade
local notation "Atom'" => Atom (M.N i) Grade

variable (s : Pkt (M.N i) Grade)

abbrev pkg (x : Atom') (p : Pkt') : Pkt' := (s.mul (.single x)).mul p

abbrev w (x) (p) := M.wire i (pkg M i s x p)

def edge {x y} (f : Ent R (B).A x y) (p) :
    (B).Arr (w M i s x p) (w M i s y p) :=
  M.fire i (Mat.wr (Mat.wl s (p := .single x) (q := .single y) (fun _ _ => f)) p)

def ray (x) {p q} (g : Mat R (B).A p q) :
    (B).Arr (w M i s x p) (w M i s x q) :=
  M.fire i (g.wl (s.mul (.single x)))

def Held (t : (B).S.Region) {p q} (g : Mat R (B).A p q) :=
  ∀ j k, (B).s.Supports t (g.at j k).arr

section shape
variable (g : Grade) (p : Pkt (M.N i) Grade)

abbrev Pos := (s.idx × Unit) × p.idx

abbrev last (j : Pos M i s p) :=
  (M.R i).v ((s.term j.1.1).g + g + (p.term j.2).g)

abbrev apron : Apron (M.N i) :=
  Apron.sum fun j : Pos M i s p =>
    ((Apron.left (s.term j.1.1).aux).extend (p.term j.2).aux).extend (last M i s g p j)

abbrev col {X Y} (u : (B).Arr X Y) (j : Pos M i s p) :=
  (B).A.wr ((B).A.wr ((B).A.wl (s.term j.1.1).aux u) (p.term j.2).aux)
    (last M i s g p j)

abbrev add {X Y} (u : (B).Arr X Y) : Ent R (B).A ⟨g,X⟩ ⟨g,Y⟩ :=
  Ent.ofEq _ _ rfl u

abbrev post (x : Atom') (j : Pos M i s p) :=
  (B).F.map (M.into i (pkg M i s x p) j)

end shape

def step (x : Atom') (a p) :
    IsoA (w M i s x p ⊗ₒ a) (w M i s (Column.plus x a) p) :=
  (apron M i s x.g p).step x.aux a

/-- Facts needed from raw matrix calculus. -/
structure Facts : Prop where
  id (x p) : edge M i s (Ent.id _ _ x) p = aid _
  seq {x y z} (f : Ent R (B).A x y) (g : Ent R (B).A y z) (p) :
    edge M i s (f.seq g) p = edge M i s f p ≫ₐ edge M i s g p
  support {x y t} (f : Ent R (B).A x y) (p) :
    (B).s.Supports t f.arr → (B).s.Supports t (edge M i s f p)
  ray_support (x) {p q} (g : Mat R (B).A p q) {t} :
    Held M i t g → (B).s.Supports t (ray M i s x g)
  slide {x y p q} (f : Ent R (B).A x y) (g : Mat R (B).A p q) {t} :
    (B).s.Supports t f.arr → Held M i (tᶜ) g →
    edge M i s f p ≫ₐ ray M i s y g = ray M i s x g ≫ₐ edge M i s f q
  post_add (g p) {X Y} (u : (B).Arr X Y) (j) :
    post M i s p ⟨g,X⟩ j ≫ₐ edge M i s (add M i g u) p =
      col M i s g p u j ≫ₐ post M i s p ⟨g,Y⟩ j

/-- All required raw formulas. -/
class Tools : Prop where
  facts : ∀ {I} (M : Machine I) i s, Facts M i s

variable [Tools]

lemma sees_add (g p) {X Y} (u : (B).Arr X Y) :
    (apron M i s g p).Sees (B).A u (edge M i s (add M i g u) p) :=
  Apron.sees_sum _ (col M i s g p u)
    (fun _ => ((Apron.sees_left _ u).extend _).extend _)
    ((Tools.facts M i s).post_add g p u)

lemma step_add (x : Atom') (p) {a b} (f : (B).Arr a b) :
    (B).A.wl (w M i s x p) f ≫ₐ (B).F.map (step M i s x b p).hom =
      (B).F.map (step M i s x a p).hom ≫ₐ edge M i s (add M i x.g ((B).A.wl x.aux f)) p :=
  (sees_add M i s x.g p ((B).A.wl x.aux f)).swap

lemma step_in (x : Atom') (p) {a} (f : (B).Arr (tUnit _) a) :
    (B).A.wl (w M i s x p) f ≫ₐ (B).F.map (step M i s x a p).hom =
      (B).F.map (tRUnit _).hom ≫ₐ edge M i s (Column.into (B).A f R x) p :=
  (sees_add M i s x.g p (Column.add (B).A f x.aux)).enter

lemma step_out (x : Atom') (p) {a} (f : (B).Arr a (tUnit _)) :
    (B).A.wl (w M i s x p) f ≫ₐ (B).F.map (tRUnit _).hom =
      (B).F.map (step M i s x a p).hom ≫ₐ
      edge M i s (add M i x.g ((B).A.wl x.aux f ≫ₐ (B).F.map (tRUnit _).hom)) p :=
  (sees_add M i s x.g p ((B).A.wl x.aux f ≫ₐ (B).F.map (tRUnit _).hom)).exit

private lemma swap (a) {x y p q} (f : (B).Arr (w M i s x p) (w M i s y q))
    {t} (ht : (B).S.Bank t) (hs : (B).s.Supports tᶜ f) {g}
    (h : ∀ c : (B).Arr (tUnit _) a, (B).s.Supports t c →
      edge M i s (Column.into (B).A c R x) p ≫ₐ g =
        f ≫ₐ edge M i s (Column.into (B).A c R y) q) :
    (B).A.wr f a ≫ₐ (B).F.map (step M i s y a q).hom =
      (B).F.map (step M i s x a p).hom ≫ₐ g := by
  apply (B).fresh_ext ht
  intro c hc
  rw [← raₐ% (hs.commute hc disjoint_compl_left).eq, step_in, raₐ% step_in,
    raₐ% Active.wr_unit, h _ hc]

omit [Tools] in
lemma supports_into (x : Atom') {a} (c : (B).Arr (tUnit _) a) {t}
    (h : (B).s.Supports t c) :
    (B).s.Supports t (Column.into (B).A c R x).arr := by
  let z := Car.pure R (B).A (Column.add (B).A c x.aux)
  have u : (B).s.Supports t z.arr :=
    (((B).s.supports_passive _ _).seq (h.wl _)).seq ((B).s.supports_passive _ _)
  have v (g) (e : 0 = g) : (B).s.Supports t (z.regrade e).arr := by subst g; exact u
  exact v _ _

lemma swap_ray (a x) {p q} (g : Mat R (B).A p q) {t}
    (ht : (B).S.Bank t) (h : Held M i (tᶜ) g) :
    (B).A.wr (ray M i s x g) a ≫ₐ (B).F.map (step M i s x a q).hom =
      (B).F.map (step M i s x a p).hom ≫ₐ ray M i s (Column.plus x a) g :=
  swap M i s _ _ ht ((Tools.facts M i s).ray_support _ _ h) fun _ hc =>
    (Tools.facts M i s).slide _ _ (supports_into M i x _ hc) h


abbrev right {x y} (f : Ent R (B).A x y) (a) :
    Ent R (B).A (Column.plus x a) (Column.plus y a) := f.whiskR a

lemma swap_edge (a) {x y} (f : Ent R (B).A x y) (p) :
    (B).A.wr (edge M i s f p) a ≫ₐ (B).F.map (step M i s y a p).hom =
      (B).F.map (step M i s x a p).hom ≫ₐ edge M i s (right M i f a) p := by
  obtain ⟨t,ht,h⟩ := (B).s.exists_tiny f.arr
  have b : (B).S.Bank tᶜ := by simpa using (B).S.bank_top.sdiff ht
  apply swap M i s _ _ b ((Tools.facts M i s).support _ _ (by simpa))
  intro c hc
  rw [← (Tools.facts M i s).seq, ← (Tools.facts M i s).seq]
  exact congrArg (edge M i s · p) (Column.into_seq _ _ _ (h.commute hc disjoint_compl_right))

lemma swap_id (a x p) :
    (B).A.wr (edge M i s (Ent.id _ _ x) p) a ≫ₐ (B).F.map (step M i s x a p).hom =
      (B).F.map (step M i s x a p).hom ≫ₐ edge M i s (Ent.id _ _ (Column.plus x a)) p := by
  simp [(Tools.facts M i s).id]

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout
