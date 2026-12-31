module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.PowerRetract
import OAI.NumberTheory.Langlands.StorageCountable
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Attaching a spectator in the stamp slot

This variant of Rollout intertwines whiskering all edges and rays of
the old reader. Proof via the same fresh-column calculation, but this
time with the column inserted in the stamp.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Knot
open scoped Ac
open Supply
open Rollout (edge ray pkg add Held supports_into)

variable {I : Type} (M : Machine I) (i : I)
local notation "B" => M.bench i
local notation "R" => M.R i
local notation "Atom'" => Atom (M.N i) Grade

abbrev wire (s : Atom') (x : Atom') (p : Pkt (M.N i) Grade) :=
  Rollout.w M i (.single s) x p

def edit {s t} (f : Ent R (B).A s t) (x p) : (B).Arr (wire M i s x p) (wire M i t x p) :=
  M.fire i (Mat.wr (Mat.wr (p := .single s) (q := .single t) (fun _ _ => f) (.single x)) p)

section shape
variable (g : Grade) (x : Atom (M.N i) Grade) (p : Pkt (M.N i) Grade)

abbrev Pos := (Unit × Unit) × p.idx

abbrev last (j : Pos M i p) :=
  (M.R i).v (g + x.g + (p.term j.2).g)

abbrev leaf : Apron (M.N i) := ⟨id, _, tLUnit⟩

abbrev apron : Apron (M.N i) :=
  Apron.sum fun j : Pos M i p =>
    (((leaf M i).extend x.aux).extend (p.term j.2).aux).extend (last M i g x p j)

abbrev col {X Y} (u : (B).Arr X Y) (j : Pos M i p) :=
  (B).A.wr ((B).A.wr ((B).A.wr u x.aux) (p.term j.2).aux) (last M i g x p j)

abbrev post (s) (j : Pos M i p) :=
  (B).F.map (M.into i (pkg M i (.single s) x p) j)

end shape

def step (s : Atom') (a x p) :
    IsoA (wire M i s x p ⊗ₒ a) (wire M i (Column.plus s a) x p) :=
  (apron M i s.g x p).step s.aux a

/-- Facts needed from raw matrix calculus. -/
structure Facts : Prop where
  slide_one {s t x y} (f : Ent R (B).A s t) (g : Ent R (B).A x y) (p) {r} :
    (B).s.Supports rᶜ f.arr → (B).s.Supports r g.arr →
    edit M i f x p ≫ₐ edge M i (.single t) g p =
      edge M i (.single s) g p ≫ₐ edit M i f y p
  slide_two {s t} (f : Ent R (B).A s t) (x) {p q} (g : Mat R (B).A p q) {r} :
    (B).s.Supports rᶜ f.arr → Held M i r g →
    edit M i f x p ≫ₐ ray M i (.single t) x g =
      ray M i (.single s) x g ≫ₐ edit M i f x q
  post_add (g x p) {X Y} (u : (B).Arr X Y) (j) :
    post M i x p ⟨g,X⟩ j ≫ₐ edit M i (add M i g u) x p =
      col M i g x p u j ≫ₐ post M i x p ⟨g,Y⟩ j

class Tools : Prop where
  facts : ∀ {I} (M : Machine I) i, Facts M i

variable [Tools]

lemma sees_add (g x p) {X Y} (u : (B).Arr X Y) :
    (apron M i g x p).Sees (B).A u (edit M i (add M i g u) x p) :=
  have base : (leaf M i).Sees (B).A u u := (B).A.wl_unit u
  Apron.sees_sum _ (col M i g x p u)
    (fun _ => ((base.extend _).extend _).extend _) ((Tools.facts M i).post_add g x p u)

variable (s : Atom (M.N i) Grade)

lemma step_in (x p) {a} (f : (B).Arr (tUnit _) a) :
    (B).A.wl (wire M i s x p) f ≫ₐ (B).F.map (step M i s a x p).hom =
      (B).F.map (tRUnit _).hom ≫ₐ edit M i (Column.into (B).A f R s) x p :=
  (sees_add M i s.g x p (Column.add (B).A f s.aux)).enter

private lemma swap (a) {x y p q} (f : (B).Arr (wire M i s x p) (wire M i s y q))
    {r} (hr : (B).S.Tiny r) (hs : (B).s.Supports r f) {g}
    (h : ∀ c : (B).Arr (tUnit _) a, (B).s.Supports rᶜ (Column.into (B).A c R s).arr →
      edit M i (Column.into (B).A c R s) x p ≫ₐ g =
        f ≫ₐ edit M i (Column.into (B).A c R s) y q) :
    (B).A.wr f a ≫ₐ (B).F.map (step M i s a y q).hom =
      (B).F.map (step M i s a x p).hom ≫ₐ g := by
  apply (B).fresh_ext (show (B).S.Bank rᶜ by simpa using (B).S.bank_top.sdiff hr)
  intro c hc
  rw [← raₐ% (hs.commute hc disjoint_compl_right).eq, step_in, raₐ% step_in,
    raₐ% Active.wr_unit, h _ (supports_into M i _ _ hc)]

variable [Rollout.Tools]

lemma swap_ray (a x) {p q} (g : Mat R (B).A p q) :
    (B).A.wr (ray M i (.single s) x g) a ≫ₐ (B).F.map (step M i s a x q).hom =
      (B).F.map (step M i s a x p).hom ≫ₐ ray M i (.single (Column.plus s a)) x g := by
  have z : ∀ᶠ r in (B).S.tails, Held M i r g := Filter.eventually_all.mpr fun _ =>
    Filter.eventually_all.mpr fun _ => (B).s.eventually_supports _
  obtain ⟨r,hr,h⟩ := ((B).S.eventually_tiny.and z).exists
  exact swap M i s _ _ hr ((Rollout.Tools.facts M i _).ray_support _ _ h)
    fun _ hc => (Tools.facts M i).slide_two _ _ _ hc h

lemma swap_edge (a) {x y} (f : Ent R (B).A x y) (p) :
    (B).A.wr (edge M i (.single s) f p) a ≫ₐ (B).F.map (step M i s a y p).hom =
      (B).F.map (step M i s a x p).hom ≫ₐ edge M i (.single (Column.plus s a)) f p := by
  obtain ⟨r,hr,h⟩ := (B).s.exists_tiny f.arr
  exact swap M i s _ _ hr ((Rollout.Tools.facts M i _).support _ _ h)
    fun _ hc => (Tools.facts M i).slide_one _ _ _ hc h

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Knot
