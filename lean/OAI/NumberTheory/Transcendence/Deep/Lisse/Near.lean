module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Geom
public import Mathlib.Data.Fintype.EquivFin

/-!
# Finite refinements and products

Refinement lemmas for concrete sites, including working "near" a chart point.
Finite products of sheaves in the concrete model.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

namespace Site

theorem refine_family (S : Site) {ι : Type*} [Finite ι] {U : ι → S.Obj} {p : S.pt}
    (x : ∀ i, S.ptOver (U i) p) :
    ∃ V y, ∃ f : ∀ i, V ⟶ U i, ∀ i, S.map (f i) p y = x i := by
  classical
  cases nonempty_fintype ι
  suffices h : ∀ t : Finset ι, ∃ V y, ∀ i ∈ t, ∃ f : V ⟶ U i, S.map f p y = x i by
    obtain ⟨V, y, h⟩ := h Finset.univ
    exact ⟨V, y, Classical.skolem.mp (fun i => h i (Finset.mem_univ i))⟩
  intro t
  induction t using Finset.induction with
  | empty => simpa using S.inhabited p
  | @insert i _ _ ih =>
    obtain ⟨V, y, h⟩ := ih
    obtain ⟨W, z, g, f, hg, rfl⟩ := S.refine_pair (x i) y
    refine ⟨W, z, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨g, hg⟩
    obtain ⟨k, hk⟩ := h j hj
    exact ⟨f ≫ k, by simpa⟩

variable {S : Site} {p : S.pt} {U V : S.Obj}
/-- Predicate holds near a point of a chart. -/
abbrev Near (x : S.ptOver U p) (P : ∀ q, S.ptOver U q → Prop) :=
  ∃ (W : S.Obj) (y : S.ptOver W p) (f : W ⟶ U), S.map f p y = x ∧
    ∀ q z, P q (S.map f q z)

namespace Near

variable {x : S.ptOver U p} {P Q : ∀ q, S.ptOver U q → Prop}

theorem of_forall (h : ∀ q z, P q z) : Near x P :=
  ⟨U, x, 𝟙 _, by simp, fun _ _ => h ..⟩

theorem self (hp : Near x P) : P p x := by
  obtain ⟨_, y, _, rfl, h⟩ := hp
  exact h p y

theorem mono (hp : Near x P) (h : ∀ q z, P q z → Q q z) : Near x Q := by
  obtain ⟨_, _, _, e, hp⟩ := hp
  exact ⟨_, _, _, e, fun q z => h _ _ (hp q z)⟩

theorem of_map (f : V ⟶ U) (y : S.ptOver V p)
    (hp : Near y fun q w => P q (S.map f q w)) : Near (S.map f p y) P := by
  obtain ⟨W, z, g, rfl, h⟩ := hp
  exact ⟨W, z, g ≫ f, by simp, by simpa⟩


theorem map (f : V ⟶ U) (y : S.ptOver V p) (hp : Near (S.map f p y) P) :
    Near y (fun q w => P q (S.map f q w)) := by
  obtain ⟨W, z, g, e, h⟩ := hp
  obtain ⟨Z, t, i, j, -, ey, he⟩ := S.refine_square _ _ _ _ e
  exact ⟨Z, t, j, ey, fun q w => by dsimp; rw [← map_comp, ← he, map_comp]; exact h ..⟩

theorem and (hp : Near x P) (hq : Near x Q) : Near x (fun q z => P q z ∧ Q q z) := by
  obtain ⟨W, z, g, rfl, h⟩ := hp
  exact of_map g z ((hq.map g z).mono fun q w hw => ⟨h q w, hw⟩)

theorem all {ι : Type*} [Finite ι] {P : ι → ∀ q, S.ptOver U q → Prop}
    (hp : ∀ i, Near x (P i)) : Near x (fun q z => ∀ i, P i q z) := by
  classical
  cases nonempty_fintype ι
  suffices h : ∀ s : Finset ι, Near x (fun q z => ∀ i ∈ s, P i q z) by simpa using h Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => exact of_forall (by simp)
  | @insert i _ _ ih => simpa using (hp i).and ih

end Near
end Site
namespace Sheets

variable {S : Site} {U : S.Obj}
variable {A : S.pt → Type*} {B : S.pt → Type*} {a : Sheets A} {b : Sheets B}
  {C : S.pt → Type*} {c : Sheets C}

theorem Good.near_eq {p : S.pt} {x : S.ptOver U p} {s t : S.Fam A U}
    (hs : a.Good s) (ht : a.Good t) (e : s p x = t p x) :
    Site.Near x (fun q z => s q z = t q z) :=
  a.local_eq hs ht x e

/-- Binary product. -/
def prod (a : Sheets A) (b : Sheets B) : Sheets (fun p => A p × B p) where
  Good s := a.Good (fun p x => (s p x).1) ∧ b.Good (fun p x => (s p x).2)
  res f _ h := ⟨h.1.res f, h.2.res f⟩
  locality h := by
    choose V y f e g using h
    exact ⟨a.locality (fun p x => ⟨_, _, _, e p x, (g p x).1⟩),
      b.locality (fun p x => ⟨_, _, _, e p x, (g p x).2⟩)⟩
  exists_good := by
    rintro p ⟨u, v⟩
    obtain ⟨U, x, s, hs, rfl⟩ := a.exists_good u
    obtain ⟨V, y, f, rfl, t, ht, rfl⟩ := b.exists_good_over x v
    exact ⟨V, y, fun q z => (s q (S.map f q z), t q z), ⟨hs.res f, ht⟩, rfl⟩
  local_eq hs ht _ x e :=
    Site.Near.mono ((hs.1.near_eq ht.1 (congrArg Prod.fst e)).and
      (hs.2.near_eq ht.2 (congrArg Prod.snd e))) fun _ _ h => Prod.ext h.1 h.2

theorem Good.pair {s : S.Fam A U} {t : S.Fam B U} (hs : a.Good s) (ht : b.Good t) :
    (a.prod b).Good (fun p x => (s p x, t p x)) := ⟨hs, ht⟩

theorem map_fst (a : Sheets A) (b : Sheets B) : (a.prod b).Map a (fun _ => Prod.fst) :=
  fun _ _ h => h.1

theorem map_snd (a : Sheets A) (b : Sheets B) : (a.prod b).Map b (fun _ => Prod.snd) :=
  fun _ _ h => h.2

theorem Map.pair {f : ∀ p, C p → A p} {g : ∀ p, C p → B p}
    (hf : c.Map a f) (hg : c.Map b g) :
    c.Map (a.prod b) (fun p x => (f p x, g p x)) :=
  fun _ _ h => ⟨hf h, hg h⟩

theorem Map₂.uncurry {f : ∀ p, A p → B p → C p} (hf : a.Map₂ b c f) :
    (a.prod b).Map c (fun p x => f p x.1 x.2) := fun _ _ h => hf h.1 h.2

theorem Map.curry {f : ∀ p, A p × B p → C p} (hf : (a.prod b).Map c f) :
    a.Map₂ b c (fun p x y => f p (x, y)) := fun _ _ _ hs ht => hf (hs.pair ht)

instance [∀ p, AddCommGroup (A p)] [∀ p, AddCommGroup (B p)] [a.Additive] [b.Additive] :
    (a.prod b).Additive where
  zero _ := ⟨a.good_zero _, b.good_zero _⟩
  add _ _ _ h g := ⟨h.1.add g.1, h.2.add g.2⟩
  neg _ _ h := ⟨h.1.neg, h.2.neg⟩

variable {ι : Type*} [Finite ι] {D : ι → S.pt → Type*}

/-- Finite product. -/
def pi (d : ∀ i, Sheets (D i)) : Sheets (fun p => ∀ i, D i p) where
  Good s := ∀ i, (d i).Good (fun p x => s p x i)
  res f _ h i := (h i).res f
  locality h i := (d i).locality fun p x => by
    obtain ⟨_, _, _, e, g⟩ := h p x
    exact ⟨_, _, _, e, g i⟩
  exists_good {p} v := by
    choose U x s hs e using fun i => (d i).exists_good (v i)
    obtain ⟨V, y, f, h⟩ := S.refine_family x
    exact ⟨V, y, fun q z i => s i q (S.map (f i) q z), fun i => (hs i).res _,
      funext fun i => by simp only [h, e]⟩
  local_eq hs ht _ _ e :=
    Site.Near.mono (Site.Near.all fun i => (hs i).near_eq (ht i) (congr_fun e i))
      fun _ _ h => funext h

theorem map_eval (d : ∀ i, Sheets (D i)) (i) :
    (pi d).Map (d i) (fun _ x => x i) := fun _ _ h => h i

theorem Map.pi {d : ∀ i, Sheets (D i)} {f : ∀ i p, A p → D i p} (hf : ∀ i, a.Map (d i) (f i)) :
    a.Map (pi d) (fun p v i => f i p v) := fun _ _ h i => hf i h

instance {d : ∀ i, Sheets (D i)} [∀ i p, AddCommGroup (D i p)] [∀ i, (d i).Additive] :
    (pi d).Additive where
  zero _ i := (d i).good_zero _
  add _ _ _ h g i := (h i).add (g i)
  neg _ _ h i := (h i).neg

theorem _root_.OAI.NumberTheory.Transcendence.Geom.pull_prod {R : Site} (f : Geom R S)
    (a : Sheets A) (b : Sheets B) :
    f.pullSheets (a.prod b) = (f.pullSheets a).prod (f.pullSheets b) :=
  eq_of_le ((f.pull_map (map_fst a b)).pair (f.pull_map (map_snd a b)))

theorem _root_.OAI.NumberTheory.Transcendence.Geom.pull_pi {R : Site} (f : Geom R S)
    (d : ∀ i, Sheets (D i)) :
    f.pullSheets (pi d) = pi (fun i => f.pullSheets (d i)) :=
  eq_of_le (Map.pi fun i => f.pull_map (map_eval d i))

end Sheets

end OAI.NumberTheory.Transcendence
