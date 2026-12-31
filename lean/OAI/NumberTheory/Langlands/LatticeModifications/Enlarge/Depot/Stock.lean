module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Gesso
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Twinned
import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Total

/-!
# Readdressing for stock annual arrows

Suppose the edges can carry arbitrary annual sequences, subject to label
and eventual cover conditions, including identity edges. Then if two
vertices agree in label and eventually in annual address, we can move
edges between them.

This is purely at the display level: no validity assumed.
Since duplicates hit even fallbacks for out-of-bounds values synchronously,
no liveness condition needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open DG _root_.CategoryTheory Filter
open scoped Ac

/-- Stock of possible edges for annual displays. -/
structure Depot (I ι L : Type) [Preorder L] where
  U : UFrame I
  H : I → Heart
  test : Test ι
  year : I → Graph
  cover (i) {a b} : (year i).edge a b → Prop
  spare (i) (a b) : Nonempty ((year i).edge a b)
  read (i) (p : test.Packet) : (year i).Rep (H i).C
  unit (i) (a) : ∃ f : (year i).edge a a, cover i f ∧ ∀ p, (read i p).map f = 𝟙 _
  seed : Graph
  atYear (i) : seed.Map (year i)
  label : seed.Obj → L
  le {x y} (e : seed.edge x y) : label x ≤ label y
  authorized {x y} (e : seed.edge x y) : ∀ᶠ i in U.f, cover i ((atYear i).map e)
  /-- Any such annual sequence is carried by an edge. -/
  stocked {x y} (f : ∀ i, (year i).edge ((atYear i).obj x) ((atYear i).obj y)) :
    label x ≤ label y → (∀ᶠ i in U.f, cover i (f i)) →
      ∃ e : seed.edge x y, ∀ i, (atYear i).map e = f i
  live : seed.Obj → test.Packet → Prop
  amap (x) {p q : test.Packet} (f : p ⟶ q) (i) :
    Mor ((read i p).obj ((atYear i).obj x)) ((read i q).obj ((atYear i).obj x))

namespace Depot

variable {I ι L : Type} [Preorder L] (d : Depot I ι L)

abbrev loc (i) (x) := (d.atYear i).obj x

abbrev display : Gesso I ι where
  U := d.U
  H := d.H
  test := d.test
  seed := d.seed
  live := d.live
  obj x p i := (d.read i p).obj (d.loc i x)
  map := d.amap
  stroke e p i := (d.read i p).map ((d.atYear i).map e)

variable {x x' y y' : d.seed.Obj}

/-- Produce an edge meeting yearly conditions. -/
private theorem supply (P : ∀ i, (d.year i).edge (d.loc i x) (d.loc i y) → Prop)
    (l : d.label x ≤ d.label y)
    (h : ∀ᶠ i in d.U.f, ∃ a, d.cover i a ∧ P i a) :
    ∃ e : d.seed.edge x y, ∀ᶠ i in d.U.f, P i ((d.atYear i).map e) := by
  let f i := @Classical.epsilon _ (d.spare i _ _) (fun a => d.cover i a ∧ P i a)
  have t : ∀ᶠ i in d.U.f, d.cover i (f i) ∧ P i (f i) :=
    h.mono fun _ a => Classical.epsilon_spec a
  obtain ⟨e,k⟩ := d.stocked f l (t.mono fun _ a => a.1)
  exact ⟨e,t.mono fun i a => by rw [k]; exact a.2⟩

section
variable {i : I} {a b c w : (d.year i).Obj}

private def Step (f : (d.year i).edge a b) :=
  ∃ h : a = b, ∀ p, (d.read i p).map f = eqToHom (congrArg (d.read i p).obj h)

private theorem one (h : a = b) :
    ∃ f : (d.year i).edge a b, d.cover i f ∧ d.Step f := by
  subst b
  obtain ⟨f,k,t⟩ := d.unit i a
  exact ⟨f,k,rfl,t⟩

private theorem back {f : (d.year i).edge a b} {g : (d.year i).edge b a}
    (h : d.Step f) (k : d.Step g) (p) :
    (d.read i p).map f ≫ (d.read i p).map g = 𝟙 _ := by
  obtain ⟨rfl,h⟩ := h
  obtain ⟨_,k⟩ := k
  simp [h,k]

private theorem move {s : (d.year i).edge a b} {t : (d.year i).edge c w}
    (h : d.Step s) (k : d.Step t) {f : (d.year i).edge a c} (e : d.cover i f) :
    ∃ g : (d.year i).edge b w, d.cover i g ∧ ∀ p,
      (d.read i p).map f ≫ (d.read i p).map t =
        (d.read i p).map s ≫ (d.read i p).map g := by
  obtain ⟨rfl,h⟩ := h
  obtain ⟨rfl,k⟩ := k
  exact ⟨f,e,fun _ => by simp [h,k]⟩

end

private theorem sync {p} (h : ∀ᶠ i in d.U.f, d.loc i x = d.loc i y) :
    d.display.plan.ok (d.display.obj x p) → d.display.plan.ok (d.display.obj y p) := by
  rintro ⟨b,t⟩
  refine ⟨b,?_⟩
  filter_upwards [h,t] with i e g
  change len (d.H i).C ((d.read i p).obj (d.loc i y)) ≤ b
  rw [← e]
  exact g

variable [Serre.Available.{0}]

theorem twinned {r : d.seed.Obj → d.seed.Obj → Prop}
    (label : ∀ ⦃x y⦄, r x y → d.label x = d.label y)
    (loc : ∀ ⦃x y⦄, r x y → ∀ᶠ i in d.U.f, d.loc i x = d.loc i y) :
    Twinned d.display.studio.roll r := by
  have aux {x y} (h : r x y) :
      ∃ e : d.seed.edge x y, ∀ᶠ i in d.U.f, d.Step ((d.atYear i).map e) :=
    d.supply (fun _ => d.Step) (label h).le ((loc h).mono fun _ => d.one)
  choose step hstep using @aux
  let g := d.display
  let paint {x y} (f : d.seed.edge x y) (p) :=
    g.plan.totalMap _ _ (g.stroke f p)
  refine ⟨fun h => step h, ?_, ?_⟩
  · intro x y h k p
    change paint _ p ≫ₐ paint _ p = aid _
    rw [total_seq _ _ _ (fun a _ => d.sync (loc h) a), ← total_id]
    exact total_congr _ (((hstep h).and (hstep k)).mono fun _ a => d.back a.1 a.2 p)
  · intro x x' y y' h k f
    have l : d.label x' ≤ d.label y' := (label h).ge.trans ((d.le f).trans (label k).le)
    obtain ⟨f',hf⟩ := d.supply
      (fun i z => ∀ p, g.stroke f p i ≫ₐ g.stroke (step k) p i =
        g.stroke (step h) p i ≫ₐ (d.read i p).map z)
      l (by
        filter_upwards [hstep h,hstep k,d.authorized f] with i a b c using d.move a b c)
    refine ⟨f',fun p => ?_⟩
    change paint _ p ≫ₐ paint _ p = paint _ p ≫ₐ paint _ p
    rw [total_seq _ _ _ (fun _ b => d.sync ((loc k).mono fun _ => Eq.symm) b),
      total_seq _ _ _ (fun a _ => d.sync (loc h) a)]
    exact total_congr _ (hf.mono fun _ e => e p)

end Depot

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
