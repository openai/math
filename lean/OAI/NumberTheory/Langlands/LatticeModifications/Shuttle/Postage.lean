module

public import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
public import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Hinge
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MX
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Amber
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.ULPlan.Eventually

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

/-!
## Eye pointwise on matrices
-/

@[expose] public section

namespace Spectres

open scoped Ac

variable {B : Bench} {H : Heart} (e : B.Eye H)
  {G : Type} [AddCommGroup G] {R : Graded B.N G}
  {g h k : G} {X Y : B.N}

def tint : Car R B.A g X Y →+ Car R e.active g X Y where
  toFun f := Car.mk (e.map f.arr)
  map_add' _ _ := e.map_add ..
  map_zero' := e.map_zero ..

lemma regrade (f : Car R B.A g X Y) (u : g = h) :
    tint e (f.regrade u) = (tint e f).regrade u := by cases u; rfl

lemma whiskL (Z) (f : Car R B.A g X Y) :
    tint e (f.whiskL Z) = (tint e f).whiskL Z := by
  change Car.mk (e.map (_ ≫ₐ _)) = _
  rw [e.map_seq, e.map_wl, e.map_passive]
  rfl

lemma whiskR (Z) (f : Car R B.A g X Y) :
    tint e (f.whiskR Z) = (tint e f).whiskR Z := by
  change Car.mk (e.map (_ ≫ₐ _ ≫ₐ _)) = _
  rw [e.map_seq, e.map_seq, e.map_passive, e.map_passive]
  unfold Car.whiskR
  rw [← whiskL]
  rfl

lemma act (f : Car R B.A h X Y) (u : g+h=k) :
    e.map (f.act u) = (tint e f).act u := by
  rw [Car.act, e.map_seq, e.map_wr, e.map_passive]
  rfl

variable {x y z : Atom B.N G}

abbrev shade : Ent R B.A x y →+ Ent R e.active x y :=
  tint e

lemma ofEq (R : Graded B.N G) (u : x.g = y.g) (f) :
    shade e (Ent.ofEq R B.A u f) = Ent.ofEq R e.active u (e.map f) := by
  unfold shade Ent.ofEq
  rw [regrade]
  congr 1
  change Car.mk (e.map (_ ≫ₐ _)) = _
  rw [e.map_seq, e.map_passive]
  rfl

lemma shade_id (R : Graded B.N G) (x) :
    shade e (Ent.id R B.A x) = Ent.id R e.active x := by
  rw [Ent.id, ofEq, e.map_aid]
  rfl

lemma shade_seq (f : Ent R B.A x y) (g : Ent R B.A y z) :
    shade e (f.seq g) = (shade e f).seq (shade e g) := by
  change Car.mk (e.map (_ ≫ₐ _)) = _
  rw [e.map_seq, act]
  rfl

lemma shade_wl (z) (f : Ent R B.A x y) :
    shade e (f.wl z) = (shade e f).wl z := by
  unfold shade Ent.wl
  rw [regrade, whiskL]

lemma shade_wr (z) (f : Ent R B.A x y) :
    shade e (f.wr z) = (shade e f).wr z := by
  unfold shade Ent.wr
  rw [regrade, whiskR]

lemma shade_eval (f : Ent R B.A x y) :
    e.map f.eval = (shade e f).eval := act ..

variable {p q r : Pkt B.N G}

def shadeMat : Mat R B.A p q →+ Mat R e.active p q where
  toFun f i j := shade e (f.at i j)
  map_zero' := Mat.ext fun _ _ => map_zero (shade e)
  map_add' f g := Mat.ext fun i j => map_add (shade e) (f.at i j) (g.at i j)

lemma at_entry (f : Mat R B.A p q) (i j) :
    (shadeMat e f).at i j = shade e (f.at i j) := rfl

lemma id (R : Graded B.N G) (p) :
    shadeMat e (Mat.id R B.A p) = Mat.id R e.active p := by
  apply Mat.ext; intro i j
  rw [at_entry]
  obtain rfl|h := eq_or_ne i j
  · rw [Mat.id_same, Mat.id_same, shade_id]
  rw [Mat.id_ne (h := h), Mat.id_ne (h := h), map_zero]

set_option backward.isDefEq.respectTransparency.types false in
lemma seq (f : Mat R B.A p q) (g : Mat R B.A q r) :
    shadeMat e (f.seq g) = (shadeMat e f).seq (shadeMat e g) := by
  apply Mat.ext; intro i j
  simp only [at_entry, Mat.seq_at, map_sum, shade_seq]

lemma wl (f : Mat R B.A p q) (r) :
    shadeMat e (f.wl r) = (shadeMat e f).wl r := by
  apply Mat.ext; rintro ⟨k,i⟩ ⟨l,j⟩
  rw [at_entry]
  obtain rfl|h := eq_or_ne k l
  · rw [Mat.wl_same, Mat.wl_same, at_entry, shade_wl]
  rw [Mat.wl_ne _ _ _ _ h, Mat.wl_ne _ _ _ _ h, map_zero]

lemma wr (f : Mat R B.A p q) (r) :
    shadeMat e (f.wr r) = (shadeMat e f).wr r := by
  apply Mat.ext; rintro ⟨i,k⟩ ⟨j,l⟩
  rw [at_entry]
  obtain rfl|h := eq_or_ne k l
  · rw [Mat.wr_same, Mat.wr_same, at_entry, shade_wr]
  rw [Mat.wr_ne _ _ _ _ h, Mat.wr_ne _ _ _ _ h, map_zero]

end Spectres

end

/-!
## Posting a raw arrow by a through matrix

Spectres.tint → masked viewing. Yearly correspondence with Raw living in the viewed categories.
-/

@[expose] public section

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I} {U : UFrame I} (v : Viewer M)
  {p q r : Batch M.N}

abbrev ViewMat (p q : Batch M.N) (i : I) :=
  Mat (M.R i) (v.lamp i).eye.active (p i) (q i)

/-- Viewer matrix induced by through MX. -/
def flood (f : MX M p q) (i : I) : ViewMat v p q i :=
  Spectres.shadeMat (v.lamp i).eye (f.val i (v.mask i))

lemma flood_zero (i) : flood v (0 : MX M p q) i = 0 := map_zero _

lemma flood_add (f g : MX M p q) (i) :
    flood v (f+g) i = flood v f i + flood v g i := map_add _ _ _

lemma flood_id (i) : flood v (MX.id M p) i = Mat.id _ _ _ := Spectres.id ..

lemma flood_seq (f : MX M p q) (g : MX M q r) (i) :
    flood v (f.seq g) i = (flood v f i).seq (flood v g i) := Spectres.seq ..

lemma flood_wl (f : MX M p q) (r) (i) :
    flood v (f.wl r) i = (flood v f i).wl (r i) := Spectres.wl ..

lemma flood_wr (f : MX M p q) (r) (i) :
    flood v (f.wr r) i = (flood v f i).wr (r i) := Spectres.wr ..

lemma flood_same {f g : MX M p q} (s : f.Same U g) :
    ∀ᶠ i in U.f, flood v f i = flood v g i := by
  filter_upwards [s] with i h
  rw [flood, flood, h]

private lemma map_sum {B : Bench} {K : Heart} (e : B.Eye K) {X Y}
    {α : Type} [Fintype α] (f : α → B.Arr X Y) :
    e.map (∑ i, f i) = ∑ i, e.map (f i) :=
  let m : B.Arr X Y →+ Mor _ _ := ⟨⟨e.map, e.map_zero ..⟩, e.map_add⟩
  _root_.map_sum m f _

variable {v}

lemma flood_map {f g : MX M p q} {i} (h : flood v f i = flood v g i) :
    v.map f i = v.map g i := by
  simp only [Viewer.map, MX.glow, MX.fire, Machine.fire, map_sum, Bench.Eye.map_seq,
    Spectres.shade_eval, ← Spectres.at_entry]
  unfold flood at h
  rw [h]

open _root_.CategoryTheory

variable {z : Region M} {P : Grain M.N → Prop}
  {a b c : Yard U v z P}

abbrev Yard.box (a : Yard U v z P) := a.grain.box

/-- Singleton viewer matrix of a raw arrow; compare only eventually. -/
def Yard.beam (x : a ⟶ b) (i : I) : ViewMat v a.box b.box i :=
  fun _ _ => year x i

lemma beam_ext {x y : a ⟶ b} (h : ∀ᶠ i in U.f, Yard.beam x i = Yard.beam y i) :
    x = y :=
  Yard.year_ext (h.mono fun _ e => congrArg (fun m => m.at () ()) e)

open Yard

lemma beam_id (a : Yard U v z P) :
    ∀ᶠ i in U.f, beam (𝟙 a) i = Mat.id _ _ _ := by
  filter_upwards [year_id a] with i h
  apply Mat.ext
  rintro ⟨⟩ ⟨⟩
  erw [Mat.id_same]
  exact h

lemma beam_zero (a b : Yard U v z P) :
    ∀ᶠ i in U.f, beam (0 : a ⟶ b) i = 0 :=
  (year_zero a b).mono fun _ h => Mat.ext fun _ _ => h

lemma beam_add (x y : a ⟶ b) :
    ∀ᶠ i in U.f, beam (x+y) i = beam x i + beam y i :=
  (year_add x y).mono fun _ h => Mat.ext fun _ _ => h

lemma beam_seq (x : a ⟶ b) (y : b ⟶ c) :
    ∀ᶠ i in U.f, beam (x ≫ y) i = (beam x i).seq (beam y i) := by
  filter_upwards [year_comp x y] with i h
  apply Mat.ext
  intro j k
  rw [Mat.seq_at]
  symm
  refine (Fintype.sum_eq_single (α := (b.box i).idx.el) () ?_).trans h.symm
  rintro ⟨⟩ n
  exact (n rfl).elim

/-- MX realizes the given raw arrow in viewer. -/
def Posted (x : a ⟶ b) (f : MX M a.box b.box) : Prop :=
  ∀ᶠ i in U.f, flood v f i = beam x i

namespace Posted

lemma id (a : Yard U v z P) : Posted (𝟙 a) (MX.id _ _) :=
  (beam_id a).mono fun _ h => (flood_id ..).trans h.symm

lemma zero (a b : Yard U v z P) : Posted (0 : a ⟶ b) 0 :=
  (beam_zero a b).mono fun _ h => (flood_zero ..).trans h.symm

lemma add {x y : a ⟶ b} {f g} (h : Posted x f) (j : Posted y g) :
    Posted (x+y) (f+g) := by
  filter_upwards [h, j, beam_add x y] with i r s e
  rw [flood_add, r, s, e]

lemma seq {x : a ⟶ b} {y : b ⟶ c} {f g} (h : Posted x f) (j : Posted y g) :
    Posted (x ≫ y) (f.seq g) := by
  filter_upwards [h, j, beam_seq x y] with i r s e
  rw [flood_seq, r, s, e]

lemma agree {x : a ⟶ b} {f g} (h : Posted x f) (j : Posted x g) :
    ∀ᶠ i in U.f, flood v f i = flood v g i :=
  (h.and j).mono fun _ k => k.1.trans k.2.symm

variable {H : Hedge M} {a b : Yard H.st.U v H.region P}

lemma edge (e : H.Arrow a.grain b.grain) :
    Posted (catchEdge a b e) e.shoot.mx :=
  (yearCatch (a := a) (b := b) e).mono fun _ h => Mat.ext fun _ _ => h.symm

lemma exists_mx (h : Hinged H v) (x : a ⟶ b) :
    ∃ f, Posted x f := by
  by_cases e : x = 0
  · exact e.symm ▸ ⟨_, zero a b⟩
  obtain ⟨g,rfl⟩ := h.onto (forward e) x
  exact ⟨_, edge g⟩

end Posted

end

/-!
## Glass cards

Bare reader independent of tagging. On all bounded plates functorial even without legality.
-/

@[expose] public section

open Supply PIT Filter
open scoped Ac

variable {I : Type} [Serre.Available.{0}]

section Total

variable {U : UFrame I} {C : I → Ac.{0}} [∀ i, Abel (C i)] {P : ULPlan U C}
  {X Y Z : ∀ i, C i}

lemma total_ae {f g : ∀ i, Mor (X i) (Y i)}
    (h : ∀ᶠ i in U.f, f i = g i) : P.totalMap X Y f = P.totalMap X Y g := by
  unfold ULPlan.totalMap
  split
  · rw [P.map_congr_ae _ _ h]
  · rfl

lemma total_add (f g : ∀ i, Mor (X i) (Y i)) :
    P.totalMap X Y (fun i => f i + g i) = P.totalMap X Y f + P.totalMap X Y g := by
  unfold ULPlan.totalMap
  split
  · rw [P.map_add, Mor.add_seq, Mor.seq_add]
  · rw [zero_add]

lemma total_aid (x : P.ok X) : P.totalMap X X (fun _ => aid _) = aid _ := by
  rw [ULPlan.totalMap, dite_eq_left (And.intro x x), show P.map (P.obj X x) (P.obj X x)
    (fun i => aid (X i)) = aid _ from P.map_aid _]
  simp

lemma total_seq (x : P.ok X) (y : P.ok Y) (z : P.ok Z)
    (f : ∀ i, Mor (X i) (Y i)) (g : ∀ i, Mor (Y i) (Z i)) :
    P.totalMap X Z (fun i => f i ≫ₐ g i) =
      P.totalMap X Y f ≫ₐ P.totalMap Y Z g := by
  unfold ULPlan.totalMap
  rw [dite_eq_left (And.intro x z), dite_eq_left (And.intro x y), dite_eq_left (And.intro y z),
    P.map_seq _ (P.obj Y y)]
  simp [Mor.seq_assoc]

end Total

variable (U : UFrame I) {M : Machine I} (v : Viewer M)
  {p q r : Batch M.N}

abbrev CardOK (p : Batch M.N) : Prop :=
  (U.ranked _).ok (v.obj p)

abbrev card (p : Batch M.N) := (U.ranked _).totalObj (v.obj p)

/-- Viewer reading on packet totals; respects composition on CardOK endpoints. -/
abbrev postmark (f : MX M p q) : Mor (card U v p) (card U v q) :=
  (U.ranked _).totalMap _ _ (v.map f)

variable {U v}

lemma postmark_congr {f g : MX M p q}
    (h : ∀ᶠ i in U.f, flood v f i = flood v g i) :
    postmark U v f = postmark U v g :=
  total_ae (h.mono fun _ => flood_map)

lemma postmark_same {f g : MX M p q} (h : f.Same U g) :
    postmark U v f = postmark U v g :=
  postmark_congr (flood_same _ h)

lemma postmark_id (h : CardOK U v p) : postmark U v (MX.id _ p) = aid _ := by
  rw [postmark, funext (v.map_id p)]
  exact total_aid h

lemma postmark_seq (x : CardOK U v p) (y : CardOK U v q) (z : CardOK U v r)
    (f : MX M p q) (g : MX M q r) :
    postmark U v (f.seq g) = postmark U v f ≫ₐ postmark U v g := by
  rw [postmark, funext (v.map_seq f g)]
  exact total_seq x y z _ _

lemma postmark_add (f g : MX M p q) : postmark U v (f+g) = postmark U v f + postmark U v g := by
  rw [postmark, funext (v.map_add f g)]
  exact total_add _ _

lemma postmark_zero : postmark U v (0 : MX M p q) = 0 := by
  apply add_right_cancel (b := postmark U v (0 : MX M p q))
  rw [← postmark_add, zero_add, zero_add]

end

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
