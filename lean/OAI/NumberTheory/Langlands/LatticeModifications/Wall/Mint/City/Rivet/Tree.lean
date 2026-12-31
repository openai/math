module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive.Yard
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion.Divide
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Request
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Mask

/-!
# Splitting along an invoice

At this stage, no denominators or choices of total lift are needed; we do
the splitting just with the depths of the vertical stamps and the ink on
the special fibre.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Rivet
open _root_.CategoryTheory AG Space Node.Rive Counter Battalion

universe u
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  {C : City.{u} S σ T} {i j : C.Site}

/-- A depth can be paid if it is a sum of depths on each of which the ink
is represented by chip expressions. -/
inductive Claim (l : Ink i.view) : i.Q.E → Prop
  | leaf {d} {z : i.Q.Pixel} (h : z.set ⊆ l.lining.supp)
    (m : i.Q.extent d ⊆ z.set) (c : Chip ⊤ z (l.read h)) : Claim l d
  | add {d e} : Claim l d → Claim l e → Claim l (d+e)

lemma claim_agree {X : Node R.k} (l : Ink X) {u v : Node.Map i.view X} (r : u.Agrees v)
    {d} (a : Claim (l.pull u) d) : Claim (l.pull v) d := by
  induction a with
  | add _ _ t w => exact t.add w
  | @leaf _ z h m c =>
    have g := h.trans (agree_stamp r l.lining).supp.subset
    refine .leaf g m ?_
    have e : (l.pull u).read h = (l.pull v).read g := l.agree (agree_pre r _)
    rwa [← e]

variable {l : Ink i.view}
variable [C.Flourishes] {z z' : i.Q.Pixel}

lemma lining_pull (h : z.set ⊆ l.lining.supp) (f : C.Road i j) :
    (f.pixel z).set ⊆ (l.pull f.eye).lining.supp := by
  change _ ⊆ (l.lining.pull f.eye.map).supp
  rw [EStamp.pull_supp]
  exact Set.preimage_mono h

lemma read_send (h : z.set ⊆ l.lining.supp) (f : C.Road i j) :
    f.send z (l.read h) = (l.pull f.eye).read (lining_pull h f) := by
  rw [Road.send, Ink.read, l.nat]
  exact l.agree (agree_refl _)

omit [C.Flourishes] in
lemma read_zoom (h : z.set ⊆ l.lining.supp) (a : z' ≤ z) :
    zoomK a (l.read h) = l.read (Set.Subset.trans a h) := by
  rw [zoomK, Ink.read, l.nat]
  exact l.agree (agree_refl _)

variable [Finite σ]

/-- The inductive invariant: given a depth within this piece (at any later
site), can move to have a claim for it. So for a cover, first split the
depth between the two pieces, then pay for each. -/
def Forest (l : Ink i.view) (z : i.Q.Pixel) :=
  ∀ ⦃j⦄ (f : C.Road i j) (d : j.Q.E), j.Q.extent d ⊆ (f.pixel z).set →
    Later j (fun _ (g : C.Road _ _) => Claim (l.pull (f.follow g).eye) (g.depth d))

lemma forest_chip (h : z.set ⊆ l.lining.supp) {W} (c : Chip W z (l.read h)) :
    Forest l z := by
  intro j f d m
  refine .always ?_
  intro k (g : C.Road _ _)
  refine .leaf (lining_pull h (f.follow g)) ?_ ?_
  · rw [Road.follow, g.comp_pixel,g.extent_depth]
    exact Set.preimage_mono m
  · rw [← read_send]
    exact c.pull (V := ⊤) (f := f.follow g) (fun _ _ => Submodule.mem_top) le_rfl

variable [GD.FloorAPI R.k]

lemma forest_cover {z₁ z₂} (p : Pairing z z₁ z₂)
    (a : Forest l z₁) (b : Forest l z₂) : Forest l z := by
  intro j f d m
  refine (later_divide_pixel (m.trans (p.pull f).cover)).bind ?_
  rintro k (g : C.Road _ _) ⟨x,y,e,mx,my⟩
  have d := a (f.follow g) x (by rw [Road.follow,g.comp_pixel]; exact mx)
  have d' := b (f.follow g) y (by rw [Road.follow,g.comp_pixel]; exact my)
  refine (d.and d').mono ?_
  rintro _ v ⟨l₁,l₂⟩
  rw [v.comp_depth,e,map_add]
  exact l₁.add l₂

variable [Node.EmptyK R.k]

lemma forest_invoice {m x} (a : Invoice m z x)
    (h : z.set ⊆ l.lining.supp) (e : x = l.read h) :
    Forest l z := by
  induction a with
  | @void z _ q =>
    refine forest_chip (W := ⊤) h ?_
    have d : (i.spot z).cap = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x _ => q.subset (z.mem x)
    rw [Node.EmptyK.vanish _ d (l.read h)]
    exact .zero
  | cover p _ _ a b =>
    subst_vars
    exact forest_cover p (a _ (read_zoom h _)) (b _ (read_zoom h _))
  | pay p c _ b =>
    subst_vars
    rw [read_zoom] at c
    exact forest_cover p (forest_chip _ c) (b _ (read_zoom h _))

lemma get_claim {m} (h : z.set ⊆ l.lining.supp) (a : Ask m z (l.read h))
    {d} (u : i.Q.extent d ⊆ z.set) :
    ∃ j, ∃ f : C.Road i j, Claim (l.pull f.eye) (f.depth d) := by
  obtain ⟨j,f,v⟩ := a.some
  have b := forest_invoice v (lining_pull h f) (read_send h f)
  have r := b (.id j) (f.depth d) (by rw [Move.id_pixel,f.extent_depth]; exact Set.preimage_mono u)
  obtain ⟨k,g,w⟩ := r.some
  refine ⟨k,g.comp f,?_⟩
  rw [g.comp_depth]
  exact w

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Rivet
