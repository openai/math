module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Invoice
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Tab

/-! # Turning invoices into draft scripts -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion

universe u
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  [Finite σ]
  {C : City.{u} S σ T} [C.Flourishes] {i j : C.Site}

variable {z t d : i.Q.Pixel} {n : ℕ} {x : i.X.K}

def Draft (z : i.Q.Pixel) (n) (x : i.X.K) :=
  ∃ s, i.w.Matches s n x ∧ ∃ e, z.set = i.Q.extent e ∧ Bound i s n e

namespace Draft

lemma void (a : z.set = ∅) : Draft z n x :=
  ⟨[],fun _ _ h => (by cases h),0,a.trans i.healthy.extent_zero.symm,.null⟩

omit [Finite σ] in
lemma extent_add (g : Pairing z t d) {a b}
    (p : t.set = i.Q.extent a) (q : d.set = i.Q.extent b) :
    z.set = i.Q.extent (a+b) := by
  rw [i.healthy.extent_add,← p,← q]
  exact Set.Subset.antisymm g.cover (Set.union_subset g.left g.right)

lemma join (g : Pairing z t d) (p : Draft t n x) (q : Draft d n x) :
    Draft z n x := by
  obtain ⟨r,u,b,v,w⟩ := p
  obtain ⟨s,m,c,h,k⟩ := q
  exact ⟨r ++ s, fun _ _ l => (List.mem_append.mp l).elim (fun h => u h) (fun h => m h), _, extent_add g v h,
    (w.extend (List.subset_append_left _ _)).add (k.extend (List.subset_append_right _ _))⟩

lemma charge (g : Pairing z t d) {e} (a : t.set = i.Q.extent e)
    (c : Chip (purse True i d) t ((i.far t).kPull x))
    (q : Draft d n x) : Draft z n x := by
  obtain ⟨p,⟨_,u⟩,k⟩ := c.tabbed n
  obtain ⟨s,m,b,v,w⟩ := q
  let r := (e,p)::s
  have bnd : Bound i r n b := w.extend (fun _ h => List.mem_cons_of_mem _ h)
  refine ⟨r,?_,_,extent_add g a v,Desk.Binder.add ?_ bnd⟩
  · intro f Q h
    rcases List.mem_cons.mp h with h|h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      change i.view.MatchOn _ _ (i.Q.extent _) _ _
      rw [← a]
      rw [Site.far,Node.Map.kPull_trans] at k
      exact Node.matchOn_of_red k
    · exact m h
  · refine Desk.Binder.wholesale (t:=coins True i d)
      (.leaf List.mem_cons_self u) ?_
    intro _ h
    exact ⟨h.2 trivial,bnd.mono (dom.mpr (v ▸ h.1))⟩

end Draft

omit [Finite σ] in
lemma restrict_send {x} (f : C.Road i j) {y}
    (e : f.send z x = (j.far _).kPull y)
    (k : t ≤ z) : f.send t (zoomK k x) = (j.far _).kPull y := by
  erw [← f.zoom_send k (Set.preimage_mono k),e,zoomK,
    ← Node.Map.kPull_trans,Site.zoom_far]

lemma Invoice.draw [GD.FloorAPI R.k] {x} (h : Invoice True z x) (n : ℕ) :
    Later i (fun j (f : C.Road i j) =>
      ∀ y, f.send z x = (Site.far _ (f.pixel z) |>.kPull y) → Draft (f.pixel z) n y) := by
  induction h with
  | void e =>
    exact .always fun _ _ _ _ => .void (by rw [GD.Pixel.set_pull,e]; rfl)
  | cover p _ _ a b =>
    exact (a.and b).mono fun _ f g _ e => .join (p.pull f)
      (g.1 _ (restrict_send f e p.left))
      (g.2 _ (restrict_send f e p.right))
  | @pay _ t _ p _ c _ b =>
    refine ((later_pixel t).and b).mono ?_
    rintro _ (f : C.Road _ _) ⟨⟨_,a⟩,g⟩ _ e
    refine .charge (p.pull f) a ?_ (g _ (restrict_send f e p.right))
    rw [← restrict_send f e p.left]
    exact c.pull (f.purse_pays le_rfl) le_rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
