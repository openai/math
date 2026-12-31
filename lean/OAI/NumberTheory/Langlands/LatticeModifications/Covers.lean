module

public import OAI.NumberTheory.Langlands.LatticeModifications.SupplyGrade

/-! # Literal agreement on a subdeck, and copying carriers, entries, matrices -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac

variable {α : Type} {N C : Ac.{0}} [Tensor N]

def Housed (B : Finset α) (g : α → ℤ) : Prop := ∀ x, x ∉ B → g x = 0

structure Graded.Covers (r r' : Graded N (α → ℤ)) (B : Finset α) : Prop where
  obj {g} : Housed B g → r.v g = r'.v g
  unit : ArrowEq r.unit.hom r'.unit.hom
  mul {x y z} (d : x + y = z) : Housed B x → Housed B y → ArrowEq (r.mul d) (r'.mul d)

namespace Housed
variable {B B' : Finset α} {g h : α → ℤ}

theorem zero (B : Finset α) : Housed B 0 := fun _ _ => rfl

theorem mono (u : Housed B g) (h : B ⊆ B') : Housed B' g :=
  fun x hx => u x fun hx' => hx (h hx')

theorem add (u : Housed B g) (v : Housed B h) : Housed B (g + h) :=
  fun x hx => by simp only [Pi.add_apply, u x hx, v x hx, add_zero]

theorem sub (u : Housed B g) (v : Housed B h) : Housed B (g - h) :=
  fun x hx => by simp only [Pi.sub_apply, u x hx, v x hx, sub_zero]

theorem deg [DecidableEq α] {w : Finset α} (s : w ⊆ B) : Housed B (deg w) :=
  fun x hx => by
    have : x ∉ w := fun h => hx (s h)
    simp [_root_.OAI.NumberTheory.Langlands.LatticeModifications.deg,this]

end Housed


variable {r r' r'' : Graded N (α → ℤ)}
  {F : AF N C} {A : Active F}
  {g h k : α → ℤ} {B B' : Finset α} {X Y Z : N}

namespace Graded.Covers

theorem refl (r : Graded N (α → ℤ)) (B) : r.Covers r B :=
  ⟨fun _ => rfl,.rfl,fun _ _ _ => .rfl⟩

theorem symm (u : r.Covers r' B) : r'.Covers r B :=
  ⟨fun x => (u.obj x).symm,u.unit.symm, fun d x y => (u.mul d x y).symm⟩

theorem trans (u : r.Covers r' B) (v : r'.Covers r'' B) : r.Covers r'' B :=
  ⟨fun x => (u.obj x).trans (v.obj x), u.unit.trans v.unit,
    fun d x y => (u.mul d x y).trans (v.mul d x y)⟩

theorem mono (u : r.Covers r' B) (s : B' ⊆ B) : r.Covers r' B' :=
  ⟨fun x => u.obj (x.mono s), u.unit, fun d x y => u.mul d (x.mono s) (y.mono s)⟩

theorem eta (u : r.Covers r' B) (X) : ArrowEq (r.eta X).hom (r'.eta X).hom :=
  ArrowEq.seq .rfl (ArrowEq.tensor .rfl u.unit)

theorem join (u : r.Covers r' B) (X) (e : g + h = k) (hg : Housed B g) (hh : Housed B h) :
    ArrowEq (r.join X e) (r'.join X e) := by
  unfold Graded.join
  refine ArrowEq.seq ?_ ((u.mul _ hh hg).wl rfl)
  rw [u.obj hg, u.obj hh]
  exact .rfl

end Graded.Covers


/-- Entry twinning: the carried arrow literally agrees, and the grade objects agree. -/
structure Car.Twin (f : Car r A g X Y) (f' : Car r' A g X Y) : Prop where
  obj : r.v g = r'.v g
  arr : ArrowEq f.arr f'.arr

open Classical in
def Car.clone (r' : Graded N (α → ℤ)) (f : Car r A g X Y) : Car r' A g X Y :=
  if h : r.v g = r'.v g then
    .mk (castArrow rfl (by rw [h]) f.arr)
  else 0

namespace Car
variable {f : Car r A g X Y} {f' : Car r' A g X Y}

theorem twin_clone (f : Car r A g X Y) (h : r.v g = r'.v g) :
    f.Twin (f.clone r') := by
  refine ⟨h, ?_⟩
  rw [Car.clone, dite_eq_left h]
  exact (castArrow_arrowEq rfl _ _).symm

namespace Twin

theorem refl (f : Car r A g X Y) : f.Twin f := ⟨rfl,.rfl⟩

theorem symm (t : f.Twin f') : f'.Twin f := ⟨t.obj.symm, t.arr.symm⟩

theorem trans {f'' : Car r'' A g X Y} (t : f.Twin f') (t' : f'.Twin f'') :
    f.Twin f'' :=
  ⟨t.obj.trans t'.obj, t.arr.trans t'.arr⟩

theorem eq {g' : Car r A g X Y} (t : f.Twin g') : f = g' :=
  t.arr.eq

theorem unique {g' : Car r' A g X Y} (t : f.Twin f') (s : f.Twin g') : f' = g' :=
  (t.symm.trans s).eq

theorem clone_eq (t : f.Twin f') : f.clone r' = f' :=
  (twin_clone _ t.obj).unique t


theorem subst (t : f.Twin f') {p : ∀ V : N, Mor (F X) (F (Y ⊗ₒ V)) → Prop}
    (h : p _ f.arr) : p _ f'.arr := by
  have aux : ∀ V (u : Mor (F X) (F (Y ⊗ₒ V))),
      r.v g = V → ArrowEq f.arr u → p V u := by
    rintro _ u rfl a
    exact a.eq ▸ h
  exact aux _ _ t.obj t.arr

theorem zero (o : r.v g = r'.v g) :
    (0 : Car r A g X Y).Twin (0 : Car r' A g X Y) := by
  refine ⟨o, ?_⟩
  change ArrowEq (0 : Mor (F X) (F (Y ⊗ₒ r.v g)))
    (0 : Mor (F X) (F (Y ⊗ₒ r'.v g)))
  rw [o]
  exact .rfl

private theorem arr_add {C : Ac} {X Y Z : C}
    {f g : Mor X Y} {f' g' : Mor X Z}
    (t : ArrowEq f f') (s : ArrowEq g g') : ArrowEq (f+g) (f'+g') := by
  cases t; cases s; exact .rfl

theorem add {f₂ : Car r A g X Y} {f₂' : Car r' A g X Y}
    (t : f.Twin f') (s : f₂.Twin f₂') :
    (f + f₂).Twin (f'+f₂') :=
  ⟨t.obj,arr_add t.arr s.arr⟩

theorem sum {I : Type*} [Fintype I] {x : I → Car r A g X Y} {x' : I → Car r' A g X Y}
    (o : r.v g = r'.v g) (h : ∀ i, (x i).Twin (x' i)) :
    (∑ i, x i).Twin (∑ i, x' i) := by
  classical
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using zero o
  | @insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _).add ih

theorem regrade (t : f.Twin f') (e : g = h) : (f.regrade e).Twin (f'.regrade e) := by
  cases e; exact t

theorem whiskL (t : f.Twin f') (Z : N) :
    (f.whiskL Z).Twin (f'.whiskL Z) := by
  refine ⟨t.obj, ?_⟩
  exact t.subst (p := fun _ v => ArrowEq (f.whiskL Z).arr
    (A.wl Z v ≫ₐ F.map (tAssoc _ _ _).inv)) .rfl

theorem whiskR (t : f.Twin f') (Z : N) :
    (f.whiskR Z).Twin (f'.whiskR Z) := by
  refine ⟨t.obj, ArrowEq.seq .rfl ((t.whiskL Z).arr.seq (.map (.wr .rfl t.obj) F))⟩

theorem act (t : f.Twin f') (u : r.Covers r' B)
    (hh : Housed B h) (hg : Housed B g) (e : h + g = k) :
    ArrowEq (f.act e) (f'.act e) := by
  refine ArrowEq.seq ?_ ((u.join Y e hh hg).map F)
  rw [u.obj hh]
  exact t.subst (p := fun _ v => ArrowEq _ (A.wr v _)) .rfl

theorem thenTo {f₂ : Car r A h Y Z} {f₂' : Car r' A h Y Z}
    (t : f.Twin f') (s : f₂.Twin f₂') (u : r.Covers r' B)
    (hg : Housed B g) (hh : Housed B h) (e : g + h = k) :
    (f.thenTo f₂ e).Twin (f'.thenTo f₂' e) :=
  ⟨u.obj (e ▸ hg.add hh), t.arr.seq (s.act u hg hh e)⟩

variable (A) in
theorem pure (u : r.Covers r' B) (m : Mor (F X) (F Y)) :
    (Car.pure r A m).Twin (Car.pure r' A m) :=
  ⟨u.obj (.zero _), ArrowEq.seq .rfl ((u.eta _).map F)⟩

variable {x y z : Atom N (α → ℤ)}
variable {m : Ent r A x y} {m' : Ent r' A x y}

variable (A) in
theorem ofEq (u : r.Covers r' B) (e : x.g = y.g) (k : Mor (F x.aux) (F y.aux)) :
    Car.Twin (Ent.ofEq r A (x := x) (y := y) e k)
      (Ent.ofEq r' A (x := x) (y := y) e k) :=
  (pure A u k).regrade _

theorem seq {n : Ent r A y z} {n' : Ent r' A y z}
    (t : m.Twin m') (s : n.Twin n') (u : r.Covers r' B)
    (hx : Housed B x.g) (hy : Housed B y.g) (hz : Housed B z.g) :
    (Ent.seq m n).Twin (Ent.seq m' n') :=
  t.thenTo s u (hy.sub hx) (hz.sub hy) _

theorem eval (t : m.Twin m') (u : r.Covers r' B)
    (hx : Housed B x.g) (hy : Housed B y.g) :
    ArrowEq (Ent.eval m) (Ent.eval m') :=
  t.act u hx (hy.sub hx) _

theorem wl (t : m.Twin m') (z) :
    (Ent.wl z m).Twin (Ent.wl z m') :=
  (t.whiskL _).regrade _

theorem wr (t : m.Twin m') (z) :
    (Ent.wr m z).Twin (Ent.wr m' z) :=
  (t.whiskR _).regrade _

end Twin
end Car


def Pkt.Housed (p : Pkt N (α → ℤ)) (B : Finset α) : Prop :=
  ∀ i, _root_.OAI.NumberTheory.Langlands.LatticeModifications.Housed B (p.term i).g

theorem Pkt.Housed.mul {p q : Pkt N (α → ℤ)}
    (hp : p.Housed B) (hq : q.Housed B) :
    (p.mul q).Housed B :=
  fun i => (hp i.1).add (hq i.2)

namespace Mat

variable {p q s : Pkt N (α → ℤ)}

def Twin (m : Mat r A p q) (m' : Mat r' A p q) : Prop :=
  ∀ i j, (m.at i j).Twin (m'.at i j)

def clone (r' : Graded N (α → ℤ)) (m : Mat r A p q) : Mat r' A p q :=
  fun i j => (m.at i j).clone r'

theorem twin_clone (m : Mat r A p q) (u : r.Covers r' B)
    (hp : p.Housed B) (hq : q.Housed B) : m.Twin (m.clone r') :=
  fun i j => (m.at i j).twin_clone (u.obj ((hq j).sub (hp i)))

namespace Twin

variable {m : Mat r A p q} {m' : Mat r' A p q}

theorem refl (m : Mat r A p q) : m.Twin m :=
  fun _ _ => .refl _

theorem symm (t : m.Twin m') : m'.Twin m :=
  fun i j => (t i j).symm

theorem trans {m'' : Mat r'' A p q} (t : m.Twin m') (t' : m'.Twin m'') :
    m.Twin m'' :=
  fun i j => (t i j).trans (t' i j)

theorem eq {n : Mat r A p q} (t : m.Twin n) : m = n :=
  funext fun i => funext fun j => (t i j).eq

theorem clone_eq (t : m.Twin m') : m.clone r' = m' :=
  funext fun i => funext fun j => (t i j).clone_eq

theorem seq {n : Mat r A q s} {n' : Mat r' A q s} (t : m.Twin m') (t' : n.Twin n')
    (u : r.Covers r' B) (hp : p.Housed B) (hq : q.Housed B) (hs : s.Housed B) :
    (m.seq n).Twin (m'.seq n') :=
  fun i k =>
    Car.Twin.sum (u.obj ((hs k).sub (hp i)))
      (fun j => (t i j).seq (t' j k) u (hp i) (hq j) (hs k))

variable (A) in
theorem id (u : r.Covers r' B) (hp : p.Housed B) :
    (Mat.id r A p).Twin (Mat.id r' A p) := by
  intro i j
  unfold Mat.at Mat.id rows onlyAt
  by_cases h : i = j
  · subst j
    rw [dite_eq_left rfl,dite_eq_left rfl]
    exact Car.Twin.ofEq A u _ _
  · rw [dite_eq_right h,dite_eq_right h]
    exact Car.Twin.zero (u.obj ((hp j).sub (hp i)))

theorem wl (t : m.Twin m') (u : r.Covers r' B)
    (hp : p.Housed B) (hq : q.Housed B) (hs : s.Housed B) :
    (Mat.wl s m).Twin (Mat.wl s m') := by
  rintro ⟨k,i⟩ ⟨l,j⟩
  dsimp only [Mat.at,Mat.wl,onlyAt]
  by_cases h : k = l
  · subst l
    rw [dite_eq_left rfl,dite_eq_left rfl]
    exact (t i j).wl _
  · rw [dite_eq_right h,dite_eq_right h]
    exact Car.Twin.zero (u.obj ((hs.mul hq _).sub (hs.mul hp _)))

theorem wr (t : m.Twin m') (u : r.Covers r' B)
    (hp : p.Housed B) (hq : q.Housed B) (hs : s.Housed B) :
    (m.wr s).Twin (m'.wr s) := by
  rintro ⟨i,k⟩ ⟨j,l⟩
  dsimp only [Mat.at,Mat.wr,onlyAt]
  by_cases h : k = l
  · subst l
    rw [dite_eq_left rfl,dite_eq_left rfl]
    exact (t i j).wr _
  · rw [dite_eq_right h,dite_eq_right h]
    exact Car.Twin.zero (u.obj ((hq.mul hs _).sub (hp.mul hs _)))

end Twin
end Mat
end OAI.NumberTheory.Langlands.LatticeModifications
