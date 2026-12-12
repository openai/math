module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamSpreadSpec

/-! # Base-change compatibility for the measuring line -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
variable {f : R →+* R'} {g : R' →+* R''} {u : R →+* R''}

namespace MeasuringChart.Cast

variable {S S' S'' : Scheme.{0}}
variable {s : S ⟶ Sp R} {s' : S' ⟶ Sp R'} {s'' : S'' ⟶ Sp R''}
variable {D : S.IdealSheafData} {D' : S'.IdealSheafData} {D'' : S''.IdealSheafData}
variable {c : MeasuringChart s D} {c' : MeasuringChart s' D'} {c'' : MeasuringChart s'' D''}
variable {k : S' ⟶ S} {l : S'' ⟶ S'} {m : S'' ⟶ S}

lemma refl (c : MeasuringChart s D) : c.Cast (RingHom.id R) (𝟙 S) c where
  d_map := by simp
  over := by simp

lemma comp (h : c''.Cast g l c') (h' : c'.Cast f k c) :
    c''.Cast (g.comp f) (l ≫ k) c where
  d_map := by rw [← Polynomial.map_map, h'.d_map, h.d_map]
  over := by
    rw [← mapRingHom_comp, Sp.map_comp, Category.assoc, h'.over, ← Category.assoc, h.over,
      Category.assoc]

lemma factor (h : c''.Cast u m c) (h' : c'.Cast f k c)
    (sq : IsPullback k s' s (Sp.map f))
    (e : g.comp f = u) (ls : l ≫ s' = s'' ≫ Sp.map g) (lk : l ≫ k = m) :
    c''.Cast g l c' where
  d_map := by rw [← h'.d_map, Polynomial.map_map, e, h.d_map]
  over := by
    apply sq.hom_ext
    · rw [Category.assoc, ← h'.over, ← Category.assoc, ← Sp.map_comp, mapRingHom_comp,
        e, h.over, Category.assoc, lk]
    · rw [Category.assoc, c'.over, Category.assoc, ls, ← Category.assoc, c''.over,
        ← Sp.map_comp, ← Sp.map_comp]
      congr 1
      ext
      simp

end MeasuringChart.Cast

namespace LineGeometry.Cart

variable {L : LineGeometry R} {L' : LineGeometry R'} {L'' : LineGeometry R''}

@[ext] lemma ext {a b : Cart f L' L} (h : a.hom = b.hom) : a = b := by
  cases a; cases b; cases h; rfl

@[reassoc (attr := simp)] lemma over (a : Cart f L' L) :
    a.hom ≫ L.s = L'.s ≫ Sp.map f :=
  a.pb.w

@[simps] def id (L : LineGeometry R) : Cart (RingHom.id R) L L where
  hom := 𝟙 _
  pb := by rw [Sp.map_id]; exact IsPullback.of_horiz_isIso (by simp)
  comap := by simp
  aff := .refl _
  inv := .refl _

@[simps] def comp (a : Cart g L'' L') (b : Cart f L' L) : Cart (g.comp f) L'' L where
  hom := a.hom ≫ b.hom
  pb := by rw [Sp.map_comp]; exact a.pb.paste_horiz b.pb
  comap := by rw [Scheme.IdealSheafData.comap_comp, b.comap, a.comap]
  aff := a.aff.comp b.aff
  inv := a.inv.comp b.inv

@[simps] def cast (a : Cart f L' L) {f' : R →+* R'} (e : f = f') : Cart f' L' L where
  hom := a.hom
  pb := e ▸ a.pb
  comap := a.comap
  aff := e ▸ a.aff
  inv := e ▸ a.inv

variable (a : Cart u L'' L) (b : Cart f L' L) (g : R' →+* R'')

def factor (e : g.comp f = u) : Cart g L'' L' where
  hom := b.pb.lift a.hom (L''.s ≫ Sp.map g)
    (by rw [a.over, Category.assoc, ← Sp.map_comp, e])
  pb := by
    refine IsPullback.of_right ?_ (b.pb.lift_snd ..) b.pb
    rw [b.pb.lift_fst, ← Sp.map_comp, e]
    exact a.pb
  comap := by rw [← b.comap, ← Scheme.IdealSheafData.comap_comp, b.pb.lift_fst, a.comap]
  aff := a.aff.factor b.aff b.pb e (b.pb.lift_snd ..) (b.pb.lift_fst ..)
  inv := a.inv.factor b.inv b.pb e (b.pb.lift_snd ..) (b.pb.lift_fst ..)

@[reassoc (attr := simp)] lemma factor_hom (e : g.comp f = u) :
    (a.factor b g e).hom ≫ b.hom = a.hom :=
  b.pb.lift_fst ..

@[simp] lemma factor_comp (e : g.comp f = u) :
    (a.factor b g e).comp b = a.cast e.symm :=
  ext (factor_hom ..)

end LineGeometry.Cart

namespace NcfLine.Cart

variable {J ι : Type} [SmallCategory J] [Fintype ι]
variable {C : NcfLine J ι R} {C' : NcfLine J ι R'} {C'' : NcfLine J ι R''}

@[ext] lemma ext {a b : Cart f C' C} (h : a.hom = b.hom)
    (hj : ∀ j, (a.cart.app j).hom = (b.cart.app j).hom) :
    a = b := by
  have := LineGeometry.Cart.ext h
  cases a
  cases b
  cases this
  congr 1
  apply SFT.CartNat.ext
  exact funext fun j => SFT.Cart.ext (hj j)

@[simps toCart cart] def id (C : NcfLine J ι R) : Cart (RingHom.id R) C C where
  toCart := .id _
  cart := .id _
  m_eq := rfl
  comapV := by simp

@[simps toCart cart] def comp (a : Cart g C'' C') (b : Cart f C' C) :
    Cart (g.comp f) C'' C where
  toCart := a.toCart.comp b.toCart
  cart := a.cart.comp b.cart
  m_eq := b.m_eq.trans a.m_eq
  comapV := by
    intro j i
    simp [Scheme.IdealSheafData.comap_comp, b.comapV, a.comapV]

@[simps toCart cart] def cast (a : Cart f C' C) {f' : R →+* R'} (e : f = f') :
    Cart f' C' C where
  toCart := a.toCart.cast e
  cart := a.cart
  m_eq := a.m_eq
  comapV := a.comapV

section

variable (a : Cart u C'' C) (b : Cart f C' C) (g : R' →+* R'')

@[simps toCart] def factor (e : g.comp f = u) : Cart g C'' C' where
  toCart := a.toCart.factor b.toCart g e
  cart := a.cart.factor b.cart _ (a.toCart.factor_hom b.toCart g e)
  m_eq := b.m_eq.symm.trans a.m_eq
  comapV := by
    intro j i
    rw [← b.comapV, ← Scheme.IdealSheafData.comap_comp, SFT.CartNat.factor_hom, a.comapV]

@[reassoc (attr := simp)] lemma factor_app (e : g.comp f = u) (j : J) :
    ((a.factor b g e).cart.app j).hom ≫ (b.cart.app j).hom = (a.cart.app j).hom :=
  SFT.CartNat.factor_hom ..

@[simp] lemma factor_comp (e : g.comp f = u) :
    (a.factor b g e).comp b = a.cast e.symm :=
  ext (a.toCart.factor_hom b.toCart g e) (a.factor_app b g e)

end

@[reassoc (attr := simp)] lemma chart_hom (a : Cart f C' C)
    {c : MeasuringChart C.s C.D} {c' : MeasuringChart C'.s C'.D} (h : c'.Cast f a.hom c)
    (j : J) :
    ((a.chart h).app j).hom ≫ ((C.chartCart c).app j).hom =
      ((C'.chartCart c').app j).hom ≫ (a.cart.app j).hom := by
  rw [chart, SFT.CartNat.factor_hom]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma id_chart (C : NcfLine J ι R) (c : MeasuringChart C.s C.D) :
    (id C).chart (.refl c) = (SFT.CartNat.id (C.chart c)).cast (by simp) := by
  apply (C.chartCart c).ext_factor
  intro j
  simp

set_option backward.isDefEq.respectTransparency false in
lemma comp_chart (a : Cart g C'' C') (b : Cart f C' C)
    {c : MeasuringChart C.s C.D} {c' : MeasuringChart C'.s C'.D}
    {c'' : MeasuringChart C''.s C''.D}
    (ha : c''.Cast g a.hom c') (hb : c'.Cast f b.hom c) :
    (a.comp b).chart (ha.comp hb) =
    ((a.chart ha).comp (b.chart hb)).cast (by rw [← Sp.map_comp, mapRingHom_comp]) := by
  apply (C.chartCart c).ext_factor
  intro j
  simp

@[reassoc] lemma comp_affine_hom (a : Cart g C'' C') (b : Cart f C' C) (j : J) :
    ((a.comp b).affine.app j).hom = (a.affine.app j).hom ≫ (b.affine.app j).hom := by
  unfold affine
  rw [a.comp_chart b a.aff b.aff]
  rfl

section

variable {α : Type} {r : ℕ}
variable {D : NcfLine (Cube α) ι R} {D' : NcfLine (Cube α) ι R'}
  {D'' : NcfLine (Cube α) ι R''}

lemma beacon_comp (a : Cart g D'' D') (b : Cart f D' D) (x : D.Beacon r) :
    (a.comp b).beacon x = a.beacon (b.beacon x) := by
  apply Beacon.ext
  funext i
  rw [beacon_face, comp_affine_hom, beacon_face, beacon_face]
  rfl

@[simp] lemma beacon_cast (a : Cart f D' D) {f' : R →+* R'} (e : f = f')
    (x : D.Beacon r) : (a.cast e).beacon x = a.beacon x := by
  subst e; rfl

@[simp] lemma beacon_id (x : D.Beacon r) : (id D).beacon x = x := by
  apply Beacon.ext
  funext i
  rw [beacon_face, affine, id_chart]
  rfl

lemma beacon_factor (a : Cart u D'' D) (b : Cart f D' D) (g : R' →+* R'')
    (e : g.comp f = u) (x : D.Beacon r) :
    (a.factor b g e).beacon (b.beacon x) = a.beacon x := by
  rw [← beacon_comp, factor_comp, beacon_cast]

end

end NcfLine.Cart
end OAI.NumberTheory.Transcendence.MumfordTate.M
