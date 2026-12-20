module

public import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.ResidueLift
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.An.SmoothLift
import OAI.NumberTheory.Transcendence.Geo.Smooth.NilLift

/-!
# Algebraic parameters

Étale coordinates on an open neighbourhood of zero. By (scheme) Hensel,
they serve as formal coordinates in the category of complete test rings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp CategoryTheory AlgebraicGeometry

open Jar IsLocalRing
variable {S : Scheme.{0}} {a b c : Jar S} {X Y : AGp S} {ι : Type}

/-- Étale parameters (not necessarily centered). -/
structure Panel (a : Jar S) (X : AGp S) (ι : Type) where
  U : Scheme.{0}
  j : U ⟶ X.alg.X
  [opn : IsOpenImmersion j]
  e : U ⟶ 𝔸(ι; S)
  [ét : Etale e]
  over : e ≫ 𝔸(ι; S) ↘ S = j ≫ X.alg.π
  contains_zero : (0 : X.pt a.s).val.support ∈ Set.range j

lemma exists_panel (a : Jar S) (X : AGp S) [Smooth X.alg.π] :
    ∃ (ι : Type) (_ : Finite ι), Nonempty (Panel a X ι) := by
  obtain ⟨U,h,e,_,he⟩ := (X.alg.π.smoothAt (0 : X.pt a.s).val.support).exists_affineSpace
  exact ⟨_,inferInstance,⟨⟨_,U.ι,e,he,⟨⟨_,h⟩,rfl⟩⟩⟩⟩

namespace Jar

lemma tip_hensel {U V : Scheme.{0}} (e : U ⟶ V) [Smooth e]
    (x : U.pt a.residueStage) (y : V.pt a) (h : e.pt x = y.map a.tip.val) :
    ∃ z : U.pt a, z.map a.tip.val = x ∧ e.pt z = y :=
  letI : HenselianLocalRing a := {
    is_henselian := fun f hf t ht u =>
      HenselianRing.is_henselian f hf t ht (u.map _) }
  letI := pour_local a.tip
  (e.smoothAt x.support).exists_lift_henselian (k := ResidueField a) a.tip_surj h

lemma tip_ext {U V : Scheme.{0}} (e : U ⟶ V) [Etale e]
    {x y : U.pt a} (h : x.map a.tip.val = y.map a.tip.val)
    (g : e.pt x = e.pt y) : x = y :=
  letI := pour_local a.tip
  (e.etaleAt _).ext_local rfl h g

end Jar

lemma pour_val (f : a ⟶ b) (x : X.pt a.s) : (pour X f x).val = x.val.map f.val :=
  val_map ..

lemma zero_image (f : a ⟶ b) :
    (0 : X.pt a.s).val.map f.val = (0 : X.pt b.s).val := by
  rw [← pour_val,map_zero]

lemma cap_tip_iff (x : X.pt a.s) :
    x ∈ cap X a ↔ x.val.map a.tip.val = (0 : X.pt a.residueStage.s).val := by
  rw [← pour_val]
  exact ⟨congrArg pt.val,pt.ext⟩

lemma tip_bulb (x : Bulb X a) :
    x.val.val.map a.tip.val = (0 : X.pt a.residueStage.s).val :=
  (cap_tip_iff x.val).mp x.property

lemma zero_support (f : a ⟶ b) (x : Bulb X b) :
    x.val.val.support = (0 : X.pt a.s).val.support := by
  have := pour_local b.tip
  have := pour_local (f ≫ b.tip)
  rw [← x.val.val.support_map b.tip.val,tip_bulb,
      ← zero_image (f ≫ b.tip),Scheme.pt.support_map]

lemma lamp_surj (m : X ⟶ Y) [Smooth m.alg.hom] : Function.Surjective (lamp m a) := by
  intro y
  obtain ⟨z,hz,e⟩ := tip_hensel m.alg.hom (0 : X.pt a.residueStage.s).val y.val.val
    (by rw [alg_val,map_zero,tip_bulb])
  let x : X.pt a.s := ⟨z, by
    rw [← m.alg.over,Scheme.pt.pt_comp,e,y.val.property]⟩
  refine ⟨⟨x,(cap_tip_iff x).mpr hz⟩,Subtype.ext (pt.ext ?_)⟩
  rw [lamp_val, ← alg_val]
  exact e

lemma lamp_bijective (m : X ⟶ Y) [Etale m.alg.hom] :
    Function.Bijective (lamp m a) :=
  ⟨fun x y h => Subtype.ext (pt.ext (tip_ext m.alg.hom
    ((tip_bulb x).trans (tip_bulb y).symm)
    (by simpa only [alg_val,lamp_val] using congrArg (fun z : Bulb Y a => z.val.val) h))),
    lamp_surj m⟩

namespace Panel
attribute [instance] opn ét
variable (P : Panel a X ι)

def peek (f : a ⟶ b) (x : Bulb X b) : P.U.pt b :=
  x.val.val.lift P.j (by rw [zero_support f x]; exact P.contains_zero)

lemma j_peek (f : a ⟶ b) (x) : P.j.pt (P.peek f x) = x.val.val :=
  Scheme.pt.pt_lift ..

lemma peek_map (f : a ⟶ b) (k : b ⟶ c) (x) :
    P.peek (f ≫ k) (relay X k x) = (P.peek f x).map k.val :=
  P.j.pt_injective (by rw [j_peek,Scheme.pt.pt_map,j_peek,val_relay,pour_val])

lemma peek_reduces (f : a ⟶ b) (x y) :
    (P.peek f x).map b.tip.val = (P.peek f y).map b.tip.val :=
  P.j.pt_injective (by rw [Scheme.pt.pt_map,j_peek,tip_bulb,Scheme.pt.pt_map,j_peek,tip_bulb])

lemma over_peek (f : a ⟶ b) (x) :
    (𝔸(ι; S) ↘ S).pt (P.e.pt (P.peek f x)) = b.s := by
  rw [← Scheme.pt.pt_comp,P.over,Scheme.pt.pt_comp,j_peek,x.val.property]

open AffineSpace

def pos (f : a ⟶ b) (x : Bulb X b) : ι → b :=
  ptCoord (P.e.pt (P.peek f x))

lemma pos_map (f : a ⟶ b) (k : b ⟶ c) (x) (i) :
    P.pos (f ≫ k) (relay X k x) i = k.val (P.pos f x i) := by
  rw [pos,peek_map,Scheme.pt.pt_map,ptCoord_map]; rfl

lemma pos_reduces (f : a ⟶ b) (x y) (i) :
    b.tip.val (P.pos f x i) = b.tip.val (P.pos f y i) := by
  rw [pos, ← ptCoord_map, ← Scheme.pt.pt_map, P.peek_reduces f x y,
    Scheme.pt.pt_map,ptCoord_map,pos]

lemma pos_inj (f : a ⟶ b) : Function.Injective (P.pos f) := by
  intro x y e
  have h : P.peek f x = P.peek f y :=
    tip_ext P.e (P.peek_reduces f x y)
      (pt_ext ((P.over_peek f x).trans (P.over_peek f y).symm) (congrFun e))
  exact Subtype.ext (AGp.pt.ext (by rw [← P.j_peek f, h, P.j_peek]))

lemma pos_surj (f : a ⟶ b) (z : ι → b)
    (hz : ∀ i, b.tip.val (P.pos f 0 i) = b.tip.val (z i)) :
    ∃ x, P.pos f x = z := by
  obtain ⟨w,h,e⟩ := tip_hensel P.e ((P.peek f 0).map b.tip.val) (AffineSpace.pt b.s z)
    (by
      rw [Scheme.pt.pt_map]
      exact pt_ext
        (by rw [Scheme.pt.pt_map,Scheme.pt.pt_map,pt_over,over_peek])
        (fun i => by rw [ptCoord_map,ptCoord_map,ptCoord_pt]; exact hz i))
  let x : X.pt b.s := ⟨P.j.pt w, by
    rw [← Scheme.pt.pt_comp,← P.over,Scheme.pt.pt_comp,e,pt_over]⟩
  let y : Bulb X b := ⟨x,(cap_tip_iff x).mpr (by
    change (P.j.pt w).map _ = _
    rw [← Scheme.pt.pt_map,h,Scheme.pt.pt_map,j_peek,tip_bulb])⟩
  have t : P.peek f y = w := P.j.pt_injective (P.j_peek f y)
  exact ⟨y,by rw [pos,t,e,ptCoord_pt]⟩

def locs (f : a ⟶ b) (x : Bulb X b) : Pad ι b :=
  fun i => ⟨P.pos f x i - P.pos f 0 i, by
    rw [← ker_tip,RingHom.mem_ker,map_sub,P.pos_reduces f x 0,sub_self]⟩

lemma locs_bij (f : a ⟶ b) : Function.Bijective (P.locs f) := by
  refine ⟨fun _ _ h => P.pos_inj f (funext fun i =>
    sub_left_inj.mp (congrArg Subtype.val (congrFun h i))), ?_⟩
  intro z
  have t (i) : b.tip.val (z i) = 0 :=
    show (z i : b) ∈ RingHom.ker b.tip.val by rw [ker_tip]; exact (z i).property
  obtain ⟨x,e⟩ := P.pos_surj f (fun i => (z i : b) + P.pos f 0 i) (by intro; rw [map_add,t,zero_add])
  exact ⟨x,funext fun i => Subtype.ext (sub_eq_iff_eq_add.mpr (congrFun e i))⟩

def palette : Palette a X ι where
  showAt f := Equiv.ofBijective _ (P.locs_bij f)
  pour f k x := by
    ext i
    change P.pos _ _ i - _ = k.val (P.pos f x i - _)
    rw [pos_map,map_sub,← P.pos_map f k 0,map_zero]
  zero _ := funext fun _ => Subtype.ext (sub_self _)

lemma coord (f : a ⟶ b) (x) (i) :
    (P.palette.showAt f x i : b) =
      ptCoord (P.e.pt (P.peek f x)) i - ptCoord (P.e.pt (P.peek f 0)) i := rfl

end Panel

lemma exists_palette (a : Jar S) (X : AGp S) [Smooth X.alg.π] :
    ∃ (ι : Type) (_ : Finite ι), Nonempty (Palette a X ι) :=
  let ⟨ι,h,⟨P⟩⟩ := exists_panel a X
  ⟨ι,h,⟨P.palette⟩⟩

lemma Elastic.stiff (h : Elastic X a) (Y : AGp S) [Smooth Y.alg.π] : Stiff X Y a.tip :=
  let ⟨_,_,_,_,_,b⟩ := h
  let ⟨_,_,⟨v⟩⟩ := exists_palette a Y
  v.stiff b

/-! Changing the base point. -/

namespace Jar
variable {T : Scheme.{0}}

abbrev withPt (a : Jar S) (t : T.pt a) : Jar T := ⟨_,t⟩

/-- The stage above a new base-point t corresponding to the stage f above a. -/
abbrev hut (t : T.pt a) (f : a ⟶ b) := b.withPt (t.map f.val)

def roof (t : T.pt a) (f : a ⟶ b) : a.withPt t ⟶ hut t f := ⟨_,rfl⟩

def wall (t : T.pt a) (f : a ⟶ b) (g : b ⟶ c) : hut t f ⟶ hut t (f ≫ g) :=
  ⟨g.val,Scheme.pt.map_map ..⟩

lemma roof_wall (t : T.pt a) (f : a ⟶ b) (g : b ⟶ c) :
    roof t f ≫ wall t f g = roof t (f ≫ g) := rfl

lemma hut_pull {u : T ⟶ S} {t : T.pt a} (e : u.pt t = a.s)
    (f : a ⟶ b) : u.pt (hut t f).s = b.s :=
  (Scheme.pt.pt_map ..).trans (by rw [e,f.along])

lemma hut_push {u : S ⟶ T} {t : T.pt a} (e : u.pt a.s = t)
    (f : a ⟶ b) : u.pt b.s = (hut t f).s := by
  subst t
  rw [← f.along, Scheme.pt.pt_map]

variable {X' Y' : AGp T} {u : S ⟶ T} (C : Cart u X X') {t : T.pt a}

lemma CartCap (e : u.pt a.s = t) (x : X.pt a.s) :
    x ∈ cap X a ↔ C.pt e x ∈ cap X' (a.withPt t) := by
  have h := C.pt_map e (hut_push e a.tip) _ a.tip.along rfl x
  exact (map_eq_zero_iff _ (C.pt (hut_push e a.tip)).injective).symm.trans
    (show _ ↔ _ from by
      change C.pt _ (X.map a.tip.val a.tip.along x) = 0 ↔ _
      rw [h]
      rfl)

def swapCap (C : Cart u X X') (a : Jar S) {t : T.pt a} (e : u.pt a.s = t) :
    Bulb X a ≃+ Bulb X' (a.withPt t) where
  toEquiv := (C.pt e).toEquiv.subtypeEquiv (CartCap C e)
  map_add' x y := Subtype.ext (map_add (C.pt e) x.val y.val)

lemma swap_val (e : u.pt a.s = t) (x) :
    (swapCap C a e x).val = C.pt e x.val := rfl

lemma swap_relay {t' : T.pt b} (e : u.pt a.s = t) (e' : u.pt b.s = t')
    (f : a ⟶ b) (g : a.withPt t ⟶ b.withPt t') (h : f.val = g.val) (x) :
    swapCap C b e' (relay X f x) = relay X' g (swapCap C a e x) := by
  cases f
  cases g
  cases h
  rename_i v hv hv'
  exact Subtype.ext (C.pt_map e e' _ hv hv' x.val)

end Jar

/-- An identification of families of origin discs indexed over a. -/
structure PairCap {T : Scheme.{0}} (X : AGp S) (X' : AGp T) (a : Jar S) (t : T.pt a) where
  go {b : Jar S} (f : a ⟶ b) : Bulb X b ≃+ Bulb X' (hut t f)
  moves {b c : Jar S} (f : a ⟶ b) (e : b ⟶ c) (x) :
    go (f ≫ e) (relay X e x) = relay X' (wall t f e) (go f x)

namespace PairCap

variable {T : Scheme.{0}} {X' Y' : AGp T} {t : T.pt a}

def forward {u : S ⟶ T} (C : Cart u X X') (e : u.pt a.s = t) :
    PairCap X X' a t where
  go f := swapCap C _ (hut_push e f)
  moves f k := swap_relay C _ _ k (wall t f k) rfl

def back {u : T ⟶ S} (C : Cart u X' X) (e : u.pt t = a.s) :
    PairCap X X' a t where
  go f := (swapCap C (hut t f) (hut_pull e f)).symm
  moves f k _ := (AddEquiv.symm_apply_eq _).mpr
    ((swap_relay C (hut_pull e f) _ (wall t f k) k rfl _).trans
      (congrArg _ (AddEquiv.apply_symm_apply ..))).symm

variable (P : PairCap X X' a t) (Q : PairCap Y Y' a t)

def fetch (g : Glyph (a.withPt t) X' Y') : Glyph a X Y where
  send f x := (Q.go f).symm (g.send (roof t f) (P.go f x))
  moves f k x := by
    apply (Q.go (f ≫ k)).injective
    rw [moves,AddEquiv.apply_symm_apply,g.moves,roof_wall,
      P.moves,AddEquiv.apply_symm_apply]

lemma go_fetch (g : Glyph (a.withPt t) X' Y') (f : a ⟶ b) (x) :
    Q.go f ((P.fetch Q g).send f x) = g.send (roof t f) (P.go f x) :=
  AddEquiv.apply_symm_apply ..

lemma fetch_adds {g : Glyph (a.withPt t) X' Y'} (h : g.Adds) : (P.fetch Q g).Adds :=
  fun _ f x y => (Q.go f).injective (by simpa [go_fetch] using h (roof t f) (P.go f x) (P.go f y))

def palette (v : Palette (a.withPt t) X' ι) : Palette a X ι where
  showAt f := (P.go f).toEquiv.trans (v.showAt (roof t f))
  zero f := (congrArg _ (map_zero (P.go f))).trans (v.zero _)
  pour f k x :=
    (congrArg _ (P.moves f k x)).trans (v.pour (roof t f) (wall t f k) _)

lemma bounce {p : ℕ} {v : Palette (a.withPt t) X' ι} (h : v.Bounce p) : (P.palette v).Bounce p := by
  obtain ⟨h,hp,j,k,e⟩ := h
  refine ⟨h,hp,P.fetch P j,P.fetch P k,?_⟩
  intro b f hf x
  obtain ⟨e₁,e₂⟩ := e (roof t f) hf (P.go f x)
  constructor
  · exact congrArg (P.go f).symm ((congrArg _ (map_nsmul (P.go f) p x)).trans e₁)
  · exact (P.go f).injective (by rw [go_fetch,go_fetch,e₂])

include P in
lemma elastic (h : Elastic X' (a.withPt t)) : Elastic X a :=
  let ⟨p,hp,ι,fi,_,hv⟩ := h
  ⟨p,hp,ι,fi,_,P.bounce hv⟩

end PairCap
end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
