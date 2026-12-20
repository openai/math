module

public import OAI.NumberTheory.Transcendence.Modularity.CNL.PS
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Dual
public import Mathlib.Topology.Instances.TrivSqZeroExt

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp CategoryTheory AlgebraicGeometry

open Modularity IsLocalRing
open scoped DualNumber

variable {S T : Scheme.{0}}

/-- Stage: a test ring over S. -/
structure Jar (S : Scheme.{0}) where
  R : Type
  [commRing : CommRing R]
  [loc : IsLocalRing R]
  [noe : IsNoetherianRing R]
  [top : TopologicalSpace R]
  [tRing : IsTopologicalRing R]
  [compact : CompactSpace R]
  [sep : T2Space R]
  s : S.pt R

namespace Jar
attribute [instance] commRing loc noe top tRing compact sep
instance : CoeSort (Jar S) Type := ⟨R⟩

variable {a b c : Jar S}

@[ext]
structure Pour (a b : Jar S) where
  val : a →+* b
  along : a.s.map val = b.s

instance : Category (Jar S) where
  Hom := Pour
  id _ := ⟨.id _,Scheme.pt.map_id _⟩
  comp f g := ⟨g.val.comp f.val,by rw [← Scheme.pt.map_map, f.along,g.along]⟩

@[simp] lemma comp_val (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).val = g.val.comp f.val := rfl
@[simp] lemma id_val (a : Jar S) : Pour.val (𝟙 a) = RingHom.id _ := rfl

instance pour_local (f : a ⟶ b) : IsLocalHom f.val := CNL.isLocalHom _

lemma pour_mem (f : a ⟶ b) {x : a} (hx : x ∈ maximalIdeal a) :
    f.val x ∈ maximalIdeal b :=
  CNL.map_mem _ hx

instance adic (a : Jar S) : IsAdicComplete (maximalIdeal a) a :=
  CNL.isAdicComplete a

abbrev cnl (a : Jar S) := CNL.of ℤ a

abbrev over (a : Jar S) (R' : Type) [CommRing R'] [IsLocalRing R']
    [IsNoetherianRing R'] [TopologicalSpace R'] [IsTopologicalRing R']
    [CompactSpace R'] [T2Space R'] (φ : a →+* R') : Jar S :=
  ⟨_, a.s.map φ⟩

lemma exists_quotient (a : Jar S) (I : Ideal a) (i : I ≠ ⊤) :
    ∃ (b : Jar S) (f : a ⟶ b), Function.Surjective f.val ∧ RingHom.ker f.val = I := by
  let q := a.cnl.quotient I i
  have := CNL.isLocalRing_quotient i
  exact ⟨a.over q (Ideal.Quotient.mk I),⟨_,rfl⟩,Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩

lemma factor (f : a ⟶ b) (hf : Function.Surjective f.val)
    (g : a ⟶ c) (h : RingHom.ker f.val ≤ RingHom.ker g.val) :
    ∃ l : b ⟶ c, f ≫ l = g := by
  let e := RingHom.liftOfRightInverse (C := c) f.val (Function.surjInv hf) (Function.rightInverse_surjInv hf)
  let l := e ⟨g.val,h⟩
  have eq : l.comp f.val = g.val := congrArg Subtype.val (e.symm_apply_apply ⟨g.val,h⟩)
  exact ⟨⟨l,by rw [← f.along,Scheme.pt.map_map,eq,g.along]⟩,Pour.ext eq⟩

open DualNumber

abbrev dual (a : Jar S) : Jar S :=
  letI : CompactSpace a.R[ε] := inferInstanceAs (CompactSpace (a × a))
  letI : Module.Finite a.R a.R[ε] := inferInstanceAs (Module.Finite a.R (a × a))
  letI : IsScalarTower a.R a.R[ε] a.R[ε] := ⟨fun r x y => by
    apply TrivSqZeroExt.ext
    · change (r * x.fst) * y.fst = r * (x.fst * y.fst)
      exact mul_assoc _ _ _
    · change (r * x.fst) * y.snd + (r * x.snd) * y.fst =
        r * (x.fst * y.snd + x.snd * y.fst)
      ring⟩
  letI := IsNoetherianRing.of_finite a.R a.R[ε]
  a.over _ (algebraMap a.R a.R[ε])

def up (a : Jar S) : a ⟶ a.dual := ⟨_,rfl⟩
def down (a : Jar S) : a.dual ⟶ a := ⟨red a.R, thick_red a.s⟩

@[simp] lemma up_down (a : Jar S) : a.up ≫ a.down = 𝟙 _ :=
  Pour.ext red_comp_thick

def scale (a : Jar S) (r : a) : a.dual ⟶ a.dual := ⟨dualScale r,thick_dualScale _ _⟩

@[simp] lemma up_scale (r : a) : a.up ≫ a.scale r = a.up :=
  Pour.ext (dualScale_comp r)

lemma subs_eps (r : a) (hr : r*r=0) :
    ∃ f : a.dual ⟶ a, a.up ≫ f = 𝟙 _ ∧
      ∀ x : a.R[ε], f.val x = x.fst + x.snd * r := by
  let l : a.R[ε] →+* a.R := {
    toFun x := x.fst + x.snd * r
    map_zero' := by simp
    map_one' := by simp
    map_add' := by intros; simp; ring
    map_mul' := by
      intro x y; simp
      linear_combination - x.snd * y.snd * hr }
  have eq : l.comp (algebraMap _ _) = RingHom.id _ := RingHom.ext fun x => by simp [l]
  exact ⟨⟨l,by
    change (thick _).map l = _
    rw [thick,Scheme.pt.map_map,eq,Scheme.pt.map_id]⟩,Pour.ext eq,fun _ => rfl⟩

abbrev residueStage (a : Jar S) : Jar S :=
  letI : TopologicalSpace (ResidueField a) := ⊥
  letI : DiscreteTopology (ResidueField a) := ⟨rfl⟩
  a.over (ResidueField a) (residue a)

def tip (a : Jar S) : a ⟶ a.residueStage := ⟨_,rfl⟩

lemma ker_tip (a : Jar S) : RingHom.ker a.tip.val = maximalIdeal a :=
  ker_residue

lemma tip_factor (f : a ⟶ b) : ∃ l : a.residueStage ⟶ b.residueStage,
    a.tip ≫ l = f ≫ b.tip :=
  factor a.tip residue_surjective _ (by
    rw [ker_tip]
    intro x hx
    change f.val x ∈ RingHom.ker b.tip.val
    rw [ker_tip]
    exact pour_mem f hx)

end Jar

open Jar

variable {a b c : Jar S} {X Y : AGp S}

def pour (X : AGp S) (f : a ⟶ b) : X.pt a.s →+ X.pt b.s := X.map f.val f.along

lemma pour_comp (f : a ⟶ b) (g : b ⟶ c) (x) :
    pour X (f ≫ g) x = pour X g (pour X f x) :=
  (AGp.map_map ..).symm

@[simp] lemma pour_id (x) : pour X (𝟙 a) x = x := by simp [pour]

def cap (X : AGp S) (a : Jar S) : AddSubgroup (X.pt a.s) :=
  (pour X a.tip).ker

/-- In the origin disc, over any stage. -/
abbrev Bulb (X : AGp S) (a : Jar S) := ↥(cap X a)

def relay (X : AGp S) (f : a ⟶ b) : Bulb X a →+ Bulb X b :=
  ((pour X f).comp (cap X a).subtype).codRestrict _ (by
    obtain ⟨l,hl⟩ := tip_factor f
    rintro ⟨x,h⟩
    change pour X a.tip x = 0 at h
    change pour X b.tip (pour X f x) = 0
    rw [← pour_comp,← hl,pour_comp,h,map_zero])

lemma val_relay (f : a ⟶ b) (x : Bulb X a) :
    (relay X f x).val = pour X f x.val := rfl

lemma relay_comp (f : a ⟶ b) (g : b ⟶ c) (x) :
    relay X (f ≫ g) x = relay X g (relay X f x) :=
  Subtype.ext (pour_comp f g x.val)

@[simp] lemma relay_id (x) : relay X (𝟙 a) x = x :=
  Subtype.ext (pour_id x.val)

lemma tip_of_kernel {f : a ⟶ b} (hf : Function.Surjective f.val)
    {x : X.pt a.s} (h : pour X f x = 0) :
    x ∈ cap X a := by
  obtain ⟨l,hl⟩ := factor f hf a.tip (by
    rw [ker_tip]
    exact le_maximalIdeal (RingHom.ker_ne_top _))
  change pour X a.tip x = 0
  rw [← hl,pour_comp,h,map_zero]

open DualNumber

def bud (X : AGp S) (a : Jar S) : X.Lie a.s →+ Bulb X a.dual :=
  AddMonoidHom.mk' (fun v => ⟨v.dualPt,
    tip_of_kernel (f := a.down) (fun x => ⟨a.up.val x,rfl⟩) (redDual_dualPt v)⟩)
    (fun x y => Subtype.ext (dualPt_add x y))

lemma bud_injective (X : AGp S) (a : Jar S) : Function.Injective (bud X a) :=
  fun _ _ h => dualPt_injective (congrArg Subtype.val h)

@[simp] lemma down_bud (v) : relay X a.down (bud X a v) = 0 :=
  Subtype.ext (redDual_dualPt v)

lemma exists_bud {x : Bulb X a.dual} (h : relay X a.down x = 0) :
    ∃ v, bud X a v = x := by
  obtain ⟨v,e⟩ := exists_dualPt x.val (congrArg Subtype.val h)
  exact ⟨v,Subtype.ext e⟩

lemma scale_bud (r : a) (v) :
    relay X (a.scale r) (bud X a v) = bud X a (r • v) :=
  Subtype.ext (dualPt_smul r v).symm

/-- Natural transformation of origin discs over a stage. -/
structure Glyph (a : Jar S) (X Y : AGp S) where
  send {b : Jar S} (f : a ⟶ b) : Bulb X b → Bulb Y b
  moves {b c : Jar S} (f : a ⟶ b) (g : b ⟶ c) (x) :
    relay Y g (send f x) = send (f ≫ g) (relay X g x)

namespace Glyph

variable {Z : AGp S}

@[ext] lemma ext {g h : Glyph a X Y}
    (he : ∀ ⦃b : Jar S⦄ (f : a ⟶ b) x, g.send f x = h.send f x) : g = h := by
  cases g; cases h; congr; funext; apply he

def sub (g h : Glyph a X Y) : Glyph a X Y where
  send f x := g.send f x - h.send f x
  moves := by intros; rw [map_sub,moves,moves]

def comp (h : Glyph a Y Z) (g : Glyph a X Y) : Glyph a X Z where
  send f x := h.send f (g.send f x)
  moves := by intros; rw [moves,moves]

def id (a : Jar S) (X : AGp S) : Glyph a X X := ⟨fun _ x => x,by intros; rfl⟩

def res (g : Glyph a X Y) (f : a ⟶ b) : Glyph b X Y where
  send i := g.send (f ≫ i)
  moves := by intros; rw [moves,Category.assoc]

@[simp] lemma send_res (g : Glyph a X Y) (f : a ⟶ b) (i : b ⟶ c) :
    (g.res f).send i = g.send (f ≫ i) := rfl

@[simp] lemma send_sub (g h : Glyph a X Y) (f : a ⟶ b) (x) :
    (g.sub h).send f x = g.send f x - h.send f x := rfl
@[simp] lemma send_comp (h : Glyph a Y Z) (g : Glyph a X Y) (f : a ⟶ b) (x) :
    (h.comp g).send f x = h.send f (g.send f x) := rfl

lemma res_res (g : Glyph a X Y) (f : a ⟶ b) (i : b ⟶ c) :
    (g.res f).res i = g.res (f ≫ i) := by ext1; simp
lemma res_id (g : Glyph a X Y) :
    g.res (𝟙 a) = g := by ext1; simp

def Centered (g : Glyph a X Y) : Prop :=
  ∀ ⦃b : Jar S⦄ (f : a ⟶ b), g.send f 0 = 0

def Adds (g : Glyph a X Y) : Prop :=
  ∀ ⦃b : Jar S⦄ (f : a ⟶ b) x y,
    g.send f (x+y) = g.send f x + g.send f y

variable {g h : Glyph a X Y}

lemma Adds.center (p : g.Adds) : g.Centered :=
  fun _ f => by simpa using p f 0 0
lemma Adds.res (p : g.Adds) (f : a ⟶ b) : (g.res f).Adds := fun _ _ => p _
lemma Adds.sub (p : g.Adds) (q : h.Adds) : (g.sub h).Adds :=
  fun _ f _ _ => by simp only [send_sub,p f,q f]; abel
lemma Adds.nsmul (p : g.Adds) (f : a ⟶ b) (n : ℕ) (x) :
    g.send f (n • x) = n • g.send f x :=
  map_nsmul (AddMonoidHom.mk' _ (p f)) _ _

lemma moves_down (g : Glyph a X Y) (f : a ⟶ b) (x) :
    relay Y b.down (g.send (f ≫ b.up) x) = g.send f (relay X b.down x) := by
  rw [moves,Category.assoc,up_down,Category.comp_id]

lemma Centered.bud_exists (p : g.Centered) (f : a ⟶ b) (v) :
    ∃ w, bud Y b w = g.send (f ≫ b.up) (bud X b v) :=
  exists_bud (by rw [moves_down,down_bud,p])

lemma send_scale (g : Glyph a X Y) (f : a ⟶ b) (v) (r) :
    relay Y (b.scale r) (g.send (f ≫ b.up) (bud X b v)) =
      g.send (f ≫ b.up) (bud X b (r • v)) := by
  rw [moves,Category.assoc,up_scale,scale_bud]

lemma Centered.bud_nsmul (p : g.Centered) (f : a ⟶ b) (n : ℕ) (v) :
    g.send (f ≫ b.up) (n • bud X b v) = n • g.send (f ≫ b.up) (bud X b v) := by
  obtain ⟨w,e⟩ := p.bud_exists f v
  simpa [← e,scale_bud,Nat.cast_smul_eq_nsmul] using (g.send_scale f v (n : b)).symm

def Adds.d (p : g.Adds) (f : a ⟶ b) : X.Lie b.s →ₗ[b] Y.Lie b.s :=
  let l v := (p.center.bud_exists f v).choose
  have e (v) : bud Y b (l v) = _ := (p.center.bud_exists f v).choose_spec
  { toFun := l
    map_add' := fun _ _ => bud_injective Y b (by rw [map_add,e,e,e,map_add,p])
    map_smul' := fun r x => bud_injective Y b
      (by rw [← scale_bud,e,e,RingHom.id_apply, send_scale]) }

lemma Adds.bud_d (p : g.Adds) (f : a ⟶ b) (v) :
    bud Y b (p.d f v) = g.send (f ≫ b.up) (bud X b v) :=
  (p.center.bud_exists f v).choose_spec

def Flat (g : Glyph a X Y) : Prop :=
  ∀ ⦃b : Jar S⦄ (f : a ⟶ b) (x : Bulb X b.dual),
    g.send (f ≫ b.up) x = relay Y b.up (g.send f (relay X b.down x))

lemma flat_of_bud (p : ∀ ⦃b : Jar S⦄ (f : a ⟶ b) x v,
    g.send (f ≫ b.up) (relay X b.up x + bud X b v) = g.send (f ≫ b.up) (relay X b.up x)) :
    g.Flat := by
  intro b f x
  obtain ⟨v,e⟩ := exists_bud (x := x - relay X b.up (relay X b.down x))
    (by rw [map_sub,← relay_comp (f := b.up),up_down, relay_id, sub_self])
  simpa [e,g.moves] using p f (relay X b.down x) v

end Glyph

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
