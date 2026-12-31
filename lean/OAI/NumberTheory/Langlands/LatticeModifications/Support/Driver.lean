module

public import OAI.NumberTheory.Langlands.LatticeModifications.Support.Bond
public import OAI.NumberTheory.Langlands.AG.Higher.Target
import OAI.NumberTheory.Langlands.AG.StageTower

/-!
# Twisted bonds and tones
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Support
open AG Higher Space _root_.CategoryTheory _root_.Topology
open scoped RatTopology

variable {k : Type} [Field k] {X Y Z W T : Space k}

open Gr
variable {A G : Space k} [Gr A] [Gr G]

/-- First stride comes from a group hom with affine kernel, globally coordinatized. -/
structure Driver (G A : Space k) [Gr G] [Gr A] where
  f : G ⟶ A
  hom : IsHom f
  J : Type
  [finite : Finite J]
  tab : G ≅ AffSpace A J
  proj : tab.hom ≫ AffSpace.π _ _ = f

attribute [instance] Driver.finite

namespace Driver

variable (d : Driver G A) {R : CommAlgCat.{0} k}

def spin : Ac G A := Ac.along (Ac.regular A) d.hom

def back : AffSpace A d.J ⟶ G := d.tab.inv

lemma back_q (x : A R) (w) : d.f.app (d.back.app (x, w)) = x := by
  erw [← comp_app, ← d.proj]
  change (d.tab.inv ≫ _).app _ = _
  rw [Iso.inv_hom_id_assoc]
  rfl

lemma back_onto (x : A R) (g : G R) (e : d.f.app g = x) :
    ∃! w, d.back.app (x, w) = g := by
  let z := d.tab.hom.app g
  have r : z.1 = x := by
    rw [←e, ← d.proj]
    rfl
  have hz : d.back.app z = g := by
    change (d.tab.hom ≫ d.tab.inv).app g = g
    simp
  refine ⟨z.2, ?_, ?_⟩
  · rw [← r]
    exact hz
  · intro w e'
    exact congrArg Prod.snd (app_injective d.tab.inv ((show d.back.app (x, w) = g from e').trans hz.symm))

def ker : Subgroup G.BasePts := (d.hom.hom _).ker

def zero : A ⟶ AffSpace A d.J where
  app x := (x, fun _ => 0)
  naturality φ _ := Prod.ext rfl (funext fun _ => (map_zero φ.hom).symm)

def stride : Stride ⊤ d.ker A where
  q := ptFn d.f
  lift := ptFn (d.zero ≫ d.back)
  le := le_top
  reg := .of _
  pol := .of _
  sectionQ x := d.back_q x _
  mem _ := trivial
  rel {g h} _ _ := by
    change _ ↔ d.f.app _ = 1
    rw [d.hom.mul, d.hom.inv, inv_mul_eq_one]
  rel' {g h} _ _ := by
    change _ ↔ d.f.app _ = 1
    rw [d.hom.mul, d.hom.inv, mul_inv_eq_one]

lemma trot (g x) : d.stride.tr g x = d.spin.act g x := by
  change d.f.app (g*d.stride.lift x) = d.f.app g * x
  rw [d.hom.mul]
  exact congrArg _ (d.stride.sectionQ x)

variable {Q : FreeRep G} {π : Y ⟶ Q.B} {t : Q.U ×ₛ A ⟶ Y}

def mark (t : Q.U ×ₛ A ⟶ Y) : Q.U ⟶ Y where
  app u := t.app (u, 1)
  naturality φ u := by erw [← t.naturality]; exact congrArg _ (Prod.ext rfl (Gr.base_one _ _).symm)

def slide (j : X ⟶ Q.U ×ₛ A) : AffSpace X d.J ⟶ Q.U where
  app z := Q.a.act (d.back.app ((j.app z.1).2, z.2))⁻¹ (j.app z.1).1
  naturality φ z := by
    erw [Q.a.natural, Gr.base_inv, ← d.back.naturality]
    change Q.a.act (d.back.app ((j.app (X.map φ z.1)).2, _))⁻¹ (j.app (X.map φ z.1)).1 = _
    rw [j.naturality]
    rfl

variable (h : Q.a.IsTwist d.spin Q.π π t)

include h

lemma run (j : X ⟶ Q.U ×ₛ A) (z : AffSpace X d.J R) :
    (mark t).app ((d.slide j).app z) = t.app (j.app z.1) := by
  let g := d.back.app ((j.app z.1).2, z.2)
  change t.app (Q.a.act g⁻¹ (j.app z.1).1, 1) = _
  have e : d.spin.act g 1 = (j.app z.1).2 := (mul_one _).trans (d.back_q ..)
  calc
    _ = t.app (Q.a.act g (Q.a.act g⁻¹ (j.app z.1).1), d.spin.act g 1) := (h.inv g (_, 1)).symm
    _ = _ := by rw [Q.a.act_inv, e]; rfl

lemma board (j : X ⟶ Q.U ×ₛ A) :
    IsPullback (d.slide j) (AffSpace.π _ _) (mark t) (j ≫ t) := by
  refine isPullback_of_app (hom_ext fun _ z => d.run h j z) ?_ ?_
  · rintro R ⟨x, a⟩ ⟨y, b⟩ e ey
    change x = y at ey
    subst y
    let g c := (d.back.app ((j.app x).2, c))⁻¹
    let u := (j.app x).1
    change Q.a.act (g a) u = Q.a.act (g b) u at e
    have f := h.torsor.unique _ _ (h.torsor.inv (g b) u).symm
    have eq : g a = g b := f.unique e rfl
    have e' := app_injective d.tab.inv (inv_injective eq)
    have eq' := congrArg Prod.snd e'
    exact Prod.ext rfl eq'
  · intro R u x e
    obtain ⟨g, r, _⟩ := h.proj.unique (u, 1) (j.app x) e
    have e1 : Q.a.act g u = (j.app x).1 := congrArg Prod.fst r
    have e2 : d.f.app g = (j.app x).2 := (mul_one _).symm.trans (congrArg Prod.snd r)
    obtain ⟨w, r', _⟩ := d.back_onto _ _ e2
    refine ⟨(x, w), ?_, rfl⟩
    change Q.a.act (d.back.app ((j.app x).2, w))⁻¹ (j.app x).1 = u
    rw [r', ← e1, Q.a.inv_act]

lemma hut [IsScheme Y] : Hut (mark t) d.J := by
  intro y
  obtain ⟨X, j, o, e⟩ := h.proj.surj.open_section y
  exact ⟨X, _, _, o, e, d.board h j⟩

lemma tone [QP Y] :
    ∃ z : Tone d.stride Q, Nat.card z.J = Nat.card d.J := by
  refine ⟨{  J := d.J
             P := Y
             send := fun u x => ptFn t (duo u x)
             reg := .of t
             injective := fun u _ _ => h.inj u
             equiv := ?_
             kernel := ?_
             mark := mark t
             mark_eq := ?_
             hut := d.hut h }, rfl⟩
  · intro g u x
    rw [d.trot]
    exact h.inv g (duo u x)
  · intro u v x y e
    obtain ⟨g, r, _⟩ := h.proj.unique _ _ e
    exact ⟨g, congrArg Prod.fst r⟩
  · intro u
    have e : d.stride.q 1 = 1 := d.hom.one _
    rw [e]; rfl

end Driver

namespace Relay

open Langlands

variable (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed k]

abbrev down : (X.perfection p).BasePts → X.BasePts := ptFn (perfection.proj p X)

lemma down_bij : Function.Bijective (down p (X := X)) :=
  PerfectEquiv.proj p X _

def up (x : X.BasePts) : (X.perfection p).BasePts := ((down_bij p).2 x).choose

lemma low (x : X.BasePts) : down p (up p x) = x := ((down_bij p).2 x).choose_spec

lemma high (x : (X.perfection p).BasePts) : up p (down p x) = x :=
  (down_bij p).1 (low p _)

lemma frost : Frosty (perfection.proj p X) :=
  ⟨p, inferInstance, inferInstance, inferInstance, PerfectEquiv.proj p X⟩

variable [BM (Space k)] [Fog k]

lemma up_pol [Good X] [Good (X.perfection p)] : Pol Set.univ (up p (X := X)) :=
  .of_frosty (frost p) ((Pol.self _).congr fun _ _ => low p _)

variable [Good G] [Good (G.perfection p)]

def band (a : Ac (G.perfection p) X) : Play G X where
  act g := a.act (up p g)
  one x := by
    have e : up p (1 : G.BasePts) = 1 := (down_bij p).1
      ((low p _).trans ((Gr.perfection_projHom p).one _).symm)
    rw [e]
    exact a.one_act x
  mul g h x := by
    have e : up p (g*h) = up p g * up p h := by
      apply (down_bij p).1
      rw [low]
      exact ((Gr.perfection_projHom p).mul _ _ |>.trans (congrArg₂ (·*·) (low p g) (low p h))).symm
    rw [e]
    exact a.mul_act ..
  reg := (((up_pol p).comp Pol.fst).pair Pol.snd).post a.mor

omit [IsAlgClosed k] in
lemma patch_sec [Good Y] [IsScheme Y] {f : X ⟶ Y} (h : ZarSurj f) (y : Y.BasePts) :
    ∃ V, IsOpen V ∧ y ∈ V ∧ ∃ z, Pol V z ∧ ∀ w ∈ V, ptFn f (z w) = w := by
  obtain ⟨U, j, o, e⟩ := h.open_section (ratPt y)
  let S := Set.range (ptMap (j ≫ f))
  have os : IsOpen S := o.pt.isOpen_range
  obtain ⟨b, l⟩ := o.exists_lift (locus.incl S) (range_ptMap_onSet S).subset
  have v : IsOpen (tr S) := os.preimage (rat_cont _)
  have pa := patch_locus os.isLocallyClosed.cstr
  have : Good (locus S) := PlotAPI.locus_good os.isLocallyClosed
  have pick (z) : ∃ x, z ∈ tr S → ptFn (locus.incl S) x = z := by
    have a := (pa.range v.isLocallyClosed).symm.subset
    by_cases hz : z ∈ tr S
    · obtain ⟨x, ex⟩ := a hz
      exact ⟨x, fun _ => ex⟩
    · obtain ⟨x, _⟩ := a (show y ∈ tr S from e)
      exact ⟨x, fun h => (hz h).elim⟩
  choose z hz using pick
  have zp : Pol (tr S) z := .of_patch pa ((Pol.self _).congr fun _ => hz _)
  refine ⟨_, v, e, _, zp.post (b ≫ j), fun w hw => ?_⟩
  change ptFn (b ≫ j ≫ f) (z w) = _
  rw [l]
  exact hz w hw

variable {p} {Q : FreeRep G} {a : Ac (G.perfection p) X} (R : Twist p a Q)
variable [Good Q.U] [Good (Q.U.perfection p)] [Good (Q.B.perfection p)]
variable [Good R.T] [IsScheme R.T]

def bond : Bond (band p a) Q R.T where
  put u x := ptFn R.proj (duo (up p u) x)
  reg := (((up_pol p).comp Pol.fst).pair Pol.snd).post R.proj
  injective _ _ _ := R.proof.inj _
  equiv g u x := by
    have e : up p (Q.a.act g u) = (Q.a.perfection p).act (up p g) (up p u) :=
      (down_bij p).1 ((low p _).trans ((Q.a.perfection_proj_act p _ _).trans
        (congrArg₂ Q.a.act (low p g) (low p u))).symm)
    rw [e]
    exact R.proof.inv (up p g) (duo (up p u) x)
  kernel {u v x y} e := by
    obtain ⟨g, b, _⟩ := R.proof.proj.unique (duo (up p u) x) (duo (up p v) y) e
    have b' : (Q.a.perfection p).act g (up p u) = up p v := congrArg Prod.fst b
    refine ⟨down p g, ?_⟩
    conv_lhs => rhs; rw [← low p u]
    exact (Q.a.perfection_proj_act p _ _).symm.trans ((congrArg (down p) b').trans (low p v))
  rep y := by
    obtain ⟨V, o, e, z, zp, l⟩ := patch_sec R.proof.proj.surj y
    refine ⟨V, o, e, _, _, zp.one.post (perfection.proj p _), zp.two, fun y hy => ?_⟩
    change ptFn R.proj (duo (up p (down p (z y).1)) _) = _
    rw [high]
    exact l y hy
  reflect {W} v f x hp hr := by
    constructor
    intro D hd i m
    obtain ⟨b, l⟩ := ((up_pol p).comp hp).eval hd i m
    obtain ⟨c, w⟩ := hr.eval hd i m
    let sq := R.proof.pb
    have comm : b ≫ Q.π.perfection p = c ≫ R.base := by
      apply Fog.detect hd
      funext z
      change ptFn (Q.π.perfection p) (ptFn b z) = ptFn R.base (ptFn c z)
      rw [l, w]
      exact (R.proof.q_app _ _).symm
    refine ⟨sq.lift b c comm ≫ prod.snd, fun z => ?_⟩
    let k := ptFn (sq.lift b c comm) z
    have k1 : k.1 = up p (f (ptFn i z)) :=
      (congrArg (fun b => ptFn b z) (sq.lift_fst b c comm)).trans (l z)
    apply R.proof.inj k.1
    change ptFn R.proj k = ptFn R.proj (duo k.1 _)
    rw [k1]
    exact (congrArg (fun c => ptFn c z) (sq.lift_snd b c comm)).trans (w z)

variable {S : Set X.Pt}

lemma stays (h : Stable a S) : (band p a).Stays ⊤ (tr S) :=
  fun g _ x => h.stable (up p g) x

lemma at_low (u x) : (bond R).put (down p u) x = ptFn R.proj (duo u x) := by
  change ptFn R.proj (duo (up p (down p u)) x) = _
  rw [high]

variable [Good X]

lemma tracing (c : IsConstructible S) :
    tr (R.locus S) = (bond R).field (tr S) := by
  rw [Twist.locus, tr_image _ (c.pre_noeth (continuous_ptMap _)), tr_pre]
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨u, x⟩, hx, rfl⟩
    exact ⟨_, x, hx, at_low R u x⟩
  · rintro _ ⟨u, x, hx, rfl⟩
    exact ⟨duo (up p u) x, hx, rfl⟩

lemma locus (h : Stable a S) :
    IsClosed (R.locus S) ∧ ptMap R.proj ⁻¹' (R.locus S) = ptMap prod.snd ⁻¹' S := by
  have c := h.closed.isLocallyClosed.cstr
  have cp : IsConstructible (ptMap (prod.snd : Q.U.perfection p ×ₛ X ⟶ X) ⁻¹' S) :=
    c.pre_noeth (continuous_ptMap _)
  have i : IsConstructible (R.locus S) := PlotAPI.image R.proj cp
  constructor
  · rw [← coat_tr i, tracing R c]
    exact coat_closed ((bond R).closed (stays h) (h.closed.preimage (rat_cont _)))
  · apply of_tr (i.pre_noeth (continuous_ptMap _)) cp
    rw [tr_pre, tr_pre, tracing R c]
    ext ⟨u, x⟩
    change ptFn R.proj (duo u x) ∈ (bond R).field (tr S) ↔ _
    rw [← at_low]
    exact (bond R).mem (stays h) _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Support.Relay
