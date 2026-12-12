module

public import OAI.NumberTheory.Transcendence.Geo.Scheme.FP
public import OAI.NumberTheory.Transcendence.Geo.Point.Basic
import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples

/-!
# Small motions

If endomorphisms of a ring converge to identity (each element is
eventually fixed), each model of finite presentation over that ring
gets an essentially canonical lift of the motion. Here and below things
are needed only as germs: everything commutes *eventually*.

We construct simultaneous motions on models using approximation.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform

open CategoryTheory Limits AlgebraicGeometry Filter

variable {B : Scheme.{0}} {G : Type} (l : Filter G)

public structure Motion (σ : G → (B ⟶ B)) where
  act {X : Scheme} (p : X ⟶ B) : G → (X ⟶ X)
  base {X : Scheme} (p : X ⟶ B) [IsFP p] :
    ∀ᶠ g in l, act p g ≫ p = p ≫ σ g
  comm {X Y : Scheme} (p : X ⟶ B) (q : Y ⟶ B) [IsFP p] [IsFP q] (f : X ⟶ Y) :
    f ≫ q = p → ∀ᶠ g in l, act p g ≫ f = f ≫ act q g
  fixed {X : Scheme} (p : X ⟶ B) [IsFP p] :
    ∀ᶠ g in l, ∀ {T : Scheme} (x : T ⟶ X),
      x ≫ p ≫ σ g = x ≫ p → x ≫ act p g = x
  absolute {X Z : Scheme} (p : X ⟶ B) [IsFP p]
      (f : X ⟶ Z) [LocallyOfFinitePresentation (terminal.from Z)] :
    ∀ᶠ g in l, act p g ≫ f = f

namespace Motion

open Spread

variable {I : Type} [Preorder I] [OrderTop I] {X : Scheme.{0}}

structure Law (S : Tower I) (σ : G → (S.obj ⊤ ⟶ S.obj ⊤))
    (p : X ⟶ S.obj ⊤) (u : G → (X ⟶ X)) : Prop where
  base : ∀ᶠ g in l, u g ≫ p = p ≫ σ g
  fixed : ∀ᶠ g in l, ∀ {T : Scheme} (x : T ⟶ X),
    x ≫ p ≫ σ g = x ≫ p → x ≫ u g = x
  inv {i} (hi : i ≠ ⊤) {Y Z : Scheme} (q : Y ⟶ Z) [LocallyOfFinitePresentation q]
      (a : S.obj i ⟶ Z) (b : X ⟶ Y) :
    b ≫ q = p ≫ S.map le_top ≫ a → ∀ᶠ g in l, u g ≫ b = b

variable [Stages I] (S : Tower I) [S.Good] (σ : G → (S.obj ⊤ ⟶ S.obj ⊤))

lemma exists_law (p : X ⟶ S.obj ⊤) [IsFP p]
    (h : ∀ i : I, i ≠ ⊤ → ∀ᶠ g in l, σ g ≫ S.map (le_top (a := i)) = S.map le_top) :
    ∃ u, Law l S σ p u := by
  classical
  obtain ⟨i,hi,hi'⟩ := (Tower.descendsWith_fp p).family.exists_stage
  obtain ⟨T,q,hq,fp,_,rfl,e⟩ := hi' hi
  cases e
  have := hq.good fp
  have sq := hq (show ⊥ ≤ ⊤ from bot_le)
  change IsPullback _ _ _ (S.map (le_top (a := i))) at sq
  choose u hu using (show ∀ g, ∃ u, σ g ≫ S.map (le_top (a := i)) = S.map le_top →
      u ≫ T.map bot_le = T.map bot_le ∧ u ≫ q ⊤ = q ⊤ ≫ σ g from by
    intro g
    by_cases hg : σ g ≫ S.map (le_top (a := i)) = S.map le_top
    · obtain ⟨u,hu⟩ := sq.exists_lift (T.map bot_le) (q ⊤ ≫ σ g)
        (by rw [sq.w, Category.assoc, hg])
      exact ⟨u,fun _ => hu⟩
    · exact ⟨𝟙 _,fun e => (hg e).elim⟩)
  have hu' := (h i hi).mono hu
  refine ⟨u, hu'.mono (fun _ a => a.2), ?_, ?_⟩
  · filter_upwards [hu'] with g e
    intro Z x hx
    exact sq.hom_ext (by rw [Category.assoc,e.1]) (by rw [Category.assoc,e.2,hx])
  intro k hk Y Z r _ a b eb
  have comm (j) : T.map (le_top (a := j)) ≫ q j = q ⊤ ≫ S.map le_top := hq.w le_top
  obtain ⟨j,hj,kj⟩ := Tower.After.cofinal (hi := hi) k hk
  have e : b ≫ r = T.map le_top ≫ q j ≫ S.map kj ≫ a := by
    rw [← Category.assoc, comm, Category.assoc, S.map_comp_assoc, eb]
  obtain ⟨w,hw,_,c,rfl,_⟩ := (T.descends_map hj r _ b e).exists_stage
  filter_upwards [hu', h w.val (Tower.After.ne hw)] with g hg eg
  have : u g ≫ T.map (le_top (a := w)) = T.map le_top := by
    apply (hq bot_le).hom_ext
    · rw [Category.assoc, T.map_comp]
      exact hg.1
    · rw [Category.assoc, comm, ← Category.assoc, hg.2, Category.assoc, eg]
  rw [← Category.assoc, this]

lemma nonempty
    (h : ∀ i : I, i ≠ ⊤ → ∀ᶠ g in l, σ g ≫ S.map (le_top (a := i)) = S.map le_top) :
    Nonempty (Motion l σ) := by
  classical
  choose u hu using (show ∀ (Y : Scheme) (p : Y ⟶ S.obj ⊤),
      ∃ u, IsFP p → Law l S σ p u from by
    intro Y p
    by_cases hp : IsFP p
    · obtain ⟨u,hu⟩ := exists_law l S σ p h
      exact ⟨u,fun _ => hu⟩
    · exact ⟨fun _ => 𝟙 _, fun e => (hp e).elim⟩)
  refine ⟨fun {_} => u _, fun p hp => (hu _ p hp).base, ?_,
    fun p hp => (hu _ p hp).fixed, ?_⟩
  · intro X Y p q hp hq f e
    obtain ⟨i,hi,T,r,a,fp,sq,_⟩ := (Tower.descendsWith_fp q).exists_stage
    have ha := (hu _ q hq).inv hi r (𝟙 _) a (by rw [sq.w, Category.comp_id])
    have hb := (hu _ p hp).inv hi r (𝟙 _) (f ≫ a) (by
      rw [Category.assoc, sq.w, ← Category.assoc, e, Category.comp_id])
    filter_upwards [ha,hb,(hu _ q hq).base,(hu _ p hp).base] with g ea eb eq ep
    exact sq.hom_ext (by rw [Category.assoc, Category.assoc, ea, eb])
      (by rw [Category.assoc, Category.assoc, e, ep, eq, ← Category.assoc, e])
  · intro X Z p hp f _
    obtain ⟨i,hi⟩ := exists_stage I
    exact (hu _ p hp).inv hi (terminal.from Z) (terminal.from _) f (Subsingleton.elim ..)

public theorem exists_of_ring {R : Type} [CommRing R] (s : G → (R →+* R))
    (h : ∀ x, ∀ᶠ g in l, s g x = x) :
    Nonempty (Motion l (fun g => Sp.map (s g))) := by
  classical
  refine nonempty l (RingTower.fg ℤ R).spec _ ?_
  intro i hi
  obtain ⟨i,rfl⟩ := WithTop.ne_top_iff_exists.mp hi
  filter_upwards [eventually_all_finset i |>.mpr (fun x _ => h x)] with g hg
  let A := Algebra.adjoin ℤ (i : Set R)
  let a := A.val.toRingHom
  change Sp.map (s g) ≫ Sp.map a = Sp.map a
  rw [← Sp.map_comp]
  suffices (s g).comp a = a by rw [this]
  refine RingHom.ext (fun x => ?_)
  rcases x with ⟨x,hx⟩
  change s g x = x
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact hg y hy
  | algebraMap z => simp
  | add _ _ _ _ a b => rw [map_add,a,b]
  | mul _ _ _ _ a b => rw [map_mul,a,b]

end Motion

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform
