module

public import OAI.NumberTheory.Langlands.Hyper.HyperSplit
import OAI.NumberTheory.Langlands.Hyper.Box.BoxSupport
import OAI.NumberTheory.Langlands.Hyper.Columns.Lens
import OAI.NumberTheory.Langlands.Hyper.Paint

/-!
# Splitting via column disjointness, P3 §22

Given a target DGA under the kernel extension (ultimately the kernel extension itself), use
vertex decomposition of the labels to map to its diagram `copies` via stalks, then
identify diagram hypercohomology with target cohomology.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] [CharZero k]


namespace Labelled.Kernel

variable {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C}
  {A Q : Type} [Ring A] [Algebra k A] [AddCommGroup Q] [Module k Q]
  {a : DGA k A} {g : Grade k Q} {r : Attach a g} {E : Labelled C r}

open Columns Box

variable {S : E.Kernel} {D : Columns J}
  {B : Type} [Ring B] [Algebra k B] {b : DGA k B} (τ : S.rel.dga.Hom b)

def value : a.Hom b := τ.comp S.rel.embedding

def added : S.K →ₗ[k] B :=
  τ.toLinearMap ∘ₗ Free.gen _ _

lemma degree_added : S.gr.Degree b.toGrade 0 (added τ) :=
  τ.degree.comp (Free.degree_gen _ _)

lemma d_added (x) : b.d (added τ x) = value τ (r.d x) :=
  (τ.commute _).trans (congrArg τ (S.rel.d_gen x))

def rule : Attach b g where
  d := (value τ).toLinearMap ∘ₗ r.d
  degree := (value τ).degree.comp r.degree
  closed x := by
    change b.d (value τ (r.d x)) = 0
    rw [(value τ).commute,r.closed,map_zero]

abbrev crowd := copies (rule τ)

namespace Paint

variable (P : S.Paint D)

def composite (p) (i : D.Near (boxFrame.w p)) :
    E.gen.obj (D.X i.i) →ₗ[k] (crowd τ).V.obj p :=
  (Free.base _ _).toLinearMap ∘ₗ added τ ∘ₗ P.part _ +
    Free.gen _ _ ∘ₗ P.emit p i

lemma degree_composite (p i) :
    (E.gen.gr _).Degree ((crowd τ).V.str p).toGrade 0 (P.composite τ p i) :=
  ((Free.incl _ _).degree.comp ((degree_added τ).comp (P.part_degree _))).add
    ((Free.degree_gen _ _).comp (P.emit_degree p i))

lemma d_composite (p i x) :
    ((crowd τ).V.str p).d (P.composite τ p i x) =
      Free.base _ _ (value τ (r.d (E.q _ x))) := by
  change ((crowd τ).tower.rel p).dga.d
    (Free.base _ _ (added τ (P.part _ x)) + Free.gen _ _ (P.emit p i x)) = _
  rw [map_add,Attach.d_base,d_added,Attach.d_gen,
    ← P.emit_total p i x,map_add,map_add,map_add]
  rfl

def node (p) (i : D.Near (boxFrame.w p)) :
    (E.V.str (D.X i.i)).Hom ((crowd τ).V.str p) :=
  (E.tower.rel _).lift (((crowd τ).tower.rel p).embedding.comp (value τ))
    _ (P.degree_composite τ p i) (P.d_composite τ p i)

lemma node_base (p i x) :
    P.node τ p i (Free.base _ _ x) = Free.base _ _ (value τ x) := by
  erw [node,Attach.lift_base]; rfl

lemma node_gen (p i x) :
    P.node τ p i (Free.gen _ _ x) =
      Free.base _ _ (added τ (P.part _ x)) + Free.gen _ _ (P.emit p i x) := by
  erw [node,Attach.lift_gen]; rfl

lemma everywhere {U Y : Type*} [AddCommGroup U] [Module k U] [Ring Y] [Algebra k Y]
    {h : Grade k U} {d : DGA k Y} (l : Attach a h) (f g : l.dga.Hom d)
    (base : ∀ x, f (Free.base _ _ x) = g (Free.base _ _ x))
    (gen : ∀ x, f (Free.gen _ _ x) = g (Free.gen _ _ x)) (x) : f x = g x :=
  DFunLike.congr_fun (l.ext base gen) x

def lens : D.Lens boxFrame E.V (crowd τ).V where
  app := P.node τ
  edge p i j e := by
    refine everywhere (E.tower.rel _) ((P.node τ p j).comp (E.V.res (D.edge e)))
      (P.node τ p i) (fun x => ?_) (fun x => ?_)
    · rw [DGA.Hom.comp_apply,E.tower.res_base,node_base,node_base]; rfl
    · rw [DGA.Hom.comp_apply,E.tower.res_gen,node_gen,node_gen,
        P.part_natural,P.emit_natural p i j e]
  nat {p q} u i := by
    refine everywhere (E.tower.rel _) (((crowd τ).V.res u).comp (P.node τ q i))
      (P.node τ p (D.widen (boxFrame.incl u) i)) (fun x => ?_) (fun x => ?_)
    · rw [DGA.Hom.comp_apply,node_base,node_base,(crowd τ).tower.res_base]; rfl
    · rw [DGA.Hom.comp_apply,node_gen,node_gen,map_add,(crowd τ).tower.res_base,
        (crowd τ).tower.res_gen,← P.emit_res u]
      rfl

lemma base (x) :
    (P.lens τ).onRing (E.base.onCoh J x) = (crowd τ).base.onCoh ⊥ ((value τ).onCoh x) :=
  (P.lens τ).sections E.base (crowd τ).base (value τ) (fun p i x => P.node_base τ p i x) x

lemma lift (L : S.Lift) (x) :
    (P.lens τ).onRing (L.sec.onCoh J x) = (crowd τ).base.onCoh ⊥ (τ.onCoh x) := by
  refine (P.lens τ).sections _ _ _ (fun p i => ?_) x
  refine everywhere S.rel ((P.node τ p i).comp (L.map _))
    (((crowd τ).base.app p).comp τ) (fun y => ?_) (fun y => ?_)
  · rw [DGA.Hom.comp_apply,L.map_base,node_base]; rfl
  · rw [DGA.Hom.comp_apply,L.map_gen,node_gen,P.part_lift,P.emit_lift,map_zero,add_zero]
    rfl

variable (m : r.Mark) (h : b.Hom b)
  (equiv : ∀ x, τ ((S.markK m).act x) = h (τ x))

include equiv

lemma value_act (x) : value τ (m.f x) = h (value τ x) :=
  (congrArg τ ((S.markK m).act_base x).symm).trans (equiv _)

lemma added_act (x) : added τ (S.gr.mark m.c x) = h (added τ x) :=
  (congrArg τ ((S.markK m).act_gen x).symm).trans (equiv _)

abbrev target : (rule τ).Mark where
  c := m.c
  f := h
  eq x := (congrArg (value τ) (m.eq x)).trans (value_act τ m h equiv _)

lemma act (x) :
    (P.lens τ).onRing (RingH.post (E.act m) x) =
      RingH.post ((crowd τ).act (target τ m h equiv)) ((P.lens τ).onRing x) := by
  refine (P.lens τ).post _ _ (fun p i => ?_) x
  refine everywhere (E.tower.rel _) ((P.node τ p i).comp ((E.act m).app _))
    ((((crowd τ).act (target τ m h equiv)).app p).comp (P.node τ p i))
    (fun y => ?_) (fun y => ?_)
  · rw [DGA.Hom.comp_apply,DGA.Hom.comp_apply,E.act_base,node_base,node_base,
      (crowd τ).act_base,value_act τ m h equiv]
  · rw [DGA.Hom.comp_apply,DGA.Hom.comp_apply,E.act_gen,node_gen,node_gen,
      map_add,(crowd τ).act_base,(crowd τ).act_gen,
      ← (P.part_degree _).mark, ← (P.emit_degree _ _).mark,
      added_act τ m h equiv]

end Paint

lemma act_coh (E : Labelled C r) (J : GrothendieckTopology C) (m : r.Mark) (x) :
    RingH.post (E.act m) (E.base.onCoh J x) = E.base.onCoh J (m.f.onCoh x) := by
  obtain ⟨x,rfl⟩ := a.surj_q x
  induction x using a.Z.induction with
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | homog j x hx =>
    rw [DGA.Hom.onCoh_q]
    exact ((E.base.rep_q J (a.homog_Z.mp hx)).post (E.act m)).eq
      (E.base.rep_q J (a.homog_Z.mp (m.f.onZ.homog hx))) fun X => E.act_base m X x

/-- Factor through the target diagram. -/
lemma realize (det : S.Detected J) (hb : b.From 0) (hg : g.From 1) :
    ∃ p : (RingH.signed J E.V).Hom b.coh,
      (∀ x, p (E.base.onCoh J x) = (value τ).onCoh x) ∧
      (∀ (L : S.Lift) x, p (L.sec.onCoh J x) = τ.onCoh x) ∧
      ∀ (m : r.Mark) (h : b.Hom b), (∀ x, τ ((S.markK m).act x) = h (τ x)) →
        ∀ x, p (RingH.post (E.act m) x) = h.onCoh (p x) := by
  obtain ⟨D,⟨P⟩⟩ := paint det
  let s := (crowd τ).base.onCoh ⊥
  have hs : Function.Bijective s := Box.support (rule τ) hb hg
  let p := (s.inverse hs).comp (P.lens τ).onRing
  have eq x : s (p x) = (P.lens τ).onRing x := s.apply_inverse hs _
  refine ⟨p,fun x => hs.1 ((eq _).trans (P.base τ x)),
    fun L x => hs.1 ((eq _).trans (P.lift τ L x)), fun m h e x => hs.1 ?_⟩
  rw [eq, P.act τ m h e, ← eq]
  exact act_coh (crowd τ) ⊥ (Paint.target τ m h e) (p x)

lemma coh_id (x) : (DGA.Hom.id a).onCoh x = x := by
  obtain ⟨x,rfl⟩ := a.surj_q x
  rfl

lemma solve (det : S.Detected J) (ha : a.From 0) (hg : g.From 1) :
    Nonempty (S.Splitting J) := by
  have nonneg : ∀ i x, S.rel.dga.Homog i x → i < 0 → x = 0 := by
    apply Free.homog_induction
    · intro i x hx hi
      rw [ha hi hx,map_zero]
    · intro i x hx hi
      have h : g.Homog i x := fun t => congrArg Subtype.val (hx t)
      rw [show x = 0 from Subtype.ext (hg (by omega) h), map_zero]
    · intro _ _ _ _ _ hx hy hi; rw [hx hi,hy hi,add_zero]
    · intro i j x y _ _ hx hy h
      rcases lt_or_ge i 0 with hi | hi
      · rw [hx hi,zero_mul]
      · rw [hy (by omega),mul_zero]
  obtain ⟨p,base,lift,act⟩ := realize (.id _) det (fun _ h _ hx => nonneg _ _ hx h) hg
  exact ⟨⟨p,base,fun L x => (lift L x).trans (coh_id _), fun m => act m _ (fun _ => rfl)⟩⟩

end Labelled.Kernel

/-- Column splitting (P3 §22). -/
public theorem splitResult : SplitResult where
  split := Labelled.Kernel.solve

end OAI.NumberTheory.Langlands.Hyper
