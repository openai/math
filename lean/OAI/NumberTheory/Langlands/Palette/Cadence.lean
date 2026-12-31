module

public import OAI.NumberTheory.Langlands.CohomBridge
public import OAI.NumberTheory.Langlands.PaletteImage

/-!
# Fiber operations: equivariant contraction and grade-two transgression
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Palette

open Hyper CategoryTheory

variable {A : Arena} {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
  {L : Type} [AddCommGroup L] [Module ℂ L]
  (P : Palette A L) (T : Trial ℂ C L)
  {W : Submodule ℂ L} {R : Arena} {p : A.Hom R}
  {i : ℤ}

lemma sec_injective (X) : Function.Injective ((P.stage T).sections.app X) := by
  unfold stage
  rw [Family.Slot.stage_eq]
  exact Function.LeftInverse.injective (g := Free.aug _ _) (Free.aug_base _ _)

lemma sec_last (X) {x} (hx : A.gr.Homog i x) :
    (P.stage T).sections.app X x ∈ ((P.stage T).upper.last i).s X :=
  ⟨P.slot.internal_base _ _ _ hx, ((P.stage T).sections.app X).homog hx⟩

lemma sec_surj (X) :
    ∀ y ∈ ((P.stage T).upper.last i).s X,
      ∃ x, A.gr.Homog i x ∧ (P.stage T).sections.app X x = y := by
  unfold stage
  rw [Family.Slot.stage_eq]
  intro y hy
  obtain ⟨x,h⟩ := ((P.family.ext T A.relation).tower.last_val_bij i X).2 ⟨y,hy⟩
  exact ⟨x.val,x.prop,congrArg Subtype.val h⟩

lemma gen_homog (X) {x} (hx : (P.family.packetGr T X).Homog i x) :
    ((P.stage T).V.str X).Homog i (P.gen T X x) :=
  (P.slot.degree_gen T A.relation X).pres hx

lemma internal_entry (X x) :
    ((P.stage T).internal.gr X).Homog 2 ((P.stage T).entry.app X x) := by
  rw [entry_gen]
  exact P.slot.internal_gen _ _ _ (P.slot.homog_part T X x)

namespace Input
variable {P T}
  (h : P.Input T J W p) (r : Arena.Presentation p) (s : T.Solve W)

include h

def fill (X) : A →ₗ[ℂ] P.family.packets T X :=
  (P.family.solve s X).comp
    (r.solve.toLinearMap.codRestrict _ (fun x => (h.ker_iff _).mpr (r.test x)))

lemma label_fill (X x) : P.family.label T (h.fill r s X x) = r.solve x := rfl

/-- Splitting degree-wise, solving the base defect as negative of differential. -/
def cadence (X) : A →ₗ[ℂ] (P.stage T).V.obj X :=
  (P.gen T X).comp (h.fill r s X)

lemma d_cadence (X x) : ((P.stage T).V.str X).d (h.cadence r s X x) =
    (P.stage T).sections.app X (-(x - r.sectionL (p x))) :=
  (P.d_gen ..).trans (by rw [label_fill,A.relation_d,r.defect])

lemma val_fill (X x φ) : ∃ w, s.y X w = P.family.valF T (h.fill r s X x) φ :=
  ⟨_,rfl⟩

lemma natural_cadence {X Y : C} {m : T.M.obj Y →ₗ[ℂ] T.M.obj X}
    {f : A.Hom A} {g : R.Hom R}
    (b : P.Bridge T P T f m) (c : r.Comm f g)
    (e : ∀ w, ∃ v, s.y X v = m (s.y Y w))
    (x) :
    b.map (h.cadence r s Y x) = h.cadence r s X (f x) := by
  refine (b.gen _).trans (congrArg _ ?_)
  have eq : P.family.label T (b.packets (h.fill r s Y x)) =
      P.family.label T (h.fill r s X (f x)) :=
    (c.on_solve x).symm
  refine P.family.packets_ext T eq ?_
  intro φ
  have ep := P.family.lift T (b.packets (h.fill r s Y x)) φ
  rw [eq, ← P.family.lift] at ep
  rw [b.valF] at ep ⊢
  obtain ⟨w,hw⟩ := h.val_fill r s Y x (f.arg φ)
  obtain ⟨v,hv⟩ := e w
  obtain ⟨t,ht⟩ := h.val_fill r s X (f x) φ
  rw [← hw, ← ht, ← hv] at ep ⊢
  rw [s.over,s.over] at ep
  rw [Subtype.ext ep]

end Input

/-- Grade two transgression pair. -/
def tie (X) : Submodule ℂ (A.gr.piece 2 × T.M.obj X) where
  carrier := {z | T.p X z.2 = P.σ z.1}
  zero_mem' := by simp
  add_mem' := by rintro ⟨_,_⟩ ⟨_,_⟩; simp; intros; simp_all
  smul_mem' := by rintro _ ⟨_,_⟩; simp; intros; simp_all

def tied (X) : P.tie T X →ₗ[ℂ] P.family.packets T X :=
  P.slot.make T
    (A.simpleQ.toLinearMap ∘ₗ LinearMap.fst .. ∘ₗ (P.tie T X).subtype)
    (LinearMap.snd .. ∘ₗ (P.tie T X).subtype)
    (fun z φ => (P.b_simple z.val.1 φ).trans (congrArg _ z.prop.symm))

lemma label_tied (X z) : P.family.label T (P.tied T X z) = A.simpleQ z.val.1 := rfl

lemma val_tied (X z φ) : P.family.valF T (P.tied T X z) φ = φ 1 • z.val.2 := rfl

def knot (X) : P.tie T X →ₗ[ℂ] (P.stage T).V.obj X :=
  (P.gen T X).comp (P.tied T X)

lemma d_knot (X z) : ((P.stage T).V.str X).d (P.knot T X z) =
    -(P.stage T).sections.app X z.val.1.val :=
  (P.d_gen ..).trans (by rw [label_tied,A.relation_d,A.mu_simpleQ,map_neg])

lemma homog_knot (X z) :
    ((P.stage T).V.str X).Homog 1 (P.knot T X z) :=
  P.gen_homog T X
    (P.slot.homog_make T _ _ _ (A.label_homog.mpr (A.simpleQ_homog z.val.1)))

lemma ker_knot (X) (z : P.tie T X) (x) (h : z.val.1 = 0) (e : z.val.2 = T.i.app X x) :
    P.knot T X z = (P.stage T).entry.app X x := by
  rw [entry_gen]
  refine congrArg (P.gen T X) (P.family.packets_ext T ?_ ?_)
  · rw [label_tied,h,map_zero]; rfl
  · intro φ; rw [val_tied,e]; rfl

lemma bridge_knot {X Y} {m : T.M.obj Y →ₗ[ℂ] T.M.obj X} {f : A.Hom A}
    (b : P.Bridge T P T f m)
    (z : P.tie T Y) (w : P.tie T X)
    (h : (f z.val.1.val) = w.val.1.val) (e : m z.val.2 = w.val.2) :
    b.map (P.knot T Y z) = P.knot T X w := by
  refine (b.gen _).trans (congrArg (P.gen T X) (P.family.packets_ext T ?_ ?_))
  · rw [b.label,label_tied,label_tied,f.mapQ_simpleQ]
    exact congrArg _ (Subtype.ext h)
  · intro φ
    rw [b.valF,val_tied,val_tied,f.arg_apply,map_one,map_smul,e]
    rfl

end OAI.NumberTheory.Langlands.Palette
