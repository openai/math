module

public import OAI.NumberTheory.Langlands.Hyper.BiWord
public import OAI.NumberTheory.Langlands.Hyper.Internal.Upper.Last
public import OAI.NumberTheory.Langlands.Hyper.Entry

/-!
# Diagonal of free extensions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] [CharZero k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C}
  {L : Type} [AddCommGroup L] [Module k L] {T : Trial k C L}
  {Q F : Type} [AddCommGroup Q] [Module k Q] [AddCommGroup F] [Module k F]
  {P : Family k Q F L}
  {A B : Type} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {a : Signed k A} {b : Signed k B}
  (r : Attach a.dga P.gr) {W : Submodule k L}

namespace Tower

variable (s : Tower a.dga C)

/-- Canonical internal grading of towers. -/
abbrev internal : InternalAlg s.V where
  gr X := (s.rel X).internal
  res {_ Y} u := (s.rel Y).map_internal _ _ _ (s.gen.degree u) (s.compatible u)
  spin X t := Grade.degree_zero_iff.mpr fun z x => (((s.rel X).twirl z).act.scale t x).symm
  d X := Grade.degree_zero_iff.mpr fun z x => (((s.rel X).twirl z).act.commute x).symm
  one t X := map_one ((s.rel X).twirl t).act
  mul t X := map_mul ((s.rel X).twirl t).act

lemma upper : s.internal.Upper := fun _ _ _ _ => Attach.upper _

def last_val (i X) : a.piece i →ₗ[k] (s.upper.last i).coeff.obj X :=
  ((Free.base _ _).toLinearMap.comp (a.piece i).subtype).codRestrict _
    fun x => ⟨(s.rel X).internal_base x.prop, (Free.incl _ _).homog x.prop⟩

lemma last_val_bij (i X) : Function.Bijective (s.last_val i X) := by
  constructor
  · intro x y e
    have h := congrArg (fun z => Free.aug _ _ z.val) e
    change Free.aug a (s.gen.gr X) (Free.base _ _ x.val) = Free.aug _ _ (Free.base _ _ y.val) at h
    rw [Free.aug_base,Free.aug_base] at h
    exact Subtype.ext h
  · intro x
    exact ⟨⟨_,(Free.aug _ _).homog x.prop.2⟩,
      Subtype.ext ((s.rel X).last x.prop.1 x.prop.2)⟩

/-- Top filtration (regarded as a subspace of RingH). -/
abbrev top (J) (i) := (s.upper.top J i).map RingH.ofH.toLinearMap

lemma top_diag {i x} (hx : x ∈ s.top J i) :
    s.internal.Diag x ∧ (RingH.signed J _).Homog i x :=
  let ⟨_,hx,e⟩ := hx; e ▸ s.upper.top_diag hx

end Tower

namespace Labelled

variable {g : Grade k Q} {w : Attach a.dga g} (E : Labelled C w)

abbrev chart (i) : Chart (E.tower.upper.last i).coeff i (a.piece i) where
  τ := fun _ _ _ => id
  inj _ := Function.injective_id
  val := E.tower.last_val i
  natural u x := Subtype.ext (E.tower.res_base u x)
  bij := E.tower.last_val_bij i
  pure X := E.tower.upper.pure_last X _
  zero X := E.tower.upper.zero_last X _

variable (h : Whole J)

include h in
lemma settled (i) : (E.chart i).Settled J LinearMap.id where
  witness := h.witness
  inj := Function.injective_id
  fixed _ _ := rfl
  solid := h.plain

lemma top_param (i) (x : a.piece i) :
    RingH.ofH (E.tower.upper.param (E.settled h i) x) = E.base.cls J x := by
  apply RingH.Rep.eq _ (E.base.rep J x.prop) (fun _ => rfl)
  obtain ⟨f,e,hf⟩ := E.tower.upper.param_rep (E.settled h i) x
  exact ⟨f,congrArg RingH.ofH e,hf⟩

include h in
lemma top_iff (i) (x) :
    x ∈ E.tower.top J i ↔ ∃ y, a.Homog i y ∧ E.base.cls J y = x := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨y,rfl⟩ := (E.tower.upper.top_param (E.settled h i)).mp hz
    exact ⟨y,y.prop,(E.top_param h i y).symm⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,(E.tower.upper.top_param (E.settled h i)).mpr ⟨⟨_,hy⟩,rfl⟩,
      E.top_param h i _⟩

include h in
lemma diag_base (x) : E.tower.internal.Diag (E.base.cls J x) := by
  induction x using a.induction with
  | homog i x hx => exact (E.tower.top_diag ((E.top_iff h i _).mpr ⟨x,hx,rfl⟩)).1
  | add _ _ hx hy =>
    intro t
    rw [map_add,map_add,hx t,hy t,map_add]

end Labelled

lemma Internal.weight_of_post {V W : Coeff k C} {i m} (a : Internal W) (f : Cycle V W m)
    (hf : ∀ X x, (a.gr X).Homog i (f.app X x)) (x : AbsH J V) :
    a.Weight i (H.post f x) := by
  let g := (a.piece i).lift f hf
  refine weight_iff.mpr ⟨H.post g x,?_⟩
  rw [H.post_post]
  exact LinearMap.congr_fun (H.post_congr (zero_add _) (fun _ _ => rfl)) _

namespace Family.Slot

variable {i : ℤ} (s : P.Slot i)

lemma internal_entry (X x) :
    ((P.ext T r).tower.internal.gr X).Homog (i+1) ((s.entry T r).app X x) :=
  Attach.internal_gen _ (s.homog_part T X x)

lemma diag_mark (g : T.Good J) (l) :
    (P.ext T r).tower.internal.Diag (s.mark r g l) := by
  rw [mark_apply,InternalAlg.diag_ofH, Internal.diag_iff _ ((H.degree_post _).homog
    (g.boundary l).prop), add_comm]
  exact Internal.weight_of_post _ _ (s.internal_entry r) _

end Family.Slot
end OAI.NumberTheory.Langlands.Hyper
