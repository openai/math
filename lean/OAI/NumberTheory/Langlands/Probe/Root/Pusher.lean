module

public import OAI.NumberTheory.Langlands.Tread
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Staircase evaluation and the root adjunction
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe.Root
open _root_.CategoryTheory Limits DG

universe u

variable [SeedAPI] (d : ℕ) (T : DGCat.{u}) [Stable T]

abbrev fieldCat := (cat ℤ (one d) T).triCat
abbrev rootCat := (cat ℤ (dims d) T).triCat

structure Pusher where
  up : fieldCat d T ⥤ rootCat d T
  adj : up ⊣ (harvest d T).h
  exact : TriCat.Exact up

variable {d T}

namespace Pusher
set_option backward.isDefEq.lazyProjDelta false

variable (U : Pusher d T) (j : ℤ)

/-- Map on evaluated cells. -/
def enter : see (pt j) ⟶ U.up ⋙ see (diagonal d j) :=
  show _ ⟶ U.up ⋙ see (diagonal d j) from
    (Functor.whiskerRight U.adj.unit (see (pt j))) ≫
      Functor.whiskerLeft _ (eqToHom (see_harvest d T j))

omit [SeedAPI] in
private lemma aux {C D E : TriCat} {F : C ⥤ D} {s t : D ⥤ E} (e : s = t)
    {A X} (f : A ⟶ s.obj (F.obj X)) (h : Stem s f) :
    Stem t (f ≫ (eqToHom e).app _) := by
  subst t
  simpa

omit [SeedAPI] in
private lemma unitStem {C D : TriCat} {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G) (X : C) :
    Stem (X := F.obj X) G (a.unit.app X) := fun Y =>
  (show (a.homEquiv X Y : _ → _) = _ from funext (fun _ => a.homEquiv_unit ..)) ▸ (a.homEquiv X Y).bijective

lemma orchid {X : fieldCat d T} {A} {η : A ⟶ cell X (pt j)}
    (h : Orchid η) :
    Orchid (x := diagonal d j) (X := U.up.obj X) (η ≫ (U.enter j).app X) := by
  have k := unitStem U.adj X
  have stem := aux (C := fieldCat d T) (D := rootCat d T) (E := T.triCat)
    (X := X) (F := U.up) (see_harvest d T j) _ (k.comp _ h)
  rw [Category.assoc] at stem
  exact stem

variable [RectangleAPI.{u}] [OrchidAPI.{u}] {y : Fin d → ℤ}

lemma stair_kernel (v : Stair j y) :
    ∀ X, IsZero (cell X (pt j)) → IsZero (cell (U.up.obj X) y) := by
  refine box_peel (pt j) _ (fun _ z _ => (sees_exact y).isZero (U.exact.isZero z)) ?_
  intro X x hx L η o Z t ih z
  have hL : IsZero (cell L (pt j)) ∧ IsZero (cell (U.up.obj L) y) := by
    obtain ⟨k,rfl⟩ : ∃ k, x = pt k := ⟨x (),rfl⟩
    obtain ⟨lo,hi⟩ : j ≤ k ∧ k ≤ j+d := hx ()
    obtain rfl|lt := lo.eq_or_lt
    · have l : IsZero L := (IsZero.iff_id_eq_zero _).mpr ((o L).1 (z.eq_of_src _ _))
      exact ⟨(sees_exact _).isZero l,(sees_exact _).isZero (U.exact.isZero l)⟩
    · exact ⟨o.zero (fun _ => hi) (fun a => lt.not_ge (a ())),
        stair_gap (U.orchid _ o) v lt hi⟩
  obtain ⟨e⟩ := (t.map (sees_exact (pt j))).iso₂ hL.1
  obtain ⟨b⟩ := ((t.map U.exact).map (sees_exact y)).iso₂ hL.2
  exact (ih (z.of_iso e.symm)).of_iso b


/-- The evaluation fan. -/
def strand (m : Monom (dims d) (diagonal d j) y) :
    see (pt j) ⟶ U.up ⋙ see y :=
  U.enter j ≫ Functor.whiskerLeft _ ((panel _ _ _).map m.edge)

lemma petals (v : Stair j y) (X : fieldCat d T) :
    Petals (fun m : Monom (dims d) (diagonal d j) y => (U.strand j m).app X) := by
  obtain ⟨L,η,f,o,e,g⟩ := peel X (pt j)
  obtain ⟨Z,_,t⟩ := (fieldCat d T).cone f
  have z : IsZero (cell Z (pt j)) := (sees_exact (pt j) t).iso₁_iff.mp g
  have iso : IsIso ((U.up ⋙ see y).map f) :=
    (sees_exact y (U.exact t)).iso₁ (U.stair_kernel j v Z z)
  have p := (U.orchid j o).petals (y := y) (fun i =>
    (v.bounds i).1.trans (by simp))
  refine @Petals.of_iso _ _ _ _ _ _ _ _ p (𝟙 _) ((U.up ⋙ see y).map f) _ iso _ ?_
  intro m
  have n := (U.strand j m).naturality f
  erw [Category.assoc,Category.assoc]
  change η ≫ _ = _
  erw [← Category.assoc ((U.enter j).app L)]
  change η ≫ (U.strand j m).app L ≫ _ = _
  erw [← n,← Category.assoc,e]


end Pusher
end OAI.NumberTheory.Langlands.Probe.Root

namespace OAI.NumberTheory.Langlands.Probe.Root

open _root_.CategoryTheory Limits DG

universe u

/-- The fixed multiplicity indexing set. -/
abbrev Tuft (d : ℕ) := Monom (dims d) (diagonal d 0) (stair d 0)

-- Use a lemma rather than declaring an instance for an abbreviation.
lemma tuft_ne (d) : Nonempty (Tuft d) :=
  ⟨{
    pow := fun i k => if k = 0 then i.val else (0 : ℤ)
    nonneg := by intro i k; simp; split <;> simp
    degree := fun i => by simp [diagonal,stair]
  }⟩

def mult (d : ℕ) := Nat.card (Tuft d)

lemma mult_pos (d) : 0 < mult d := by have := tuft_ne d; exact Nat.card_pos

variable {d : ℕ} {j : ℤ} {y : Fin d → ℤ}

lemma Stair.tuft (v : Stair j y) :
    Nonempty (Tuft d ≃ Monom (dims d) (diagonal d j) y) := by
  let f (i) : Fin d := ⟨(y i - j).toNat,by have := v.bounds i; omega⟩
  have eq (i) : ((f i).val : ℤ) = y i - j :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (v.bounds i).1)
  have inj : Function.Injective f := by
    intro i k h
    apply v.inj
    have e := eq i
    rw [h,eq] at e
    omega
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨{
    toFun := fun m => ⟨fun i => m.pow (e i),fun i => m.nonneg (e i),fun i => ?_⟩
    invFun := fun m => ⟨fun i => m.pow (e.symm i),fun i => m.nonneg (e.symm i),fun i => ?_⟩

    left_inv := by
      intro m
      ext i k
      exact congrArg (fun l => m.pow l k) (e.apply_symm_apply i)
    right_inv := by
      intro m
      ext i k
      exact congrArg (fun l => m.pow l k) (e.symm_apply_apply i)
  }⟩
  · exact (m.degree _).trans (by simpa [stair,diagonal,e] using eq i)
  · exact (m.degree _).trans ((eq _).symm.trans (by
      change ((e (e.symm i)).val : ℤ) = _
      simp [stair,diagonal]))

variable [SeedAPI] {T : DGCat.{u}} [Stable T] [RectangleAPI.{u}] [OrchidAPI.{u}]
    (U : Pusher d T)

lemma Pusher.copies (v : Stair j y) (X) :
    Copies (Tuft d) (cell X (pt j)) (cell (U.up.obj X) y) :=
  ((U.petals j v X).reindex v.tuft.some).copies

lemma Pusher.reflect {X} (z : IsZero (U.up.obj X)) : IsZero X := by
  refine box_detects (pt 0) (fun x _ => ?_)
  have := tuft_ne d
  obtain ⟨r⟩ := (U.copies (stair_ok d (x ())) X).retract
  exact (IsZero.iff_id_eq_zero _).mpr (show 𝟙 (cell X (pt (x ()))) = 0 from by
    rw [← r.retract,((sees_exact _).isZero z).eq_of_src r.r 0,comp_zero])

end OAI.NumberTheory.Langlands.Probe.Root
