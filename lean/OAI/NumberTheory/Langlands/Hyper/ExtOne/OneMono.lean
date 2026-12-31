module

public import OAI.NumberTheory.Langlands.Hyper.Descend
public import OAI.NumberTheory.Langlands.Hyper.ExtOne
import OAI.NumberTheory.Langlands.Hyper.Truncate
import OAI.NumberTheory.Langlands.Hyper.H.Zero

/-!
# Two injectivity tests in first cohomology
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L : Sys k C}
  [CharZero k] {A B Q : Sys k C} {V : Coeff k C} {i : ℤ}

namespace ExtOne

omit [CharZero k] in
/-- Map first cohomology to hypercohomology, possibly raising degree.
Corresponds to retaining Čech cochains unchanged. -/
def into (u : Cycle (A.single 0) V i) : ExtOne J L A →ₗ[k] H J L V :=
  H.post u ∘ₗ (Submodule.subtype _)

private lemma criterion (u : Cycle (A.single 0) V i)
    (inj : ∀ X, Function.Injective (u.app X))
    (test : ∀ (R : Res J L), Nonpos R.toCoeff →
      ∀ (f : Cycle R.toCoeff (A.single 0) 1) h, IsCochain R.toCoeff V i h →
      (∀ X x, u.app X (f.app X x) =
        (V.dg X).d (h X x) + h X ((R.dg X).d x)) →
      ∀ X x, h X x ∈ LinearMap.range (u.app X)) :
    Function.Injective (into (J := J) (L := L) u) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  suffices hh : ∀ (R : Res J L), Nonpos R.toCoeff →
      ∀ (f : Cycle R.toCoeff (A.single 0) 1), (u.comp f).Null → f.Null by
    change H.post u x.val = 0 at hx
    obtain ⟨R,f,hf⟩ := H.exists_roof x.property
    rw [← hf, H.post_roof] at hx
    obtain ⟨S,a,ha⟩ := (H.roof_eq_zero ..).mp hx
    obtain ⟨T,hT,⟨b⟩⟩ := S.refine_nonpos

    apply Subtype.ext
    rw [← hf, ← H.roof_refine (a.comp b)]
    exact (hh T hT (f.pre (a.comp b).hom) (ha.pre b.hom)).roof_zero
  rintro R hR f ⟨h,ch,eh⟩
  rw [add_sub_cancel_right] at ch
  change ∀ X x, u.app X (f.app X x) = _ at eh
  let e X := LinearEquiv.ofInjective (u.app X) (inj X)
  let g X := (e X).symm.toLinearMap ∘ₗ (h X).codRestrict _ (test R hR f h ch eh X)
  have eq X x : u.app X (g X x) = h X x :=
    congrArg Subtype.val ((e X).apply_symm_apply _)
  refine ⟨g, ⟨?_,?_⟩, ?_⟩
  · intro X Y v x
    apply inj X
    rw [← u.natural, eq, eq, ch.natural]
  · intro X
    rw [sub_self]
    apply Grade.degree_zero_iff.mpr
    intro t x
    apply inj X
    have cancel {y z : V.obj X} (e : (t:k)^i • y = (t:k)^i • z) : y = z := by
      rw [← inv_smul_smul₀ (zpow_ne_zero i t.ne_zero) y, e, inv_smul_smul₀ (zpow_ne_zero i t.ne_zero)]
    apply cancel
    rw [← u.degree X t, eq, eq, ch.degree X t]
  · intro X x
    apply inj X
    rw [map_add, ← u.comm, eq, eq, eh]

/-- If V starts in degree i and the cycles in that degree equal A. -/
lemma into_injective (u : Cycle (A.single 0) V i)
    (inj : ∀ X, Function.Injective (u.app X))
    (low : ∀ X n x, (V.dg X).Homog n x → n < i → x = 0)
    (hit : ∀ X x, (V.dg X).Homog i x → (V.dg X).d x = 0 → x ∈ LinearMap.range (u.app X)) :
    Function.Injective (into (J := J) (L := L) u) := by
  apply criterion u inj
  intro R hR f h ch eh X x
  induction x using (R.dg X).toGrade.induction with
  | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | homog n x hx =>
    have hh := (ch.degree X).homog hx
    rcases lt_trichotomy n 0 with hn|rfl|hn
    · rw [low X _ _ hh (by omega)]; exact Submodule.zero_mem _
    · rw [zero_add] at hh
      apply hit X _ hh
      have dx := hR ((R.dg X).degree_d.homog hx) (by decide)
      have fx : f.app X x = 0 := ((f.degree X).homog hx).zero_of_ne
        (A.homog_single _ _) (by decide)
      have e := eh X x
      rw [fx, map_zero, dx, map_zero, add_zero] at e
      exact e.symm
    · rw [hR hx hn, map_zero]; exact Submodule.zero_mem _

lemma post_injective_of_res (u : A.Hom B)
    (inj : ∀ X, Function.Injective (u.app X))
    (test : ∀ (R : Res J L) (w : R.toSys.Hom B),
      (∀ X x, w.app X ((R.dg X).d x) ∈ LinearMap.range (u.app X)) →
      ∀ X x, (R.dg X).d x = 0 → w.app X x ∈ LinearMap.range (u.app X)) :
    Function.Injective (post (J := J) (L := L) u) := by
  suffices h : Function.Injective (into (J := J) (L := L) u) from
    fun _ _ e => h (congrArg Subtype.val e)
  apply criterion u inj
  intro R hR f h ch eh
  let w : R.toSys.Hom B := Sys.Hom.mk h ch.natural
  have hw := test R w (fun X x => ⟨f.app X x, (eh X x).trans (zero_add _)⟩)
  intro X x
  induction x using (R.dg X).toGrade.induction with
  | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | homog n x hx =>
    by_cases hn : n = 0
    · subst n
      exact hw X x (hR ((R.dg X).degree_d.homog hx) (by decide))
    · rw [((ch.degree X).pres hx).zero_of_ne (B.homog_single _ _) hn]
      exact Submodule.zero_mem _

/-- If the cokernel embeds into a sheaf Q with no Hom from L. -/
lemma post_injective (u : A.Hom B) (v : B.Hom Q)
    (inj : ∀ X, Function.Injective (u.app X))
    (exact : ∀ X y, v.app X y = 0 ↔ y ∈ LinearMap.range (u.app X))
    (hQ : IsSheaf J Q) (zero : ∀ g : L.Hom Q, g = 0) :
    Function.Injective (post (J := J) (L := L) u) := by
  refine post_injective_of_res u inj fun R w hw => ?_
  obtain ⟨g,hg⟩ := R.descend hQ (v.pre w) (fun X x => (exact X _).mpr (hw X x))
  rw [zero g] at hg
  exact fun X x dx => (exact X _).mp (hg X x dx).symm

end ExtOne

end OAI.NumberTheory.Langlands.Hyper
