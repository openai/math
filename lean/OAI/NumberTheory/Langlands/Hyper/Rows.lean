module

public import OAI.NumberTheory.Langlands.Hyper.H.Zero
public import OAI.NumberTheory.Langlands.Hyper.Grade.Projection
import OAI.NumberTheory.Langlands.Hyper.Truncate
import Mathlib.Tactic.Abel

/-!
# Row-wise acyclicity gives total acyclicity

Elementary spectral-sequence style argument on roofs. We'll apply where the vertical
term-wise inclusion into the diagram has horizontally acyclic complement by contraction.
The `vanish` hypothesis there will be checked on roofs with values concentrated in one degree.

The improvement argument has this form. Given a cochain closed modulo base, in the sense that
*f d - s d f* lands there (we'll need both signs s), and landing in base in output degrees < n:
use the horizontal vanishing to subtract *h d + s d h*, so as to land there in degrees ≤ n.
Do this on refinements. We track these improvements by `Improved`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L : Sys k C}
  {U V W : Coeff k C} {R S T : Res J L} {m : ℤ}

abbrev Coeff.freeze (V : Coeff k C) : Coeff k C where
  toSys := V.toSys
  dg X := { V.dg X with d := 0, degree_d := Grade.degree_zero, dd := fun _ => rfl }
  degree_res := V.degree_res
  d_res u _ := (map_zero (V.res u)).symm

namespace Rows

abbrev Maps (U V : Coeff k C) := ∀ X, U.obj X →ₗ[k] V.obj X

/-- Criterion for a cycle to induce an isomorphism on H. -/
structure Criterion (J : GrothendieckTopology C) (L : Sys k C) (i : Cycle V W 0) where
  p : Maps W V
  cochain : IsCochain W V 0 p
  retract (X x) : p X (i.app X x) = x
  nonneg (X j) (hj : j < 0) (x) : (W.dg X).Homog j x → x = 0
  vanish (R : Res J L) (m j : ℤ) (f : Cycle R.toCoeff W.freeze m) :
    (∀ X x, (W.dg X).Homog j (f.app X x)) →
    (∀ X x, p X (f.app X x) = 0) → H.roof R f = 0

/-! Improvements -/

def defect (s : k) (f : Maps U W) (X) (x) :=
  f X ((U.dg X).d x) - s • (W.dg X).d (f X x)

def Improved (m : ℤ) (s : k) (a : S.Map R) (f : Maps R.toCoeff W) (g : Maps S.toCoeff W) :=
  ∃ h, IsCochain S.toCoeff W (m-1) h ∧
    ∀ X x, f X (a.hom.app X x) - g X x =
      h X ((S.dg X).d x) + s • (W.dg X).d (h X x)

namespace Improved

variable {s : k} {a : S.Map R} {b : T.Map S}
  {f : Maps R.toCoeff W} {g : Maps S.toCoeff W} {g' : Maps T.toCoeff W}

lemma refine (a : S.Map R) (f : Maps R.toCoeff W) :
    Improved m s a f (fun X => f X ∘ₗ a.hom.app X) :=
  ⟨0, .zero, by simp⟩

lemma trans (e : Improved m s a f g) (e' : Improved m s b g g') :
    Improved m s (a.comp b) f g' := by
  obtain ⟨h,hh,eh⟩ := e
  obtain ⟨j,hj,ej⟩ := e'
  refine ⟨_, IsCochain.add (add_zero (m-1) ▸ hh.comp b.hom.cochain) hj, ?_⟩
  intro X x
  change f X (a.hom.app X (b.hom.app X x)) - _ = _
  rw [← sub_add_sub_cancel _ (g X (b.hom.app X x)) _,eh,ej,b.hom.comm]
  simp only [Pi.add_apply, LinearMap.add_apply, LinearMap.comp_apply, map_add, smul_add]
  exact add_add_add_comm ..

lemma defect_eq (e : Improved m s a f g) (X x) :
    defect s g X x = defect s f X (a.hom.app X x) := by
  obtain ⟨h,_,eh⟩ := e
  unfold defect
  rw [a.hom.comm, sub_eq_iff_eq_add.mp (eh ..), sub_eq_iff_eq_add.mp (eh X x)]
  simp only [DG.dd, map_add, map_smul, smul_zero, add_zero, smul_add, map_zero, zero_add]
  abel

end Improved

lemma cochain_d (W : Coeff k C) :
    IsCochain W W 1 (fun X => (W.dg X).d) :=
  ⟨fun u x => (W.d_res u x).symm, fun X => (W.dg X).degree_d⟩

lemma cochain_sub {f g : Maps U W} (hf : IsCochain U W m f) (hg : IsCochain U W m g) :
    IsCochain U W m (f - g) := by
  rw [sub_eq_add_neg, ← neg_one_smul k g]
  exact hf.add (hg.smul _)

variable [CharZero k]

lemma cochain_proj (W : Coeff k C) (j : ℤ) :
    IsCochain W W 0 (fun X => (W.dg X).proj j) :=
  ⟨fun u x => ((W.degree_res u).proj_zero _ x).symm, fun X =>
    Grade.degree_zero_iff.mpr fun t x => by
      induction x using (W.dg X).toGrade.induction with
      | homog i x hx => rw [hx t,map_smul,hx.proj_eq]; split <;> simp [hx t]
      | add => simp_all⟩

namespace Criterion

variable {i : Cycle V W 0} (c : Criterion J L i)

def rel : Maps W W := (Cycle.id W).app - fun X => i.app X ∘ₗ c.p X

omit [CharZero k] in
lemma rel_zero (X x) : c.rel X x = 0 ↔ i.app X (c.p X x) = x :=
  sub_eq_zero.trans eq_comm

omit [CharZero k] in
lemma rel_i (X x) : c.rel X (i.app X x) = 0 :=
  (c.rel_zero ..).mpr (by rw [c.retract])

omit [CharZero k] in
lemma p_rel (X x) : c.p X (c.rel X x) = 0 := by
  change c.p X (x - i.app X _) = _
  rw [map_sub,c.retract,sub_self]

omit [CharZero k] in
lemma idempotent (X x) : c.rel X (c.rel X x) = c.rel X x := by
  change c.rel X x - i.app X _ = _
  rw [c.p_rel,map_zero,sub_zero]

def Low (m n : ℤ) (f : Maps U W) : Prop :=
  ∀ X j x, (U.dg X).Homog j x → j + m < n → c.rel X (f X x) = 0

variable (s : k)

/-- Nullhomotopy of the leading-row projection. -/
lemma leading {f : Maps R.toCoeff W} (hf : IsCochain R.toCoeff W m f)
    (closed : ∀ X x, c.rel X (defect s f X x) = 0)
    {n} (low : c.Low m n f) :
    ∃ S : Res J L, ∃ a : S.Map R, ∃ h, IsCochain S.toCoeff W (m-1) h ∧
      (∀ X x, (W.dg X).Homog n (h X x)) ∧
      ∀ X x, c.rel X ((W.dg X).proj n (f X (a.hom.app X x))) =
        h X ((S.dg X).d x) := by
  have cr : IsCochain W W 0 c.rel :=
    cochain_sub (Cycle.id _).cochain (i.cochain.comp c.cochain)
  let z : Maps R.toCoeff W := fun X => c.rel X ∘ₗ (W.dg X).proj n ∘ₗ f X
  have hz : IsCochain R.toCoeff W m z :=
    zero_add m ▸ (cr.comp (cochain_proj W n)).comp hf
  have zh X x : (W.dg X).Homog n (z X x) :=
    (cr.degree X).pres ((W.dg X).homog_proj n _)
  have zd X x : z X ((R.dg X).d x) = 0 := by
    induction x using (R.gr X).induction with
    | homog j x hx =>
      change c.rel X ((W.dg X).proj n _) = _
      rw [((hf.degree X).homog ((R.dg X).degree_d.homog hx)).proj_eq]
      split
      · have b := closed X x
        rw [defect,map_sub,map_smul] at b
        rw [sub_eq_zero.mp b, ← (c.rel_zero ..).mp (low X j x hx (by omega)),
          i.comm,c.rel_i,smul_zero]
      · exact map_zero _
    | add _ _ hx hy => rw [map_add,map_add,hx,hy,add_zero]
  let Z : Cycle R.toCoeff W.freeze m := ⟨z, ⟨hz.natural,hz.degree⟩, fun X x => (zd X x).symm⟩
  have vanish := c.vanish R m n Z zh (fun X x => c.p_rel X _)
  obtain ⟨S,a,h,hh,eh⟩ := (H.roof_eq_zero ..).mp vanish
  have hh' : IsCochain S.toCoeff W (m-1) h := ⟨hh.natural,hh.degree⟩
  refine ⟨S,a,_,zero_add (m-1) ▸ (cochain_proj W n).comp hh',
    fun X x => (W.dg X).homog_proj n _, ?_⟩
  intro X x
  have eq : z X (a.hom.app X x) = h X ((S.dg X).d x) :=
    (eh X x).trans (zero_add _)
  change z X (a.hom.app X x) = (W.dg X).proj n _
  rw [← eq,(zh X _).proj_self]

lemma step {f : Maps R.toCoeff W} (hf : IsCochain R.toCoeff W m f)
    (closed : ∀ X x, c.rel X (defect s f X x) = 0)
    {n} (low : c.Low m n f) :
    ∃ S : Res J L, ∃ a : S.Map R, ∃ g, IsCochain S.toCoeff W m g ∧
      Improved m s a f g ∧ c.Low m (n+1) g := by
  obtain ⟨S,a,h,hh,hom,eq⟩ := c.leading s hf closed low
  refine ⟨S,a,_, cochain_sub (add_zero m ▸ hf.comp a.hom.cochain) (.add
    (sub_add_cancel m 1 ▸ hh.comp (cochain_d S.toCoeff))
    ((show 1+(m-1) = m by omega) ▸ ((cochain_d W).comp hh).smul s)),
    ⟨h,hh,fun _ _ => sub_sub_cancel ..⟩, ?_⟩
  intro X j x hx hj
  have ax := (a.hom.degree X).pres hx
  have hx0 := (hom X x).zero_of_ne ((hh.degree X).homog hx) (by omega)
  change c.rel X (f X (a.hom.app X x) -
    (h X ((S.dg X).d x) + s • (W.dg X).d (h X x))) = 0
  rw [hx0,map_zero,smul_zero,add_zero,← eq,map_sub,c.idempotent,
    ((hf.degree X).homog ax).proj_eq]
  split
  · exact sub_self _
  · rw [map_zero, sub_zero]; exact low X j _ ax (by omega)

lemma improve {f : Maps R.toCoeff W} (hf : IsCochain R.toCoeff W m f)
    (closed : ∀ X x, c.rel X (defect s f X x) = 0) :
    ∃ S : Res J L, ∃ a : S.Map R, ∃ g, IsCochain S.toCoeff V m g ∧
      Improved m s a f (fun X => i.app X ∘ₗ g X) := by
  have aux (n : ℕ) : ∃ S : Res J L, ∃ a : S.Map R, ∃ g, IsCochain S.toCoeff W m g ∧
      Improved m s a f g ∧ c.Low m n g := by
    induction n with
    | zero =>
      refine ⟨R,.id R,f,hf,.refine (.id R) f, ?_⟩
      intro X j x hx hj
      rw [c.nonneg X _ hj _ ((hf.degree X).homog hx),map_zero]
    | succ n ih =>
      obtain ⟨S,a,g,hg,e,low⟩ := ih
      obtain ⟨T,b,t,ht,et,lt⟩ := c.step s hg (fun X x => by rw [e.defect_eq,closed]) low
      exact ⟨T,a.comp b,t,ht,e.trans et,lt⟩
  obtain ⟨S,a,g,hg,e,low⟩ := aux (m.toNat+1)
  obtain ⟨T,np,⟨b⟩⟩ := S.refine_nonpos
  refine ⟨T,a.comp b,_, zero_add m ▸ c.cochain.comp (add_zero m ▸ hg.comp b.hom.cochain), ?_⟩
  suffices (fun X => i.app X ∘ₗ c.p X ∘ₗ g X ∘ₗ b.hom.app X) =
      (fun X => g X ∘ₗ b.hom.app X) by
    rw [this]
    exact e.trans (.refine b g)
  funext X
  refine LinearMap.ext fun x => (c.rel_zero ..).mp ?_
  induction x using (T.gr X).induction with
  | homog j x hx =>
    by_cases hj : 0 < j
    · rw [np hx hj]; simp
    exact low X j _ ((b.hom.degree X).pres hx) (by omega)
  | add _ _ hx hy => simp only [map_add,hx,hy,add_zero]

omit [CharZero k] in
include c in
lemma same_defect {f : Maps R.toCoeff W} {g : Maps S.toCoeff V} {a : S.Map R}
    (e : Improved m s a f (fun X => i.app X ∘ₗ g X))
    (X x) (y) (hy : defect s f X (a.hom.app X x) = i.app X y) :
    defect s g X x = y := by
  have inj : Function.Injective (i.app X) :=
    Function.LeftInverse.injective (c.retract X)
  apply inj
  rw [← hy, ← e.defect_eq, defect, defect,map_sub,map_smul,← i.comm]
  rfl

include c

lemma surjective : Function.Surjective (H.post (J := J) (L := L) i) := by
  intro x
  induction x using H.induction with
  | add _ _ hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨x+y,map_add ..⟩
  | roof R m f =>
    have df X x : defect 1 f.app X x = 0 := by
      rw [defect,one_smul,f.comm,sub_self]
    obtain ⟨S,a,g,hg,e⟩ := c.improve 1 f.cochain (fun X x => by rw [df,map_zero])
    let z : Cycle S.toCoeff V m := ⟨g,hg,fun X x => by
      have d := c.same_defect _ e X x 0 (by rw [df,map_zero])
      rw [defect,one_smul,sub_eq_zero] at d
      exact d.symm⟩
    refine ⟨H.roof S z, ?_⟩
    obtain ⟨h,hh,eq⟩ := e
    symm
    rw [H.post_roof, ← H.roof_cast _ (zero_add m), ← H.roof_refine a f,
      ← sub_eq_zero, ← map_sub]
    refine Cycle.Null.roof_zero ⟨h,hh,fun X x => (eq X x).trans ?_⟩
    rw [one_smul,add_comm]

lemma injective_roof (f : Cycle R.toCoeff V m) (h : H.post i (H.roof R f) = 0) :
    H.roof R f = 0 := by
  rw [H.post_roof, ← H.roof_cast _ (zero_add m), H.roof_eq_zero] at h
  obtain ⟨S,a,j,hj,dj⟩ := h
  have dj' X x : defect (-1) j X x = i.app X (f.app X (a.hom.app X x)) := by
    rw [defect, neg_one_smul,sub_neg_eq_add,add_comm]
    exact (dj X x).symm
  obtain ⟨T,b,g,hg,e⟩ := c.improve (-1) hj (fun X x => by rw [dj',c.rel_i])
  refine (H.roof_eq_zero ..).mpr ⟨T,a.comp b,g,hg,fun X x => ?_⟩
  exact (c.same_defect _ e X x _ (dj' X _)).symm.trans
    (by rw [defect,neg_one_smul,sub_neg_eq_add,add_comm])

lemma injective : Function.Injective (H.post (J := J) (L := L) i) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => (H.gr ..).proj_ext fun m => ?_
  obtain ⟨R,f,hf⟩ := H.exists_roof ((H.gr ..).homog_proj m x)
  rw [map_zero, ← hf]
  exact c.injective_roof f (by rw [hf, ← (H.degree_post i).proj_zero,hx,map_zero])

theorem bijective : Function.Bijective (H.post (J := J) (L := L) i) :=
  ⟨c.injective,c.surjective⟩

end Criterion
end Rows
end OAI.NumberTheory.Langlands.Hyper
