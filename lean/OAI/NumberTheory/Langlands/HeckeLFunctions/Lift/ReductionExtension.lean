module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Comparison
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CoverMap
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Global

/-! # Reduction of an extension -/

@[expose] public section

noncomputable section

/-!
## Representing sections modulo a submodule by local families
-/

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift

open CategoryTheory FundamentalCurve.Sites

variable {k : Type} [CommRing k] {D D' : Display k} {T : VP D} {T' : VP D'}

/-- Representatives for a global section modulo K. They exist locally everywhere,
are restriction-stable, and are compatible modulo K. We don't require fullness
or saturation of the set of representatives. -/
structure Reps (K : VSub T) where
  has {Y} : VAt T Y → Prop
  res {Y Z} (f : Z ⟶ Y) {x} : has x → has (resm T f x)
  loc (Y) : Locally Y fun Z _ => ∃ x : VAt T Z, has x
  diff {Y} {x y : VAt T Y} : has x → has y → x-y ∈ K.on Y

/-- Within submodule B, there are no global sections modulo K. -/
def VSub.NoGlobal (K B : VSub T) : Prop :=
  ∀ r : Reps K, (∀ ⦃Y x⦄, r.has x → x ∈ B.on Y) → ∀ ⦃Y x⦄, r.has x → x ∈ K.on Y

namespace Reps
variable {K K' : VSub T}

/-- Postcompose by quotient. -/
def mono (r : Reps K) (h : K ≤ K') : Reps K' where
  has := r.has
  res := r.res
  loc := r.loc
  diff hx hy := h _ (r.diff hx hy)


/-- Sum representatives. -/
def add (r s : Reps K) : Reps K where
  has x := ∃ y z, r.has y ∧ s.has z ∧ x=y+z
  res f := by
    rintro _ ⟨_,_,hy,hz,rfl⟩
    exact ⟨_,_,r.res f hy,s.res f hz,map_add ..⟩
  loc Y := ((r.loc Y).and (s.loc Y)).mono fun _ _ ⟨⟨_,hy⟩,⟨_,hz⟩⟩ =>
    ⟨_,_,_,hy,hz,rfl⟩
  diff := by
    rintro _ _ _ ⟨_,_,hy,hz,rfl⟩ ⟨_,_,hy',hz',rfl⟩
    rw [add_sub_add_comm]
    exact (K.on _).add_mem (r.diff hy hy') (s.diff hz hz')

/-- Scale representatives. -/
def smul (c : ℝ) (r : Reps K) : Reps K where
  has x := ∃ y, r.has y ∧ x=c • y
  res f := by
    rintro _ ⟨_,hy,rfl⟩
    exact ⟨_,r.res f hy, map_smul ..⟩
  loc Y := (r.loc Y).mono fun _ _ ⟨_,hy⟩ => ⟨_,_,hy,rfl⟩
  diff := by
    rintro _ _ _ ⟨_,hy,rfl⟩ ⟨_,hy',rfl⟩
    rw [← smul_sub]
    exact (K.on _).smul_mem c (r.diff hy hy')

variable [IsSite D] [IsSite D'] {F : DisplayMap D' D}

/-- Image representatives. -/
def map (r : Reps K) (m : VMor F T T') (L : VSub T')
    (h : ∀ ⦃Y x⦄, x ∈ K.on (F.obj Y) → m.app Y x ∈ L.on Y) :
    Reps L where
  has {Y} x := ∃ y, r.has y ∧ x=m.app Y y
  res f := by
    rintro _ ⟨_,hy,rfl⟩
    exact ⟨_,r.res _ hy,m.natural f _⟩
  loc Y := (Locally.comap F (r.loc _)).mono fun _ _ ⟨_,hy⟩ => ⟨_,_,hy,rfl⟩
  diff := by
    rintro _ _ _ ⟨_,hy,rfl⟩ ⟨_,hy',rfl⟩
    rw [← map_sub]
    exact h (r.diff hy hy')

end Reps

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift

/-! ## Reducing the coefficients of a lift extension -/

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension

open CategoryTheory FundamentalCurve.Sites

variable {k : Type} [CommRing k] {D D' : Display k} {P P' : Type}
  [AddCommGroup P] [Module ℝ P] [AddCommGroup P'] [Module ℝ P']
variable (E : Extension D P) (K : VSub E.D)

/-- Representatives of a global class modulo K with given profile p. -/
def Suits (p : P) (r : Reps K) : Prop :=
  ∀ ⦃X⦄ (d : VAt E.D X), r.has d → ∃ t, E.Lifted t p d

/-- Suitable for reduction: part of some compatible family with profile p. -/
def Ready (p : P) {X} (d : VAt E.D X) : Prop :=
  ∃ r : Reps K, E.Suits K p r ∧ r.has d

variable {E K} {X Y : D.Test} {p p' : P} {d d' : VAt E.D X} {r s : Reps K}

lemma Suits.add (h : E.Suits K p r) (h' : E.Suits K p' s) :
    E.Suits K (p+p') (r.add s) := by
  rintro _ _ ⟨_,_,hx,hy,rfl⟩
  obtain ⟨_,ht⟩ := h _ hx
  obtain ⟨_,ht'⟩ := h' _ hy
  exact ⟨_,ht.add ht'⟩

lemma Suits.smul (c : ℝ) (h : E.Suits K p r) :
    E.Suits K (c • p) (r.smul c) := by
  rintro _ _ ⟨_,hx,rfl⟩
  obtain ⟨_,ht⟩ := h _ hx
  exact ⟨_,ht.smul c⟩

lemma Ready.lifted (h : E.Ready K p d) : ∃ t, E.Lifted t p d :=
  let ⟨_,hr,h⟩ := h; hr d h

lemma Ready.res (h : E.Ready K p d) (f : Y ⟶ X) : E.Ready K p (resm E.D f d) :=
  let ⟨r,hr,h⟩ := h; ⟨r,hr,r.res f h⟩

lemma Ready.add (h : E.Ready K p d) (h' : E.Ready K p' d') :
    E.Ready K (p+p') (d+d') :=
  let ⟨_,hr,h⟩ := h; let ⟨_,hs,h'⟩ := h'
  ⟨_,hr.add hs,_,_,h,h',rfl⟩

lemma Ready.smul (c : ℝ) (h : E.Ready K p d) :
    E.Ready K (c • p) (c • d) :=
  let ⟨_,hr,h⟩ := h; ⟨_,hr.smul c,_,h,rfl⟩

lemma Ready.neg (h : E.Ready K p d) : E.Ready K (-p) (-d) := by
  simpa only [neg_one_smul] using h.smul (-1)

lemma Ready.sub (h : E.Ready K p d) (h' : E.Ready K p' d') :
    E.Ready K (p-p') (d-d') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add h'.neg


lemma Ready.mono {K' : VSub E.D} (h : E.Ready K p d) (le : K ≤ K') :
    E.Ready K' p d :=
  let ⟨r,hr,h⟩ := h; ⟨r.mono le, hr, h⟩

lemma ready_zero {t} (ht : E.Lifted t 0 d) (h : d ∈ K.on X) : E.Ready K 0 d := by
  let r : Reps K :=
    { has := fun {Y} x => x ∈ K.on Y ∧ ∃ u, E.Lifted u 0 x
      res := fun f _ ⟨hx,_,hu⟩ => ⟨K.res f hx, _, hu.res f⟩
      loc := fun _ => Locally.all fun _ _ => ⟨0,(K.on _).zero_mem,_,Lifted.zero ..⟩
      diff := fun hx hy => (K.on _).sub_mem hx.1 hy.1 }
  exact ⟨r,fun _ _ h => h.2,h,t,ht⟩

lemma Ready.zero : E.Ready K 0 (0 : VAt E.D X) :=
  ready_zero (Lifted.zero ..) (K.on _).zero_mem

lemma Ready.of_sub (h : E.Ready K p d) {t'} (ht : E.Lifted t' p d')
    (hd : d'-d ∈ K.on X) : E.Ready K p d' := by
  obtain ⟨_,ht₀⟩ := h.lifted
  have hg := ht.sub ht₀
  rw [sub_self] at hg
  simpa only [sub_add_cancel, zero_add] using (ready_zero hg hd).add h

lemma Global.ready {x d} (h : E.Global x d) (K : VSub E.D) (X) :
    E.Ready K x.2 (d.app X) := by
  let r : Reps K :=
    { has := fun {Y} y => y = d.app Y
      res := fun f _ he => he ▸ d.natural f
      loc := fun _ => Locally.all fun _ _ => ⟨_,rfl⟩
      diff := by rintro _ _ _ rfl rfl; rw [sub_self]; exact (K.on _).zero_mem }
  exact ⟨r,by rintro Y _ rfl; exact ⟨_,h Y⟩, rfl⟩

variable (E K)

/-- Reduction of an extension along K. -/
abbrev reduce : Extension D P where
  T := E.T
  D := E.D
  present :=
    { on := fun _ =>
        { carrier := {z | E.Presented z.1.1 z.1.2 z.2 ∧ E.Ready K z.1.2 z.2}
          zero_mem' := ⟨Presented.zero .., Ready.zero⟩
          add_mem' := fun h h' => ⟨h.1.add h'.1,h.2.add h'.2⟩
          smul_mem' := fun c _ h => ⟨h.1.smul c,h.2.smul c⟩ }
      res := fun _ _ f _ h => ⟨h.1.res f,h.2.res f⟩ }

variable {E K} {t : VAt E.T X}

lemma reduce_presented : (E.reduce K).Presented t p d ↔ E.Presented t p d ∧ E.Ready K p d :=
  Iff.rfl

lemma Lifted.reduce (h : E.Lifted t p d) (hr : E.Ready K p d) :
    (E.reduce K).Lifted t p d :=
  Locally.mono h fun _ f hh => ⟨hh,hr.res f⟩

lemma Lifted.of_reduce (h : (E.reduce K).Lifted t p d) : E.Lifted t p d :=
  Locally.mono h fun _ _ hh => hh.1

lemma Lifts.of_reduce (h : (E.reduce K).Lifts t p) : E.Lifts t p :=
  Locally.mono h fun _ _ ⟨_,hh⟩ => ⟨_,hh.of_reduce⟩

lemma global_reduce_iff {x d} : (E.reduce K).Global x d ↔ E.Global x d :=
  ⟨fun h X => (h X).of_reduce, fun h X => (h X).reduce (h.ready K X)⟩

/-- Inclusion into original extension. -/
def reduceIncl (E : Extension D P) (K : VSub E.D) :
    (E.reduce K).Comparison E (.id D) where
  t := .id _
  d := .id _
  p := .id
  lifted _ _ _ _ h := h.of_reduce
  lifts _ _ _ h := h.of_reduce

variable (E K)

/-- Global sections modulo K with prescribed profile are unique. -/
structure Tight : Prop where
  saturated : K.IsLocal
  mem {X : D.Test} {d : VAt E.D X} : E.Ready K 0 d → d ∈ K.on X

lemma tight_of_noGlobal (B : VSub E.D) (hk : K.IsLocal) (hb : K.NoGlobal B)
    (h : ∀ ⦃X t d⦄, E.Lifted t 0 d → d ∈ B.on X) :
    E.Tight K where
  saturated := hk
  mem := by
    rintro X d ⟨r,hr,hd⟩
    exact hb r (fun _ _ hx => (hr _ hx).elim fun _ ht => h ht) hd

namespace Tight

variable {E K} (H : E.Tight K)
include H

lemma diff (h : E.Ready K p d) (h' : E.Ready K p d') : d-d' ∈ K.on X :=
  H.mem (by simpa using h.sub h')

lemma diff_reduce {t'} (h : (E.reduce K).Lifted t p d)
    (h' : (E.reduce K).Lifted t' p d') : d-d' ∈ K.on X :=
  H.saturated _ _ ((Locally.and h h').mono fun _ _ ⟨hy,hz⟩ => by
    rw [map_sub]
    exact H.diff hy.2 hz.2)

lemma lifted_zero :
    (E.reduce K).Lifted t 0 d ↔ E.Lifted t 0 d ∧ d ∈ K.on X :=
  ⟨fun h => ⟨h.of_reduce,
    by simpa only [sub_zero] using H.diff_reduce h (Lifted.zero ..)⟩,
   fun ⟨ht,hd⟩ => ht.reduce (ready_zero ht hd)⟩

lemma asub_iff :
    d ∈ (E.reduce K).asub.on X ↔ d ∈ E.asub.on X ∧ d ∈ K.on X :=
  H.lifted_zero

end Tight

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension

/-! ## Comparison maps on reductions -/

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension

open CategoryTheory FundamentalCurve.Sites

variable {k : Type} [CommRing k] {D D' : Display k} {P P' : Type}
  [AddCommGroup P] [Module ℝ P] [AddCommGroup P'] [Module ℝ P']
variable (E : Extension D P) (K : VSub E.D)

namespace Comparison

variable {E K} {E' : Extension D' P'} {K' : VSub E'.D} {F : DisplayMap D' D}
  [IsSite D] [IsSite D'] (m : E.Comparison E' F)
  (hk : ∀ ⦃Y x⦄, x ∈ K.on (F.obj Y) → m.d.app Y x ∈ K'.on Y)
include hk

lemma ready {X p d} (h : E.Ready K p d) : E'.Ready K' (m.p p) (m.d.app X d) := by
  obtain ⟨r,hr,hd⟩ := h
  refine ⟨r.map m.d K' hk,?_,d,hd,rfl⟩
  rintro _ _ ⟨_,hy,rfl⟩
  obtain ⟨_,hx⟩ := hr _ hy
  exact ⟨_,m.lifted hx⟩

lemma lifted_reduce {X t p d} (h : (E.reduce K).Lifted t p d) :
    (E'.reduce K').Lifted (m.t.app X t) (m.p p) (m.d.app X d) := by
  refine Lifted.locality ((Locally.comap F h).mono fun Y f hf => ?_)
  rw [m.t.natural, m.d.natural]
  exact (m.lifted hf.1.lifted).reduce (m.ready hk hf.2)

/-- Induced comparison. -/
def reduce : (E.reduce K).Comparison (E'.reduce K') F where
  t := m.t
  p := m.p
  d := m.d
  lifted _ _ _ _ h := m.lifted_reduce hk h
  lifts _ _ _ h := (Locally.comap F h).mono fun Y _ ⟨_,hh⟩ => by
    rw [m.t.natural]
    exact ⟨_,m.lifted_reduce hk (X := Y) hh⟩

@[simp] lemma reduce_t : (m.reduce hk).t = m.t := rfl
@[simp] lemma reduce_p : (m.reduce hk).p = m.p := rfl
@[simp] lemma reduce_d : (m.reduce hk).d = m.d := rfl

end Comparison

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension

/-! ## Reduced presentations on a chart -/

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension

open CategoryTheory FundamentalCurve.Sites

variable {k : Type} [CommRing k] {D D' : Display k} {P P' : Type}
  [AddCommGroup P] [Module ℝ P] [AddCommGroup P'] [Module ℝ P']
variable (E : Extension D P) (K : VSub E.D)

/-- A chart on which presentations survive reduction. -/
structure Chart (X : D.Test) : Prop where
  reaches (Y) : Nonempty (Y ⟶ X)
  ready {t p} {d : VAt E.D X} : E.Presented t p d → E.Ready K p d

variable {E K} {X : D.Test} {p : P} {d : VAt E.D X}

lemma Chart.presented (h : E.Chart K X) {t} :
    (E.reduce K).Presented t p d ↔ E.Presented t p d :=
  ⟨fun hx => hx.1, fun hx => ⟨hx,h.ready hx⟩⟩

lemma Chart.has (h : E.Chart K X) {x : E.GL} (hx : E.Presented (x.1.app X) x.2 d) :
    (E.reduce K).Has x := by
  intro Y
  obtain ⟨f⟩ := h.reaches Y
  rw [← x.1.natural f]
  exact ((h.presented.mpr hx).res f).lifted.lifts

lemma Chart.mono (h : E.Chart K X) {K' : VSub E.D} (hk : K ≤ K') : E.Chart K' X where
  reaches := h.reaches
  ready hx := (h.ready hx).mono hk

lemma Lifted.ready_of_diff {t} (h : E.Lifted t p d) (hr : ∀ Y, Nonempty (Y ⟶ X))
    (hd : ∀ ⦃Y⦄ (f g : Y ⟶ X), resm E.D f d - resm E.D g d ∈ K.on Y) :
    E.Ready K p d := by
  let r : Reps K :=
    { has := fun {Y} y => ∃ f : Y ⟶ X, y = resm E.D f d
      res := by rintro _ _ f _ ⟨g,rfl⟩; exact ⟨_, (resm_comp_apply _ f g d).symm⟩
      loc := fun _ => Locally.all fun Z _ => ⟨_,(hr Z).some,rfl⟩
      diff := by rintro _ _ _ ⟨f,rfl⟩ ⟨g,rfl⟩; exact hd f g }
  exact ⟨r, by rintro _ _ ⟨f,rfl⟩; exact ⟨_,h.res f⟩, 𝟙 _, by simp⟩

lemma chart_of_some (hr : ∀ Y, Nonempty (Y ⟶ X))
    (hz : ∀ ⦃t d⦄, E.Presented t 0 d → d ∈ K.on X)
    (h : ∀ p, ∃ t, ∃ d : VAt E.D X, E.Presented t p d ∧ E.Ready K p d) :
    E.Chart K X where
  reaches := hr
  ready {t p d} hx := by
    obtain ⟨_, _, hy, hr⟩ := h p
    have hd := hx.sub hy
    rw [sub_self] at hd
    exact hr.of_sub hx.lifted (hz hd)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension

/-!
## Uniqueness of reduced sub-extension with constant labels

Sheaf subobjects here are modeled by local subpresheaves of L. This describes
all subobjects after sheafification: indeed, pull any subsheaf back, and any
section locally has a representative in that pullback. Local surjectivity
below is on constant labels, equivalently local surjectivity on the associated
constant sheaf (one can refine covers to agree on the literal label).
-/

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension

open CategoryTheory FundamentalCurve.Sites

variable {k : Type} [CommRing k] {D D' : Display k} {P P' : Type}
  [AddCommGroup P] [Module ℝ P] [AddCommGroup P'] [Module ℝ P']
variable (E : Extension D P) (K : VSub E.D)

variable {W : Type} [AddCommGroup W] [Module ℝ W]
  (s : W →ₗ[ℝ] E.GL)

/-- Exactness with prescribed kernel. -/
structure IsReduction (S : VSub (vpProd (vpConst D W) E.D)) : Prop where
  le : S ≤ E.lsub s
  local_mem : S.IsLocal
  kernel {X d} : (0,d) ∈ S.on X ↔ d ∈ E.asub.on X ∧ d ∈ K.on X
  lifts (w : W) (X) : Locally X fun Y _ => ∃ d, (w,d) ∈ S.on Y

variable {E K}

lemma reduction (H : E.Tight K) (hh : ∀ w, (E.reduce K).Has (s w)) :
    E.IsReduction K s ((E.reduce K).lsub s) where
  le _ _ h := (E.mem_lsub _).mpr (((E.reduce K).mem_lsub _).mp h).of_reduce
  local_mem := (E.reduce K).lsub_local s
  kernel := by
    intro X d
    rw [mem_lsub]; dsimp only; rw [map_zero]
    exact H.asub_iff
  lifts w X := Locally.mono (hh w X) fun Y f ⟨d,hd⟩ =>
    ⟨d,by rw [mem_lsub]; dsimp only; rw [← (s w).1.natural f]; exact hd⟩

namespace IsReduction
variable {s} {S : VSub (vpProd (vpConst D W) E.D)}
  (R : E.IsReduction K s S)
include R

lemma sub : S ≤ (E.reduce K).lsub s := by
  rintro X ⟨w,d⟩ h
  let r : Reps K :=
    { has := fun {Y} y => (w,y) ∈ S.on Y
      res := fun f _ h => S.res f h
      loc := R.lifts w
      diff := by
        intro Y y z hy hz
        have hd : (w-w,y-z) ∈ S.on Y := (S.on Y).sub_mem hy hz
        rw [sub_self] at hd
        exact (R.kernel.mp hd).2 }
  have hr : E.Suits K (s w).2 r :=
    fun _ _ hy => ⟨_,(E.mem_lsub s).mp (R.le _ hy)⟩
  exact ((E.reduce K).mem_lsub s).mpr
    (((E.mem_lsub s).mp (R.le _ h)).reduce ⟨r,hr,h⟩)

lemma maximal {T : VSub (vpProd (vpConst D W) E.D)}
    (h : S ≤ T) (hk : ∀ X d, (0,d) ∈ T.on X → (0,d) ∈ S.on X) :
    S = T := by
  refine le_antisymm h ?_
  rintro X ⟨w,d⟩ hd
  refine R.local_mem _ _ ((R.lifts w X).mono ?_)
  rintro Y f ⟨y,hy⟩
  let z := resm E.D f d
  have hz : (w,z) ∈ T.on Y := T.res f hd
  have hdiff : (w-w,z-y) ∈ T.on Y := (T.on Y).sub_mem hz (h _ hy)
  rw [sub_self] at hdiff
  have hs : (0+w,(z-y)+y) ∈ S.on Y := (S.on Y).add_mem (hk _ _ hdiff) hy
  rw [zero_add, sub_add_cancel] at hs
  exact hs

lemma unique (H : E.Tight K) : S = (E.reduce K).lsub s := by
  refine R.maximal R.sub ?_
  intro X d
  rw [R.kernel, mem_lsub]
  dsimp only
  rw [map_zero]
  exact H.asub_iff.mp

end IsReduction

lemma local_split {X} (h : ∀ w, ∃ d, E.Lifted ((s w).1.app X) (s w).2 d) :
    ∃ g : W →ₗ[ℝ] VAt (E.L s) X, (E.tag s X).comp g = LinearMap.id := by
  refine Module.projective_lifting_property _ _ fun w => ?_
  obtain ⟨d,hd⟩ := h w
  exact ⟨⟨(w,d), (E.mem_lsub s).mpr hd⟩, rfl⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension
