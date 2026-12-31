module

public import OAI.NumberTheory.Langlands.Cap
public import OAI.NumberTheory.Langlands.DG.Union
import Mathlib.Order.Filter.Finite

/-!
# Milnor gluing on slabs; upper regions of integral probes
-/

@[expose] public section

noncomputable section


open CategoryTheory

namespace OAI.NumberTheory.Langlands.DG

variable {K L : Shape}

lemma Shape.Hom.hequiv (f : K.Hom L) (g : L.Hom K)
    (a : g.comp f = .id _) (b : f.comp g = .id _) (T : DGCat) :
    (f.pull T).HEquiv := by
  have p : (g.pull T).h ⋙ (f.pull T).h = 𝟭 _ := by
    rw [← Strict.comp_h,← Shape.Hom.comp_pull,a,id_pull,Strict.id_h]
  have q : (f.pull T).h ⋙ (g.pull T).h = 𝟭 _ := by
    rw [← Strict.comp_h,← Shape.Hom.comp_pull,b,id_pull,Strict.id_h]
  exact inferInstanceAs (CategoryTheory.Equivalence.mk _ _ (eqToIso q.symm) (eqToIso p)).functor.IsEquivalence

variable {A B : Type} [Category.{0} A] [Preadditive A] [Linear ℚ A]
    [Category.{0} B] [Preadditive B] [Linear ℚ B]
    {F : A ⥤ B} [F.Additive]

lemma KillSpec.Admits.hequiv {P : KillSpec (cpx A)} {Q : KillSpec (cpx B)}
    (f : P.Admits Q F)
    {G : B ⥤ A} [G.Additive] (g : Q.Admits P G)
    (a : F ⋙ G = 𝟭 _) (b : G ⋙ F = 𝟭 _) (T : DGCat) :
    (f.map.pull T).HEquiv := by
  apply f.map.hequiv g.map
  · rw [← f.map_trans g, (f.trans g).congr_map P.admits_id a, map_id]
  · rw [← g.map_trans f, (g.trans f).congr_map Q.admits_id b, map_id]


lemma KillSpec.Admits.hequiv_congr {P P' : KillSpec (cpx A)} {Q : KillSpec (cpx B)}
    (f : P.Admits Q F) (g : P'.Admits Q F)
    (e : ∀ c, P.rel c ↔ P'.rel c) (T : DGCat) :
    (f.map.pull T).HEquiv ↔ (g.map.pull T).HEquiv := by
  have : P = P' := by cases P;cases P';exact congrArg _ (funext fun c => propext (e c))
  subst P'; rfl

end OAI.NumberTheory.Langlands.DG

namespace OAI.NumberTheory.Langlands.Probe.Slab

set_option backward.isDefEq.lazyProjDelta false

open DG SubLine

variable {ι G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (d : ι → ℕ) (T : DGCat)

set_option backward.isDefEq.respectTransparency.types false in
lemma univ : (res d (Set.univ : Set (ι → G)) T).HEquiv := by
  let F : Line G d ⥤ SubLine d Set.univ :=
    FullDom.lift (𝟭 _) (fun _ => trivial)
  have g : (Probe.spec G d).Admits (spec d Set.univ) F := by
    apply KillSpec.admits_of_rel
    rintro _ ⟨x,i,h,hh,rfl⟩
    rw [ks,Cube.map_tot]
    exact ⟨x,i,h,hh,fun _ => trivial,rfl⟩
  exact (admits d Set.univ).hequiv g rfl rfl T

lemma region (R : Region ι G) :
    (R.res d T).HEquiv ↔ (res d R.set T).HEquiv :=
  (R.admits d).hequiv_congr (admits d R.set) (fun _ => by
    constructor
    · rintro ⟨x,hx,i,h,hh,rfl⟩
      exact ⟨x,i,h,hh,fun v => R.upper (Koszul.le_level d x i hh v) hx,rfl⟩
    · rintro ⟨x,i,h,hh,fit,rfl⟩
      exact ⟨x,Koszul.initial d x i h ▸ fit (fun _ => false),i,h,hh,rfl⟩) T

open Filter

/-- An exhaustion by increasing sets. -/
structure Exhaust {α : Type} (s : Set α) where
  part : ℕ → Set α
  sub (n) : part n ⊆ s
  step (n) : part n ⊆ part (n+1)
  cover : ∀ x ∈ s, ∀ᶠ n in atTop, x ∈ part n

namespace Exhaust

variable {s : Set (ι → G)} (E : Exhaust s)

lemma increasing :
    Increasing (fun n => widen d (E.sub n)) (fun n => widen d (E.step n)) where
  comp _ := rfl
  obj _ := by rintro ⟨_,_⟩ ⟨_,_⟩ e; cases e; rfl
  faith _ _ _ := Function.injective_id
  takes {x y} a :=
    ((E.cover _ x.ok).and (E.cover _ y.ok)).mono
      (fun _ h => ⟨⟨_,h.1⟩,⟨_,h.2⟩,a,rfl,rfl,.rfl⟩)

lemma hits (z) (h : (spec d s).rel z) :
    ∀ᶠ n in atTop, ∃ y, (spec d (E.part n)).rel y ∧ (cpx.map (widen d (E.sub n))).obj y = z := by
  obtain ⟨x,i,h,hh,fit,rfl⟩ := h
  filter_upwards [eventually_all.mpr (fun v => E.cover _ (fit v))] with n hx
  exact ⟨_,⟨x,i,h,hh,hx,rfl⟩,Cube.map_tot ..⟩

abbrev marked : SweepUnion (shape d s) :=
  (E.increasing d).sweepMarked
    (fun n => inside d (E.sub n))
    (fun n => inside d (E.step n)) (E.hits d)


lemma equivalence [Stable T]
    (h : ∀ n, (narrow d (E.step n) T).HEquiv)
    (n) : (narrow d (E.sub n) T).HEquiv :=
  ((E.marked d).valid T).leg_equivalence
    (fun m => inferInstanceAs (Stable (cat d (E.part m) T))) h n

end Exhaust

variable {d} {s t : Set (ι → ℤ)}

def high (a : ι → ℤ) (n : ℕ) : ι → ℤ :=
  fun i => a i + n

lemma le_high (a : ι → ℤ) (n) : a ≤ high a n :=
  fun _ => le_add_of_nonneg_right (Int.natCast_nonneg _)

variable [Finite ι]

lemma cofinal_high (a x : ι → ℤ) : ∀ᶠ n in atTop, x ≤ high a n := by
  change ∀ᶠ n in atTop, ∀ i, x i ≤ a i + (n : ℕ)
  exact eventually_all.mpr fun i =>
    (eventually_ge_atTop (x i - a i).toNat).mono (fun n h => by omega)

variable (d) in
def tops (s : Set (ι → ℤ)) (a : ι → ℤ) : Exhaust s where
  part n := s ∩ Set.Iic (lid d (high a n))
  sub _ := Set.inter_subset_left
  step n := Set.inter_subset_inter .rfl
    (Set.Iic_subset_Iic.mpr (lid_le.mpr fun i => by change a i + n ≤ a i + ((n+1 : ℕ) : ℤ); omega))
  cover x hx := (cofinal_high a x).mono fun n h =>
    ⟨hx,h.trans (fun i => (box_first d (high a n) i).2)⟩


universe u

variable [MoritaLaw] [VertexLaw.{u}] (T : DGCat.{u}) [Stable T]

/-- Box equivalence in an upper set. -/
theorem upper (h : IsUpperSet s) {a} (p : box d a ⊆ s) :
    (view d p T).HEquiv := by
  let E := tops d s a
  have q (n) : box d a ⊆ E.part n := by
    intro y hy
    exact ⟨p hy,le_trans (show y ≤ lid d a from fun i => (hy i).2)
      (lid_le.mpr (le_high a n))⟩
  have v (n) : (view d (q n) T).HEquiv := by
    have last : Last d (E.part n) (high a n) := {
      sub := fun _ hy => ⟨h ((le_high a n).trans fun i => (hy i).1) (p (box_first d a)),
        fun i => (hy i).2⟩
      late := Set.inter_subset_right
      closed := fun _ hy _ ht => ⟨h ht.1 hy.1,ht.2⟩ }
    exact last.view T (q n)
  have eq := E.equivalence d T (fun n =>
    Strict.hcancel_right (view_narrow d (q n) (E.step n) T) (v n) (v _)) 0
  have k := Strict.hcomp eq (v 0)
  rwa [view_narrow] at k

variable (d)

/-- Box equivalence in the integral probe category. -/
theorem box_equivalence (a) : (restrict d (box d a) T).HEquiv := by
  have k := Strict.hcomp (univ d T)
    (upper T (isUpperSet_univ) (Set.subset_univ (box d a)))
  rwa [view_res] at k

theorem upper_res (h : IsUpperSet s) (ne : s.Nonempty) :
    (res d s T).HEquiv := by
  obtain ⟨a,ha⟩ := ne
  have p : box d a ⊆ s := fun _ hy => h (fun i => (hy i).1) ha
  exact Strict.hcancel_right (view_res d p T) (upper T h p) (box_equivalence d T a)

variable {d T}

theorem tail_ran (a : ι → ℤ) (tail : Set.Ici a ⊆ s) (q : s ⊆ t)
    (X : (SubLine.cat d t T).Obj) (Y : (Probe.cat ℤ d T).Obj) :
    BijHom (trim d q T).h X ((restrict d t T).obj Y) := by
  let E := tops d t a
  let F := tops d s a
  have p (n) : F.part n ⊆ E.part n := Set.inter_subset_inter q .rfl
  apply Strict.QPair.bij
  refine ((E.increasing d).sweep.valid T).compare
    ((F.increasing d).sweep.valid T) _ (fun n => trim d (p n) T) ?_ ?_
  · intro n
    change (trim d (p n) T).comp (trim d (E.sub n) T) =
      (trim d (F.sub n) T).comp (trim d q T)
    rw [← trim_trans, ← trim_trans]
  intro n
  have start : box d (high a n) ⊆ F.part n := fun _ hy =>
    ⟨tail ((le_high a n).trans (fun i => (hy i).1)), fun i => (hy i).2⟩
  change (trim d (p n) T).QPair ((trim d (E.sub n) T).obj X)
    (((trim d (E.sub n) T).comp (restrict d t T)).obj Y)
  rw [trim_restrict, Strict.qpair_iff_l]
  exact fun _ _ => box_ran T start _ Set.inter_subset_right _ Y

theorem tail_bij (a : ι → ℤ) (tail : Set.Ici a ⊆ s)
    (X Y : (Probe.cat ℤ d T).Obj) : BijHom (restrict d s T).h X Y := by
  apply (BijHom.of_comp_right (F := (restrict d s T).h) (X := X) (Y := Y) (G := (trim d tail T).h)
    (tail_ran a .rfl tail _ Y)).mp
  rw [← Strict.comp_h,trim_restrict,← corners_res,Strict.comp_h]
  exact ((upper_res d T (isUpperSet_Ici a) ⟨a,le_refl a⟩).bij X Y).comp
    (((spec d (Set.Ici a)).qff_skeleton T).bijective _ _)

theorem base_bij {a : ι → ℤ} (q : box d a ⊆ s) (bot : s ⊆ Set.Ici a)
    (X Y : (Probe.cat ℤ d T).Obj) : BijHom (restrict d s T).h X Y := by
  apply (BijHom.of_comp_right (F := (restrict d s T).h) (X := X) (Y := Y) (G := (trim d q T).h)
    (box_lan T .rfl q bot X _)).mp
  rw [← Strict.comp_h,trim_restrict]
  exact (box_equivalence d T a).bij X Y

end OAI.NumberTheory.Langlands.Probe.Slab

namespace OAI.NumberTheory.Langlands.Probe

open DG

universe u

lemma boxAPI [MoritaLaw] [VertexLaw.{u}] : SubLine.BoxAPI.{u} where
  equivalence d x T _ := Slab.box_equivalence d T x
  lan _ _ _ start sub bot := fun X Y => Slab.box_lan _ start sub bot X Y
  ran _ _ _ start sub top := fun X Y => Slab.box_ran _ start sub top X Y

end OAI.NumberTheory.Langlands.Probe
