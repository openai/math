module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Exact

/-!
# More Stage lemmas

* Ring structure on endomorphisms.
* Nonexpansion and continuity of `map`, `comap`.
* `Hom.Stable`: invariance of a cut by an endomorphism.
* Orthogonal projections.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom

open OAI.NumberTheory.HeckeWeil.AR

variable {C : Stage} {X Y Z W : C.Obj} {U : X.Cut} {V : Y.Cut}

@[simp] theorem comp_zero (g : Y ⟶ₒ Z) : g.comp (0 : X ⟶ₒ Y) = 0 := by ext; simp

@[simp] theorem zero_comp (f : X ⟶ₒ Y) : (0 : Y ⟶ₒ Z).comp f = 0 := rfl

theorem comp_add (g : Y ⟶ₒ Z) (f f' : X ⟶ₒ Y) :
    g.comp (f+f') = g.comp f + g.comp f' := by ext; simp

theorem add_comp (g g' : Y ⟶ₒ Z) (f : X ⟶ₒ Y) :
    (g+g').comp f = g.comp f + g'.comp f := rfl

theorem comp_sum {ι : Type*} (g : Y ⟶ₒ Z) (f : ι → X ⟶ₒ Y) (s : Finset ι) :
    g.comp (∑ i ∈ s, f i) = ∑ i ∈ s, g.comp (f i) := by ext; simp

theorem sum_comp {ι : Type*} (g : ι → Y ⟶ₒ Z) (s : Finset ι) (f : X ⟶ₒ Y) :
    (∑ i ∈ s, g i).comp f = ∑ i ∈ s, (g i).comp f := by ext; simp


instance : Ring (X ⟶ₒ X) where
  one := X.id
  mul := comp
  mul_assoc := assoc
  one_mul := id_comp
  mul_one := comp_id
  left_distrib := comp_add
  right_distrib := add_comp
  zero_mul := zero_comp
  mul_zero := comp_zero

@[simp] theorem one_apply (x : X) : (1 : X ⟶ₒ X) x = x := rfl

@[simp] theorem mul_apply (f g : X ⟶ₒ X) (x : X) : (f * g) x = f (g x) := rfl

@[simp] theorem one_map (U : X.Cut) : (1 : X ⟶ₒ X).map U = U := id_map _

@[simp] theorem one_comap (U : X.Cut) : (1 : X ⟶ₒ X).comap U = U := id_comap _

theorem mul_map (f g : X ⟶ₒ X) (U) : (f * g).map U = f.map (g.map U) := comp_map ..

theorem mul_comap (f g : X ⟶ₒ X) (U) : (f * g).comap U = g.comap (f.comap U) := comp_comap ..

@[simp] theorem zero_map (U : X.Cut) : (0 : X ⟶ₒ Y).map U = ⊥ :=
  le_bot_iff.mp (map_le.mpr fun _ _ => Cut.mem_bot.mpr rfl)

@[simp] theorem zero_comap (V : Y.Cut) : (0 : X ⟶ₒ Y).comap V = ⊤ :=
  top_le_iff.mp fun _ _ => V.zero_mem


theorem add_map_le {f g : X ⟶ₒ Y} (hf : f.map U ≤ V) (hg : g.map U ≤ V) :
    (f+g).map U ≤ V :=
  map_le.mpr fun _ hx => V.add_mem (map_le.mp hf hx) (map_le.mp hg hx)

@[simp] theorem neg_map (f : X ⟶ₒ Y) (U) : (-f).map U = f.map U := by
  have h (f : X ⟶ₒ Y) : (-f).map U ≤ f.map U :=
    map_le.mpr fun _ hx => (f.map U).neg_mem (f.map_mem hx)
  exact le_antisymm (h f) (by simpa using h (-f))

theorem sum_map_le {ι : Type*} {f : ι → X ⟶ₒ Y} {s : Finset ι}
    (h : ∀ i ∈ s, (f i).map U ≤ V) : (∑ i ∈ s, f i).map U ≤ V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hs ih =>
    rw [Finset.sum_insert hs]
    exact add_map_le (h _ (Finset.mem_insert_self ..))
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem map_le_range (f : X ⟶ₒ Y) (U) : f.map U ≤ f.range := f.map_mono le_top

theorem ker_le_comap (f : X ⟶ₒ Y) (V) : f.ker ≤ f.comap V := f.comap_mono bot_le

theorem map_iSup [C.Full] {ι : Sort*} (f : X ⟶ₒ Y) (U : ι → X.Cut) :
    f.map (⨆ i, U i) = ⨆ i, f.map (U i) := f.gc.l_iSup


theorem comap_iInf [C.Full] {ι : Sort*} (f : X ⟶ₒ Y) (V : ι → Y.Cut) :
    f.comap (⨅ i, V i) = ⨅ i, f.comap (V i) := f.gc.u_iInf

theorem len_map_le (f : X ⟶ₒ Y) (U) : len (f.map U) ≤ len U := by
  rw [len_map, gap_eq]
  exact sub_le_self _ (Cut.len_nonneg _)

theorem len_grade (f : X ⟶ₒ Y) (U V) :
    len (U ⊓ f.comap V) + len (f.map U ⊔ V) = len U + len V := by
  rw [← sub_eq_iff_eq_add, add_sub_assoc, ← gap_eq_sup, gap_map, gap_eq]
  exact add_sub_cancel _ _

theorem gap_map_le_map (f : X ⟶ₒ Y) (U U') : gap (f.map U) (f.map U') ≤ gap U U' := by
  rw [gap_map]; exact gap_anti_right _ ((f.gc _ _).mp le_rfl)

theorem gap_comap_le_comap (f : X ⟶ₒ Y) (V V') : gap (f.comap V) (f.comap V') ≤ gap V V' := by
  rw [← gap_map]; exact gap_mono_left ((f.gc _ _).mpr le_rfl) _

theorem len_map_eq_of_le {f : X ⟶ₒ Y} {U U' : X.Cut} (h : len (f.map U) = len U)
    (hle : U' ≤ U) : len (f.map U') = len U' := by
  have hh := f.gap_map_le_map U U'
  rw [gap_of_ge (f.map_mono hle), gap_of_ge hle, h] at hh
  exact le_antisymm (f.len_map_le _) ((sub_le_sub_iff_left _).mp hh)

section
variable [C.Full]


theorem dist_map_le (f : X ⟶ₒ Y) (U U') : dist (f.map U) (f.map U') ≤ dist U U' := by
  rw [dist_eq_d1, dist_eq_d1]
  exact add_le_add (f.gap_map_le_map ..) (f.gap_map_le_map ..)

theorem dist_comap_le (f : X ⟶ₒ Y) (V V') : dist (f.comap V) (f.comap V') ≤ dist V V' := by
  rw [dist_eq_d1, dist_eq_d1]
  exact add_le_add (f.gap_comap_le_comap ..) (f.gap_comap_le_comap ..)

theorem lipschitz_map (f : X ⟶ₒ Y) : LipschitzWith 1 f.map :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using f.dist_map_le x y

theorem lipschitz_comap (f : X ⟶ₒ Y) : LipschitzWith 1 f.comap :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using f.dist_comap_le x y

@[fun_prop] theorem continuous_map (f : X ⟶ₒ Y) : Continuous f.map :=
  f.lipschitz_map.continuous

@[fun_prop] theorem continuous_comap (f : X ⟶ₒ Y) : Continuous f.comap :=
  f.lipschitz_comap.continuous

end

/-- Invariance of a cut by an endomorphism. -/
def Stable (f : X ⟶ₒ X) (U : X.Cut) : Prop := f.map U ≤ U

namespace Stable

variable {f g : X ⟶ₒ X} {U' : X.Cut}

theorem mem (h : f.Stable U) {x} (hx : x ∈ U) : f x ∈ U := map_le.mp h hx

@[simp] theorem bot : f.Stable ⊥ := by simp [Stable]
@[simp] theorem top : f.Stable ⊤ := by simp [Stable]


theorem inf (h : f.Stable U) (h' : f.Stable U') : f.Stable (U ⊓ U') :=
  le_inf ((f.map_mono inf_le_left).trans h) ((f.map_mono inf_le_right).trans h')

theorem sup (h : f.Stable U) (h' : f.Stable U') : f.Stable (U ⊔ U') := by
  rw [Stable, map_sup]; exact sup_le_sup h h'

theorem iInf [C.Full] {ι : Sort*} {u : ι → X.Cut} (h : ∀ i, f.Stable (u i)) :
    f.Stable (⨅ i, u i) :=
  le_iInf fun i => (f.map_mono (iInf_le _ i)).trans (h i)

theorem iSup [C.Full] {ι : Sort*} {u : ι → X.Cut} (h : ∀ i, f.Stable (u i)) :
    f.Stable (⨆ i, u i) := by
  rw [Stable, map_iSup]; exact iSup_mono h

@[simp] theorem zero : (0 : X ⟶ₒ X).Stable U := by simp [Stable]
@[simp] theorem one : (1 : X ⟶ₒ X).Stable U := by simp [Stable]

theorem neg (h : f.Stable U) : (-f).Stable U := by rwa [Stable, neg_map]

theorem add (h : f.Stable U) (h' : g.Stable U) : (f+g).Stable U :=
  add_map_le h h'

theorem sub (h : f.Stable U) (h' : g.Stable U) : (f-g).Stable U := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem mul (h : f.Stable U) (h' : g.Stable U) : (f*g).Stable U := by
  rw [Stable, mul_map]; exact (f.map_mono h').trans h


theorem sum {ι : Type*} {p : ι → X ⟶ₒ X} {s : Finset ι}
    (h : ∀ i ∈ s, (p i).Stable U) : (∑ i ∈ s, p i).Stable U :=
  sum_map_le h

theorem map {g : Y ⟶ₒ Y} {e : X ⟶ₒ Y} (h : f.Stable U)
    (he : g.comp e = e.comp f) : g.Stable (e.map U) := by
  rw [Stable, ← comp_map, he, comp_map]
  exact e.map_mono h

theorem comap {g : Y ⟶ₒ Y} {e : X ⟶ₒ Y} (h : g.Stable V)
    (he : g.comp e = e.comp f) : f.Stable (e.comap V) := by
  rw [Stable, ← e.gc, ← comp_map, ← he, comp_map]
  exact (g.map_mono (e.gc.l_u_le _)).trans h

end Stable

theorem isClosed_stable [C.Full] (f : X ⟶ₒ X) : IsClosed {U | f.Stable U} :=
  isClosed_le f.continuous_map continuous_id


variable {f g : X ⟶ₒ X}

theorem len_add_map (hf : f*f = f) (hfg : f*g = 0) (hgf : g*f = 0)
    (h : f.Stable U) :
    len ((f+g).map U) = len (f.map U) + len (g.map U) := by
  rw [← f.rank, ← mul_map, mul_add, hf, hfg, add_zero]
  suffices (f+g).map U ⊓ f.ker = g.map U by rw [this]
  have hfg' : f.map (g.map U) = ⊥ := by rw [← mul_map, hfg, zero_map]
  apply le_antisymm
  · intro x hx
    obtain ⟨hx₁,hx₂⟩ := Cut.mem_inf.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx₁
    rw [mem_ker, ← mul_apply, mul_add, hf, hfg, add_zero] at hx₂
    rw [add_apply, hx₂, zero_add]
    exact g.map_mem hy
  · refine le_inf ?_ ((f.gc _ _).mp hfg'.le)
    have e : (f+g)*(1-f) = g := by rw [mul_sub, mul_one, add_mul, hf, hgf, add_zero, add_sub_cancel_left]
    calc
      g.map U = (f+g).map ((1-f).map U) := by rw [← mul_map, e]
      _ ≤ _ := (f+g).map_mono (Stable.one.sub h)


theorem map_eq_inf (hf : f*f = f) (h : f.Stable U) : f.map U = U ⊓ f.range := by
  refine le_antisymm (le_inf h (f.map_le_range _)) ?_
  intro x hx
  obtain ⟨y,rfl⟩ := mem_range.mp hx.2
  exact mem_map.mpr ⟨_,hx.1,by rw [← mul_apply, hf]⟩

theorem map_inf (hf : f*f = f) {U' : X.Cut} (h : f.Stable U) (h' : f.Stable U') :
    f.map (U ⊓ U') = f.map U ⊓ f.map U' := by
  rw [map_eq_inf hf h, map_eq_inf hf h', map_eq_inf hf (h.inf h')]
  rw [inf_assoc, inf_assoc, inf_left_comm f.range, inf_idem]

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom

namespace OAI.NumberTheory.ShaFiniteness

open Stage Obj OAI.NumberTheory.HeckeWeil.AR
variable {C : Stage} {X : C.Obj} {ι : Type*}

/-- Family of orthogonal idempotents. -/
structure Ortho (p : ι → X ⟶ₒ X) : Prop where
  sq (i) : p i * p i = p i
  mul {i j} : i ≠ j → p i * p j = 0

namespace Ortho

variable {p : ι → X ⟶ₒ X} (hp : Ortho p)
include hp

theorem commute (i j) : Commute (p i) (p j) := by
  by_cases h : i = j
  · rw [h]
  · exact (hp.mul h).trans (hp.mul (Ne.symm h)).symm


theorem len_sum_map {s : Finset ι} {U} (h : ∀ i ∈ s, (p i).Stable U) :
    len ((∑ i ∈ s, p i).map U) = ∑ i ∈ s, len ((p i).map U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hs ih =>
    rw [Finset.sum_insert hs, Finset.sum_insert hs, Hom.len_add_map (hp.sq i)]
    · rw [ih fun j hj => h _ (Finset.mem_insert_of_mem hj)]
    · change (p i).comp _ = _
      rw [Hom.comp_sum]
      exact Finset.sum_eq_zero fun j hj => hp.mul (by rintro rfl; contradiction)
    · change (∑ j ∈ s, p j).comp _ = _
      rw [Hom.sum_comp]
      exact Finset.sum_eq_zero fun j hj => hp.mul (by rintro rfl; contradiction)
    · exact h _ (Finset.mem_insert_self ..)

theorem stable_map (U) (i j) : (p i).Stable ((p j).map U) := by
  rw [Hom.Stable, ← Hom.mul_map]
  by_cases he : i = j
  · rw [he, hp.sq]
  · rw [hp.mul he, Hom.zero_map]
    exact bot_le

theorem map_iSup_map [C.Full] (U : ι → X.Cut) (i) :
    (p i).map (⨆ j, (p j).map (U j)) = (p i).map (U i) := by
  rw [Hom.map_iSup]
  apply le_antisymm
  · refine iSup_le fun j => ?_
    rw [← Hom.mul_map]
    by_cases he : i = j
    · rw [he, hp.sq]
    · rw [hp.mul he, Hom.zero_map]
      exact bot_le
  · apply le_iSup_of_le i
    rw [← Hom.mul_map, hp.sq]

variable [Fintype ι] (hp1 : ∑ i, p i = 1)
include hp1


theorem len_eq_sum {U} (h : ∀ i, (p i).Stable U) :
    len U = ∑ i, len ((p i).map U) := by
  rw [← hp.len_sum_map (fun i _ => h i), hp1, Hom.one_map]

theorem gap_eq_sum {U V} (hU : ∀ i, (p i).Stable U) (hV : ∀ i, (p i).Stable V) :
    gap U V = ∑ i, gap ((p i).map U) ((p i).map V) := by
  simp only [gap_eq_sup, Finset.sum_sub_distrib, ← Hom.map_sup]
  rw [← hp.len_eq_sum hp1 hV, ← hp.len_eq_sum hp1 (fun i => (hU i).sup (hV i))]

omit hp

theorem le_of_map_le {U V} (h : ∀ i, (p i).map U ≤ V) : U ≤ V := by
  simpa [hp1] using Hom.sum_map_le (s := Finset.univ) (fun i _ => h i)

theorem iSup_map [C.Full] {U} (h : ∀ i, (p i).Stable U) : (⨆ i, (p i).map U) = U :=
  le_antisymm (iSup_le h) (le_of_map_le hp1 fun i => le_iSup (fun i => (p i).map U) i)

end Ortho
end OAI.NumberTheory.ShaFiniteness
