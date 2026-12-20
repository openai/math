module

public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Defs

/-! Basic laws of portal links. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.StagePortal.Link
open Stage Stage.Obj

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage} {P : StagePortal s C D}
variable {X Y Z : ObFam C} {x y z : D.Obj}
variable (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)

theorem iso_mem_cut {a} {U : X.Cuts} :
    l.iso a ∈ l.cut U ↔ a ∈ P.transCut l.bound U := by
  simp [cut, Iso.hom_apply]

theorem cut_eq_map (U : X.Cuts) :
    l.cut U = l.iso.hom.map (P.transCut l.bound U) := by
  have : l.iso.hom.comap (l.cut U) = P.transCut l.bound U :=
    Cut.ext fun _ => l.iso_mem_cut
  rw [← this, Hom.map_comap_of_surjective l.iso.surjective]

theorem cut_surj : Function.Surjective l.cut := by
  intro V
  obtain ⟨U,hU⟩ := P.transCut_surj l.bound (l.iso.hom.comap V)
  exact ⟨U, by rw [l.cut_eq_map, hU, Hom.map_comap_of_surjective l.iso.surjective]⟩

theorem reads_len (U : X.Cuts) : s.Reads (fun i => len (U i)) (len (l.cut U)) := by
  rw [cut_eq_map, Hom.len_map_of_injective l.iso.injective]
  exact P.transCut_len ..

@[simp] theorem cut_top : l.cut (fun _ => ⊤) = ⊤ := by
  simp [cut, P.transCut_top]

@[simp] theorem cut_bot : l.cut (fun _ => ⊥) = ⊥ := by
  simp [cut_eq_map, P.transCut_bot]

theorem cut_inf (U V : X.Cuts) :
    l.cut (fun i => U i ⊓ V i) = l.cut U ⊓ l.cut V := by
  unfold cut
  rw [P.transCut_inf, Hom.comap_inf]

theorem cut_sup (U V : X.Cuts) :
    l.cut (fun i => U i ⊔ V i) = l.cut U ⊔ l.cut V := by
  simp_rw [cut_eq_map, P.transCut_sup, Hom.map_sup]

theorem cut_mono {U V : X.Cuts} (h : ∀ i, U i ≤ V i) : l.cut U ≤ l.cut V := by
  rw [← inf_eq_left, ← cut_inf]
  exact congrArg _ (funext fun i => inf_eq_left.mpr (h i))

theorem reads_gap (U V : X.Cuts) :
    s.Reads (fun i => gap (U i) (V i)) (gap (l.cut U) (l.cut V)) := by
  rw [gap, ← cut_inf]
  exact (l.reads_len _).sub (l.reads_len _)

include l in
theorem reads_vol : s.Reads (fun i => (X i).vol) x.vol := by
  simpa using l.reads_len (fun _ => ⊤)

theorem map_iso_apply (f : X.Arrow Y) (a) :
    l.map m f (l.iso a) = m.iso (P.transMap l.bound m.bound f a) := by
  simp [map, Iso.hom_apply]

theorem map_comp (g : Y.Arrow Z) (f : X.Arrow Y) :
    l.map n (fun i => (g i).comp (f i)) = (m.map n g).comp (l.map m f) := by
  ext a
  obtain ⟨a,rfl⟩ := l.iso.surjective a
  simp [map_iso_apply, P.transMap_comp l.bound m.bound]

theorem map_comp_apply (g : Y.Arrow Z) (f : X.Arrow Y) (a) :
    l.map n (fun i => (g i).comp (f i)) a = m.map n g (l.map m f a) := by
  rw [l.map_comp m]
  rfl

theorem map_add (f g : X.Arrow Y) :
    l.map m (fun i => f i + g i) = l.map m f + l.map m g := by
  ext a
  obtain ⟨a,rfl⟩ := l.iso.surjective a
  simp [map_iso_apply, P.transMap_add]

@[simp] theorem map_zero : l.map m (fun _ => 0) = 0 := by
  simpa using l.map_add m (fun _ => 0) (fun _ => 0)

theorem map_neg (f : X.Arrow Y) :
    l.map m (fun i => - f i) = - l.map m f := by
  rw [eq_neg_iff_add_eq_zero, ← map_add]
  simp

theorem map_sub (f g : X.Arrow Y) :
    l.map m (fun i => f i - g i) = l.map m f - l.map m g := by
  simp [sub_eq_add_neg, map_add, map_neg]

theorem map_sum {κ : Type*} (f : κ → X.Arrow Y) (t : Finset κ) :
    l.map m (fun i => ∑ j ∈ t, f j i) = ∑ j ∈ t, l.map m (f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih => simp_rw [Finset.sum_insert hj, map_add, ih]

@[simp] theorem map_id : l.map l (fun i => (X i).id) = x.id := by
  ext a
  obtain ⟨a,rfl⟩ := l.iso.surjective a
  simp [map_iso_apply, P.transMap_id]

@[simp] theorem map_relink (e : x ≅ₒ y) :
    l.map (l.relink e) (fun i => (X i).id) = e.hom := by
  ext a
  obtain ⟨a,rfl⟩ := l.iso.surjective a
  rw [map_iso_apply, P.transMap_id]
  rfl

theorem ext {l l' : P.Link X x}
    (h : l.map l' (fun i => (X i).id) = x.id) : l = l' := by
  have : l.iso = l'.iso := by
    ext a
    rw [← Obj.id_apply (l.iso a), ← h, map_iso_apply, P.transMap_id]
    rfl
  cases l; cases l'; cases this; rfl

theorem relink_map (f : X.Arrow Y) (e : y ≅ₒ z) :
    l.map (m.relink e) f = e.hom.comp (l.map m f) := by
  rw [← m.map_relink e, ← map_comp]
  rfl

theorem cut_map (f : X.Arrow Y) (U : X.Cuts) :
    m.cut (fun i => (f i).map (U i)) = (l.map m f).map (l.cut U) := by
  rw [cut_eq_map, P.transCut_map l.bound, ← Hom.comp_map, cut_eq_map, ← Hom.comp_map]
  congr 1
  ext a
  exact (l.map_iso_apply m f a).symm

theorem cut_comap (f : X.Arrow Y) (V : Y.Cuts) :
    l.cut (fun i => (f i).comap (V i)) = (l.map m f).comap (m.cut V) := by
  ext a
  obtain ⟨a,rfl⟩ := l.iso.surjective a
  rw [iso_mem_cut, Hom.mem_comap, map_iso_apply, iso_mem_cut,
      P.transCut_comap _ m.bound, Hom.mem_comap]

theorem cut_range (f : X.Arrow Y) :
    m.cut (fun i => (f i).range) = (l.map m f).range := by
  simpa using l.cut_map m f (fun _ => ⊤)

theorem cut_ker (f : X.Arrow Y) :
    l.cut (fun i => (f i).ker) = (l.map m f).ker := by
  simpa using l.cut_comap m f (fun _ => ⊥)

theorem injective {f : X.Arrow Y} (hf : ∀ i, Function.Injective (f i)) :
    Function.Injective (l.map m f) := by
  rw [← Hom.ker_eq_bot, ← cut_ker]
  simp [Hom.ker_eq_bot.mpr (hf _)]

theorem surjective {f : X.Arrow Y} (hf : ∀ i, Function.Surjective (f i)) :
    Function.Surjective (l.map m f) := by
  rw [← Hom.range_eq_top, ← cut_range]
  simp [Hom.range_eq_top.mpr (hf _)]

theorem bijective {f : X.Arrow Y} (hf : ∀ i, Function.Bijective (f i)) :
    Function.Bijective (l.map m f) :=
  ⟨l.injective m fun i => (hf i).1, l.surjective m fun i => (hf i).2⟩

def mapIso (e : ∀ i, X i ≅ₒ Y i) : x ≅ₒ y :=
  ⟨l.map m (fun i => (e i).hom), l.bijective m fun i => (e i).bijective⟩

theorem mapIso_hom (e : ∀ i, X i ≅ₒ Y i) :
    (l.mapIso m e).hom = l.map m (fun i => (e i).hom) := rfl

def compare (l' : P.Link X y) : x ≅ₒ y :=
  l.mapIso l' (fun _ => Iso.refl _)

theorem compare_hom (l' : P.Link X y) :
    (l.compare l').hom = l.map l' (fun i => (X i).id) := rfl

theorem cut_relink (U : X.Cuts) (e : x ≅ₒ y) :
    (l.relink e).cut U = e.hom.map (l.cut U) := by
  rw [← l.map_relink e, ← cut_map]
  simp

section
variable [D.Strict]

theorem cut_le_iff {U V : X.Cuts} :
    l.cut U ≤ l.cut V ↔ s.Reads (fun i => gap (U i) (V i)) 0 := by
  rw [← gap_eq_zero]
  exact ⟨fun h => h ▸ l.reads_gap U V, (l.reads_gap U V).unique⟩

theorem cut_mono' {U V : X.Cuts} (h : ∀ᶠ i in s.filter, U i ≤ V i) :
    l.cut U ≤ l.cut V :=
  l.cut_le_iff.mpr <| s.reads_zero.congr' <| h.mono fun _ hi => by
    rw [gap, inf_eq_left.mpr hi, sub_self]

theorem cut_congr' {U V : X.Cuts} (h : ∀ᶠ i in s.filter, U i = V i) :
    l.cut U = l.cut V :=
  le_antisymm (l.cut_mono' (h.mono fun _ => Eq.le)) (l.cut_mono' (h.mono fun _ => Eq.ge))

theorem map_congr' {f g : X.Arrow Y} (h : ∀ᶠ i in s.filter, f i = g i) :
    l.map m f = l.map m g := by
  have hk : (l.map m f - l.map m g).ker = ⊤ := by
    rw [← map_sub, ← cut_ker, ← l.cut_top]
    refine l.cut_congr' (h.mono fun i hi => ?_)
    ext; simp [hi]
  ext a
  have : a ∈ (l.map m f - l.map m g).ker := hk.symm ▸ Cut.mem_top
  simpa [sub_eq_zero] using this

theorem injective' {f : X.Arrow Y} (hf : ∀ᶠ i in s.filter, Function.Injective (f i)) :
    Function.Injective (l.map m f) := by
  rw [← Hom.ker_eq_bot, ← cut_ker, ← l.cut_bot]
  exact l.cut_congr' (hf.mono fun _ => Hom.ker_eq_bot.mpr)

theorem surjective' {f : X.Arrow Y} (hf : ∀ᶠ i in s.filter, Function.Surjective (f i)) :
    Function.Surjective (l.map m f) := by
  rw [← Hom.range_eq_top, ← cut_range, ← m.cut_top]
  exact m.cut_congr' (hf.mono fun _ => Hom.range_eq_top.mpr)

end

end OAI.NumberTheory.ShaFiniteness.StagePortal.Link
