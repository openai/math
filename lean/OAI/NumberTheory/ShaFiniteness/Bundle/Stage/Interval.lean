module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Sub
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More

/-!
# Intervals of cuts

For an interval (numerator `N`, denominator `D`), every cut on the interval
has a preimage cut on the ambient object (`pre`). Conversely `part` cuts
an arbitrary cut down to the interval.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

open OAI.NumberTheory.HeckeWeil.AR

variable {C : Stage} {X Y Z : C.Obj}

namespace Cut

variable (D N : X.Cut)

/-- Preimage along the class map `N → N/D`. -/
def pre (U : (D.interval N).Cut) : X.Cut :=
  N.incl.map ((D.cls N).comap U)

/-- Part in the interval (first intersect with upper bound, then pass to image). -/
def part (U : X.Cut) : (D.interval N).Cut :=
  (D.cls N).map (N.incl.comap U)

theorem mem_pre (U) {x} :
    x ∈ D.pre N U ↔ ∃ h : x ∈ N, D.cls N ⟨x,h⟩ ∈ U := by
  rw [pre, Hom.mem_map]
  exact ⟨by rintro ⟨⟨_,h⟩,hx,rfl⟩; exact ⟨h,hx⟩,
    fun ⟨h,hx⟩ => ⟨_,hx,rfl⟩⟩

theorem pre_le (U) : D.pre N U ≤ N :=
  (N.incl.map_le_range _).trans N.range_incl.le

@[simp] theorem incl_mem_pre (U) (x : N.sub) :
    N.incl x ∈ D.pre N U ↔ D.cls N x ∈ U := by
  rw [mem_pre]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2,h⟩⟩


@[simp] theorem pre_top : D.pre N ⊤ = N := by simp [pre]

@[simp] theorem pre_bot : D.pre N ⊥ = N ⊓ D := by
  ext x
  simp [mem_pre]

@[gcongr] theorem pre_mono : Monotone (D.pre N) :=
  N.incl.map_mono.comp (D.cls N).comap_mono

@[gcongr] theorem part_mono : Monotone (D.part N) :=
  (D.cls N).map_mono.comp N.incl.comap_mono

theorem inf_le_pre (U) : N ⊓ D ≤ D.pre N U := by rw [← pre_bot]; exact D.pre_mono N bot_le

theorem le_pre (h : D ≤ N) (U) : D ≤ D.pre N U := by
  simpa [inf_eq_right.mpr h] using D.inf_le_pre N U

@[simp] theorem part_pre (U) : D.part N (D.pre N U) = U := by
  rw [part, pre, Hom.comap_map_of_injective N.incl_injective,
    Hom.map_comap_of_surjective (D.cls_surjective N)]

@[simp] theorem pre_le_pre (U V) : D.pre N U ≤ D.pre N V ↔ U ≤ V :=
  ⟨fun h => by simpa using D.part_mono N h, fun h => D.pre_mono N h⟩

theorem pre_injective : Function.Injective (D.pre N) :=
  Function.LeftInverse.injective (D.part_pre N)


theorem pre_part (U) : D.pre N (D.part N U) = N ⊓ D ⊔ (N ⊓ U) := by
  rw [pre, part, Hom.comap_map, Hom.map_sup, Hom.map_comap, range_incl]
  rw [← D.pre_bot N]
  rfl

theorem pre_part_of_le {U} (hd : D ≤ U) (hn : U ≤ N) :
    D.pre N (D.part N U) = U := by
  rw [pre_part, inf_eq_right.mpr hn, sup_eq_right.mpr (inf_le_right.trans hd)]

theorem part_le (U V) : D.part N U ≤ V ↔ N ⊓ U ≤ D.pre N V := by
  rw [← D.pre_le_pre N, pre_part, sup_le_iff, and_iff_right (D.inf_le_pre ..)]

theorem pre_inf (U V) : D.pre N (U ⊓ V) = D.pre N U ⊓ D.pre N V := by
  apply le_antisymm (le_inf (D.pre_mono N inf_le_left) (D.pre_mono N inf_le_right))
  intro x hx
  obtain ⟨hx,hy⟩ := mem_inf.mp hx
  obtain ⟨h,hx⟩ := (D.mem_pre N _).mp hx
  obtain ⟨_,hy⟩ := (D.mem_pre N _).mp hy
  exact (D.mem_pre N _).mpr ⟨h,hx,hy⟩

theorem pre_sup (U V) : D.pre N (U ⊔ V) = D.pre N U ⊔ D.pre N V := by
  have h : (D.cls N).comap (U ⊔ V) = (D.cls N).comap U ⊔ (D.cls N).comap V := by
    rw [← Hom.comap_sup_map, Hom.map_comap_of_surjective (D.cls_surjective N)]
  rw [pre, pre, pre, h, Hom.map_sup]


theorem len_pre (U) : len (D.pre N U) = len U + len (N ⊓ D) := by
  rw [← D.pre_bot N, pre, pre, len_incl_map, len_incl_map,
    ← (D.cls N).rank, Hom.map_comap_of_surjective (D.cls_surjective N),
    inf_eq_right.mpr ((D.cls N).ker_le_comap _)]
  rfl

theorem gap_pre (U V) : gap (D.pre N U) (D.pre N V) = gap U V := by
  rw [gap_eq, ← pre_inf, len_pre, len_pre, add_sub_add_right_eq_sub, gap_eq]

theorem len_part (U) : len (D.part N U) = gap (N ⊓ U) D := by
  have h := D.gap_pre N (D.part N U) ⊥
  rw [gap_eq (D.part ..), inf_bot_eq, len_bot, sub_zero, pre_part, pre_bot, gap_sup'] at h
  rw [← h, gap_eq, gap_eq, inf_assoc, inf_left_comm U, ← inf_assoc, inf_idem, ← inf_assoc]

theorem dist_pre [C.Full] (U V) : dist (D.pre N U) (D.pre N V) = dist U V := by
  simp only [dist_eq_d1, d1_eq, gap_pre]

@[fun_prop] theorem continuous_pre [C.Full] : Continuous (D.pre N) :=
  N.incl.continuous_map.comp (D.cls N).continuous_comap

@[fun_prop] theorem continuous_part [C.Full] : Continuous (D.part N) :=
  (D.cls N).continuous_map.comp N.incl.continuous_comap

end Cut

namespace Hom

variable (f : X ⟶ₒ Y) (D N : X.Cut) (E M : Y.Cut)
variable (hd : f.map D ≤ E) (hn : f.map N ≤ M)


theorem pre_comap (V) :
    D.pre N ((f.intervalMap D N E M hd hn).comap V) =
      N ⊓ f.comap (E.pre M V) := by
  ext x
  rw [Cut.mem_pre, Cut.mem_inf, mem_comap]
  by_cases hx : x ∈ N
  · rw [exists_prop_of_true hx, and_iff_right hx, mem_comap, intervalMap_cls]
    exact (E.incl_mem_pre M V (f.subMap N M hn ⟨x,hx⟩)).symm
  · exact iff_of_false (fun ⟨h,_⟩ => hx h) (fun h => hx h.1)


theorem interval_map_le (U V) :
    (f.intervalMap D N E M hd hn).map U ≤ V ↔ f.map (D.pre N U) ≤ E.pre M V := by
  rw [gc (f.intervalMap ..), ← D.pre_le_pre N, pre_comap,
    le_inf_iff, and_iff_right (D.pre_le ..), ← f.gc]

theorem interval_map (U) :
    (f.intervalMap D N E M hd hn).map U = E.part M (f.map (D.pre N U)) := by
  apply eq_of_forall_ge_iff
  intro V
  rw [interval_map_le, Cut.part_le, inf_eq_right.mpr ((f.map_mono (D.pre_le ..)).trans hn)]

theorem pre_map (U) :
    E.pre M ((f.intervalMap D N E M hd hn).map U) =
      M ⊓ E ⊔ f.map (D.pre N U) := by
  rw [interval_map, Cut.pre_part, inf_eq_right.mpr ((f.map_mono (D.pre_le ..)).trans hn)]

theorem pre_ker :
    D.pre N (f.intervalMap D N E M hd hn).ker = N ⊓ f.comap E := by
  rw [ker, pre_comap, Cut.pre_bot, comap_inf, ← inf_assoc, inf_eq_left.mpr ((f.gc ..).mp hn)]

theorem pre_range :
    E.pre M (f.intervalMap D N E M hd hn).range = M ⊓ E ⊔ f.map N := by
  rw [range, pre_map, Cut.pre_top]

theorem len_interval_map (U) :
    len ((f.intervalMap D N E M hd hn).map U) = gap (f.map (D.pre N U)) E := by
  rw [interval_map, Cut.len_part, inf_eq_right.mpr ((f.map_mono (D.pre_le ..)).trans hn)]


theorem len_interval_range :
    len (f.intervalMap D N E M hd hn).range = gap (f.map N) E := by
  rw [range, len_interval_map, Cut.pre_top]

theorem pre_grade (U V) :
    let f' := f.intervalMap D N E M hd hn
    D.pre N (U ⊓ f'.comap V) = D.pre N U ⊓ f.comap (E.pre M V) ∧
      E.pre M (f'.map U ⊔ V) = f.map (D.pre N U) ⊔ E.pre M V := by
  constructor
  · rw [Cut.pre_inf, pre_comap, ← inf_assoc, inf_eq_left.mpr (D.pre_le ..)]
  · rw [Cut.pre_sup, pre_map, sup_comm (_ ⊓ _), sup_assoc,
      sup_eq_right.mpr (E.inf_le_pre ..)]

theorem ext_interval {g h : D.interval N ⟶ₒ Y}
    (he : ∀ x, g (D.cls N x) = h (D.cls N x)) : g = h :=
  ext fun x => by obtain ⟨x,rfl⟩ := D.cls_surjective N x; exact he x

variable {f D N E M}

theorem intervalMap_comp {F L : Z.Cut} {g : Y ⟶ₒ Z}
    (he : g.map E ≤ F) (hm : g.map M ≤ L) :
    (g.intervalMap E M F L he hm).comp (f.intervalMap D N E M hd hn) =
      (g.comp f).intervalMap D N F L
        (by rw [comp_map]; exact (g.map_mono hd).trans he)
        (by rw [comp_map]; exact (g.map_mono hn).trans hm) := by
  apply ext_interval; intro; rfl

@[simp] theorem intervalMap_id (D N : X.Cut) :
    X.id.intervalMap D N D N (by simp) (by simp) = (D.interval N).id := by
  apply ext_interval; intro; rfl


@[simp] theorem intervalMap_one (D N : X.Cut) :
    (1 : X ⟶ₒ X).intervalMap D N D N (by simp) (by simp) = 1 := intervalMap_id D N

@[simp] theorem intervalMap_zero (D N : X.Cut) (E M : Y.Cut) :
    (0 : X ⟶ₒ Y).intervalMap D N E M (by simp) (by simp) = 0 := by
  apply ext_interval; intro
  rw [zero_apply, intervalMap_cls, Cut.cls_eq_zero, incl_subMap, zero_apply]
  exact E.zero_mem

theorem intervalMap_add {g : X ⟶ₒ Y} (hd' : g.map D ≤ E) (hn' : g.map N ≤ M) :
    (f+g).intervalMap D N E M (add_map_le hd hd') (add_map_le hn hn') =
      f.intervalMap D N E M hd hn + g.intervalMap D N E M hd' hn' := by
  apply ext_interval; intro
  rw [add_apply, intervalMap_cls, intervalMap_cls, intervalMap_cls, ← map_add]
  rfl

end Hom
end OAI.NumberTheory.ShaFiniteness.Stage.Obj
