module

public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Construction.Point

/-!
# Lifting and exactness of points

If the interpretation of y lies in V and V is almost contained
in f(U), locally lift y to a point in U. The simple reason: a section
value is just a semilinear map from the test domain S landing in V.
Pullback refines S by an almost epic arrow creating a genuine solution.
This is the key property making almost inclusions into inclusions.
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.StagePortal
open Stage Stage.Obj

variable {I : Type} {s : ScoreScale I} {C : I → Stage}

namespace Forest

section
variable {H : Stage} (M : H.Motion) {X Y S : H.Obj} (t : ℝ)

def twistCut (U : X.Cut) : (M.twist t X).Cut :=
  ⟨U.sg, (M.tw_adm ..).mpr U.adm⟩

theorem len_twistCut (U : X.Cut) : len (twistCut M t U) = len U := by
  have h : M.Semi t U.sub (twistCut M t U).sub (fun x => x) :=
    Motion.of_inj (twistCut M t U).incl (Cut.incl_injective _)
      (without_expected_type (M.push t X).pre U.incl.isHom)
  simpa using (h.vol_eq Function.bijective_id).symm

private theorem refine_single (U : X.Cut) (V : Y.Cut) (f : X ⟶ₒ Y)
    (g : S → Y) (hg : M.Semi t S Y g) (hv : ∀ w, g w ∈ V) :
    ∃ (W : H.Obj) (p : W ⟶ₒ S) (x : W → X),
      gap ⊤ p.range ≤ gap V (f.map U) ∧
      M.Semi t W X x ∧
      ∀ w, x w ∈ U ∧ f (x w) = g (p w) := by
  let T := M.twist t S
  let g' : T ⟶ₒ Y := ⟨g, Motion.as_src.mp hg⟩
  have h : (T ×ₒ X).IsCut (fun p => p.2 ∈ U ∧ f p.2 = g' p.1) :=
    (U.isCut.comp (IsHom.snd T X)).and <|
      (f.isHom.comp (IsHom.snd ..)).eq (g'.isHom.comp (IsHom.fst ..))
  let R := h.cut.sub
  let W := M.twist (-t) R
  have back : M.Semi t W R (fun w => w) := by
    simpa only [neg_neg] using! M.pull (-t) R
  let p' : R ⟶ₒ T := (fst ..).comp h.cut.incl
  have hp : IsHom W S p' := by
    apply M.zero.mp
    simpa only [add_neg_cancel] using! M.comp (back.post p'.isHom) (M.pull t S)
  let p : W ⟶ₒ S := ⟨_, hp⟩
  refine ⟨W, p, _, ?_, back.post ((snd ..).comp h.cut.incl).isHom, fun w => w.2⟩
  have hr : g'.comap (f.map U) ≤ twistCut M t p.range := by
    intro a ha
    obtain ⟨b,hb,e⟩ := Hom.mem_map.mp (Hom.mem_comap.mp ha)
    exact Hom.mem_range (f := p) |>.mpr ⟨⟨(a,b), hb, e⟩, rfl⟩
  calc
    gap ⊤ p.range = gap ⊤ (twistCut M t p.range) := by
      simp [gap_eq, len_twistCut]
    _ ≤ gap ⊤ (g'.comap (f.map U)) := gap_anti_right _ hr
    _ ≤ _ := by
      rw [← Hom.gap_map]
      exact gap_mono_left (Hom.map_le.mpr fun _ _ => hv _) _

end

theorem null_mono {x y : I → ℝ} (h : s.Reads x 0) (h₀ : ∀ i, 0 ≤ y i)
    (h₁ : ∀ i, y i ≤ x i) : s.Reads y 0 := by
  have k := (h.bound.mono h₀ h₁).reads
  have e := le_antisymm (k.le h h₁) (k.nonneg h₀)
  rwa [← e]

variable (F : Forest s C) {X Y : ObFam C}

private theorem refine_family (U : X.Cuts) (V : Y.Cuts) (f : X.Arrow Y)
    (hv : s.Reads (fun i => gap (V i) ((f i).map (U i))) 0)
    (t : ℝ) (j : F.J) (g : Maps (F.S j) Y) (hg : F.Semi t g)
    (h : ∀ i w, g i w ∈ V i) :
    ∃ (k : F.J) (e : F.Edge j k) (x : Maps (F.S k) X),
      F.Semi t x ∧ ∀ i w, x i w ∈ U i ∧ f i (x i w) = g i (e.f i w) := by
  choose W p x hp hx H using fun i =>
    refine_single (F.M i) t (U i) (V i) (f i) (g i) (hg i) (h i)
  obtain ⟨k,⟨b⟩⟩ := F.cover W
  refine ⟨k, ⟨fun i => (p i).comp (b i).hom, ?_⟩, fun i w => x i (b i w),
    fun i => without_expected_type (hx i).pre (b i).hom.isHom,
    fun i w => H i (b i w)⟩
  refine null_mono hv (fun i => gap_nonneg ..) fun i => ?_
  rw [← Hom.map_top, Hom.comp_map, Hom.map_top, Hom.range_eq_top.mpr (b i).surjective]
  exact hp i

theorem lift_le (U : X.Cuts) (V : Y.Cuts) (f : X.Arrow Y)
    (hv : s.Reads (fun i => gap (V i) ((f i).map (U i))) 0) :
    F.cut V ≤ (F.cut U).map (F.map f) := by
  intro y hy
  obtain ⟨y,rfl⟩ := F.classOf_surj y
  let P (t : ℝ) a (x : F.DataAt X a) :=
    F.Semi t x ∧ ∀ i w, x i w ∈ U i ∧ f i (x i w) = y.val t a i w
  have patched t : ∃ x, ∀ᶠ a in F.filter, P t a (x a) ∧ F.Compat x a := by
    apply F.patch
    · intro a
      obtain ⟨b,hb,H⟩ :=
        F.eventually.mp ((y.property t).and (F.mem_cut.mp hy t)) a
      obtain ⟨⟨hg,hc⟩,h⟩ := H b le_rfl
      obtain ⟨k,e,x,hx,j⟩ := F.refine_family U V f hv t _ _ hg h
      exact ⟨_, hb.trans (b.le_child e), x, hx, fun i w => by rw [hc k e]; exact j i w⟩
    · filter_upwards [y.property t] with a h x hx k e
      exact ⟨fun i => (hx.1 i).pre (e.f i).isHom,
        fun i w => by rw [h.2 k e]; exact hx.2 i _⟩
  choose x hx using patched
  let x' : F.Repr X := ⟨x, fun t => (hx t).mono fun _ h => ⟨h.1.1, h.2⟩⟩
  refine ⟨F.classOf x', F.mem_cut.mpr fun t =>
    (hx t).mono fun _ h i w => (h.1.2 i w).1, ?_⟩
  rw [map, act_class, classOf_eq]
  exact fun t => (hx t).mono fun _ h i w => by
    rw [actRep_apply, sub_zero]; exact (h.1.2 i w).2

theorem cut_map (f : X.Arrow Y) (U : X.Cuts) :
    F.cut (fun i => (f i).map (U i)) = (F.cut U).map (F.map f) := by
  refine le_antisymm (F.lift_le _ _ _ (by simpa using s.reads_zero)) ?_
  rw [AddSubgroup.map_le_iff_le_comap, ← cut_comap]
  exact F.cut_mono (fun i => (f i).gc.le_u_l _)

theorem cut_le {U V : X.Cuts} (h : s.Reads (fun i => gap (U i) (V i)) 0) :
    F.cut U ≤ F.cut V := by
  simpa [map_id] using F.lift_le V U (fun i => (X i).id) (by simpa using h)

theorem cut_sup (U V : X.Cuts) :
    F.cut (fun i => U i ⊔ V i) = F.cut U ⊔ F.cut V := by
  apply le_antisymm _ (sup_le (F.cut_mono fun _ => le_sup_left)
    (F.cut_mono fun _ => le_sup_right))
  let Z : ObFam C := fun i => X i ×ₒ X i
  let W : Z.Cuts := fun i => (U i).prod (V i)
  let p : Z.Arrow X := fun _ => fst ..; let q : Z.Arrow X := fun _ => snd ..
  let f : Z.Arrow X := fun i => p i + q i
  have h i : U i ⊔ V i ≤ (f i).map (W i) := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Cut.mem_sup.mp hx
    exact Hom.mem_map.mpr ⟨(a,b), ⟨ha, hb⟩, rfl⟩
  refine (F.cut_mono h).trans ?_
  rw [cut_map, show F.map f = _ from F.map_add_map p q]
  rintro _ ⟨z,hz,rfl⟩
  have hp : F.cut W ≤ (F.cut U).comap (F.map p) := by
    rw [← cut_comap]; exact F.cut_mono fun i _ h => h.1
  have hq : F.cut W ≤ (F.cut V).comap (F.map q) := by
    rw [← cut_comap]; exact F.cut_mono fun i _ h => h.2
  exact AddSubgroup.mem_sup.mpr ⟨F.map p z, hp hz, F.map q z, hq hz, rfl⟩

end Forest
end OAI.NumberTheory.ShaFiniteness.StagePortal
