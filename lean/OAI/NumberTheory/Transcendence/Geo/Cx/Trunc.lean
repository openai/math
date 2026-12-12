module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Subcomplex
public import OAI.NumberTheory.Transcendence.Geo.Cx.Cart

/-!
# Truncations

`X.truncLE n` the good upper truncation (as a subcomplex). Its
projection `truncLE.proj` to Hⁿ in degree n and adjacent
fiber sequences.
`X.truncGEKer n` the subcomplex whose quotient `X.truncGE n` is
the good lower truncation.
`X.cut n` the subcomplex in degrees ≥ n, and projection
`cut.proj` to term n.
All functorial and compatible with scalars. `Pairing` restricts
to the upper truncation (multiplicatively); likewise to the cuts.
-/

@[expose] public section
noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx} {Y : Cx} {Z : Cx}
  {i j k n : ℤ} {R : Type*} [Ring R]

def IsHLE (X : Cx) (n : ℤ) := ∀ i, n < i → Subsingleton (X.H i)
def IsHGE (X : Cx) (n : ℤ) := ∀ i, i < n → Subsingleton (X.H i)

def BoundedAbove (X : Cx) := ∃ n, X.IsLE n

def HBoundedAbove (X : Cx) := ∃ n, X.IsHLE n
def HBoundedBelow (X : Cx) := ∃ n, X.IsHGE n

lemma IsLE.H (h : X.IsLE n) : X.IsHLE n := fun i hi => by have := h i hi; infer_instance
lemma IsGE.H (h : X.IsGE n) : X.IsHGE n := fun i hi => by have := h i hi; infer_instance

lemma BoundedAbove.hBoundedAbove (h : X.BoundedAbove) : X.HBoundedAbove := by
  obtain ⟨n,h⟩ := h; exact ⟨n,h.H⟩

lemma BoundedBelow.hBoundedBelow (h : X.BoundedBelow) : X.HBoundedBelow := by
  obtain ⟨n,h⟩ := h; exact ⟨n,h.H⟩

lemma IsLE.cycle (h : X.IsLE n) (x : X.E n) : X.Cycle x := (h _ (by omega)).elim ..

lemma IsGE.bdry_iff (h : X.IsGE n) (x : X.E n) : X.Bdry x ↔ x = 0 := by
  have := h (n-1) (by omega)
  exact ⟨by rintro ⟨y,rfl⟩; rw [this.elim y 0,map_zero], by rintro rfl; exact bdry_zero⟩

lemma bijective_of_subsingletons {A B : Type*} [Nonempty A] (f : A → B)
    (a : Subsingleton A) (b : Subsingleton B) : Bijective f :=
  ⟨fun _ _ _ => a.elim .., fun _ => ⟨Classical.ofNonempty, b.elim ..⟩⟩

lemma bijective_H_iff_square {X' : Cx} {Y' : Cx} {f : X ⟶ₖ Y} {f' : X' ⟶ₖ Y'}
    {a : X ⟶ₖ X'} {b : Y ⟶ₖ Y'}
    (w : f'.comp a = b.comp f) (ha : Bijective (a.H i)) (hb : Bijective (b.H i)) :
    Bijective (f.H i) ↔ Bijective (f'.H i) := by
  have e : f'.H i ∘ (a.H i) = b.H i ∘ (f.H i) := by
    change ⇑((f'.H i).comp _) = ⇑((b.H i).comp _)
    rw [← Hom.comp_H, ← Hom.comp_H, w]
  rw [← Bijective.of_comp_iff' hb, ← e, Bijective.of_comp_iff _ ha]

/-! ## Good upper truncation -/

/-- The good truncation ≤ n. -/
def truncLE (X : Cx) (n : ℤ) : X.Subcomplex where
  obj i := {
    carrier := { x | (i = n → X.Cycle x) ∧ (n < i → x = 0) }
    zero_mem' := ⟨fun _ => cycle_zero, fun _ => rfl⟩
    add_mem' hx hy := ⟨fun h => (hx.1 h).add (hy.1 h), fun h => by rw [hx.2 h,hy.2 h,add_zero]⟩
    neg_mem' hx := ⟨fun h => (hx.1 h).neg, fun h => by rw [hx.2 h,neg_zero]⟩ }
  d_mem {i j} h _ hx := by
    refine ⟨fun _ => cycle_d .., fun _ => ?_⟩
    by_cases hi : i = n
    · exact (hx.1 hi).d_zero h
    · rw [hx.2 (by omega), map_zero]

namespace truncLE

lemma mem (x : X.E i) :
    x ∈ X.truncLE n i ↔ (i = n → X.Cycle x) ∧ (n < i → x = 0) := Iff.rfl

instance [X.Scalar R] : (X.truncLE n).Stable R :=
  ⟨fun r _ hx => ⟨fun h => (hx.1 h).smul r, fun h => by rw [hx.2 h, smul_zero]⟩⟩

lemma obj_of_lt (hi : i < n) : X.truncLE n i = ⊤ := by
  ext; simp [mem, hi.ne, hi.not_gt]

lemma obj_eq : X.truncLE n n = X.cycles n := by ext; simp [mem]

@[simp] lemma mem_eq (x : X.E n) : x ∈ X.truncLE n n ↔ X.Cycle x := by simp [mem]

lemma cycle_val (x : (X.truncLE n).cx.E n) : X.Cycle ((X.truncLE n).val x) :=
  (mem_eq _).mp ((X.truncLE n).val_mem x)

lemma obj_of_gt (hi : n < i) : X.truncLE n i = ⊥ := by
  ext; simp [mem, hi.ne', hi]

lemma isLE : (X.truncLE n).cx.IsLE n :=
  fun _ h => (Subcomplex.cx_zero_iff _).mpr (obj_of_gt h)

lemma isGE (h : X.IsGE i) : (X.truncLE n).cx.IsGE i :=
  fun _ hi => by have := h _ hi; infer_instance

lemma eq_top (h : X.IsLE n) : X.truncLE n = ⊤ :=
  top_unique (fun _ x _ => ⟨by rintro rfl; exact h.cycle x, fun hi => (h _ hi).elim ..⟩)

lemma H_injective (i : ℤ) : Injective ((X.truncLE n).ι.H i) := by
  obtain hi|hi := le_or_gt i n
  · rw [Hom.H_inj_iff]
    rintro x hx ⟨y,hy⟩
    exact ⟨(X.truncLE n).sub y (by rw [obj_of_lt (by omega)]; trivial),
      (X.truncLE n).val_ext hy⟩
  · exact fun _ => by intros; exact (isLE.H _ hi).elim ..

@[simp] lemma cycle (x : (X.truncLE n).cx.E n) : (X.truncLE n).cx.Cycle x := isLE.cycle x

lemma H_bijective (hi : i ≤ n) : Bijective ((X.truncLE n).ι.H i) := by
  refine ⟨H_injective i, (Hom.H_surj_iff _ i).mpr ?_⟩
  intro x hx
  have hmem : x ∈ (X.truncLE n).obj i :=
    (mem x).mpr ⟨fun _ => hx, fun h => (hi.not_gt h).elim⟩
  refine ⟨(X.truncLE n).sub x hmem, ?_, ?_⟩
  · exact ((X.truncLE n).cycle_sub x hmem).mpr hx
  · change X.Bdry (x - x)
    rw [sub_self]
    exact bdry_zero

lemma qiso_iff : (X.truncLE n).ι.Qiso ↔ X.IsHLE n := by
  constructor
  · intro q i hi
    exact ((q.equiv i).toEquiv.subsingleton_congr).mp (isLE.H _ hi)
  · intro h i
    obtain hi|hi := le_or_gt i n
    · exact H_bijective hi
    · exact bijective_of_subsingletons _ (isLE.H _ hi) (h _ hi)

lemma of_isLE (f : X ⟶ₖ Y) (h : X.IsLE n) (x : X.E i) :
    f.f i x ∈ Y.truncLE n i :=
  ⟨by rintro rfl; exact (h.cycle x).map f, fun hi => by rw [(h i hi).elim x 0, map_zero]⟩

def lift (f : X ⟶ₖ Y) (h : X.IsLE n) : X ⟶ₖ (Y.truncLE n).cx :=
  (Y.truncLE n).lift f (fun _ => of_isLE f h)

@[simp] lemma val_lift (f : X ⟶ₖ Y) (h : X.IsLE n) (x : X.E i) :
    (Y.truncLE n).val ((lift f h).f i x) = f.f i x := rfl

@[simp] lemma ι_lift (f : X ⟶ₖ Y) (h : X.IsLE n) :
    (Y.truncLE n).ι.comp (lift f h) = f := rfl

lemma le {A : X.Subcomplex} (h : A.cx.IsLE n) : A ≤ X.truncLE n :=
  fun _ x hx => of_isLE A.ι h (A.sub x hx)

lemma mono (h : i ≤ j) : X.truncLE i ≤ X.truncLE j :=
  le (fun _ ha => isLE _ (h.trans_lt ha))

lemma mapsTo (f : X ⟶ₖ Y) (n : ℤ) : f.MapsTo (X.truncLE n) (Y.truncLE n) :=
  fun _ _ hx => ⟨fun h => (hx.1 h).map f, fun h => by rw [hx.2 h,map_zero]⟩

lemma restrict_qiso (f : X ⟶ₖ Y) (n : ℤ) :
    (f.restrict (mapsTo f n)).Qiso ↔ ∀ i, i ≤ n → Bijective (f.H i) := by
  have e i (hi : i ≤ n) :=
    bijective_H_iff_square (f.ι_restrict (mapsTo f n)).symm (H_bijective hi) (H_bijective hi)
  refine ⟨fun h i hi => (e i hi).mp (h i), fun h i => ?_⟩
  obtain hi|hi := le_or_gt i n
  · exact (e i hi).mpr (h i hi)
  · exact bijective_of_subsingletons _ (isLE.H _ hi) (isLE.H _ hi)

lemma pairing (p : Pairing X Y Z) (h : i+j ≤ k) :
    p.MapsTo (X.truncLE i) (Y.truncLE j) (Z.truncLE k) := by
  intro u v w e x y hx hy
  by_cases hu : i < u
  · rw [hx.2 hu]; simp
  by_cases hv : j < v
  · rw [hy.2 hv]; simp
  exact ⟨fun _ => p.cycle e (hx.1 (by omega)) (hy.1 (by omega)), by intro; omega⟩

/-- Projection to cohomology. -/
def proj (X : Cx) (n : ℤ) : (X.truncLE n).cx ⟶ₖ single n (X.H n) :=
  single.lift {
    toFun := fun x => X.cl ((X.truncLE n).val x)
    map_zero' := by simp
    map_add' := by simp }
    (by rintro _ ⟨y,rfl⟩; simp)

@[simp] lemma val_proj (x : (X.truncLE n).cx.E n) :
    single.val ((proj X n).f n x) = X.cl ((X.truncLE n).val x) := by simp [proj]

lemma naturality (f : X ⟶ₖ Y) (n : ℤ) :
    (single.map n (f.H n)).comp (proj X n) =
      (proj Y n).comp (f.restrict (mapsTo f n)) := by
  apply single.lift_ext; simp

lemma H_proj (x : (X.truncLE n).cx.H n) :
    single.HEquiv n _ ((proj X n).H n x) = (X.truncLE n).ι.H n x := by
  obtain ⟨x,hx,rfl⟩ := cl_surj x; simp

@[simp] lemma linear_proj [X.Scalar R] : (proj X n).Linear R := by
  intro i r x
  by_cases h : i = n
  · subst i; ext; simp
  · exact (single.subsingleton h).elim ..

lemma pairing_proj (p : Pairing X Y Z) (h : i+j=k) :
    (p.restrict (pairing p h.le)).Maps (single.pairing h (p.H h))
      (proj X i) (proj Y j) (proj Z k) := by
  intro u v w e x y
  by_cases hw : w = k
  · obtain rfl := hw
    by_cases hu : i < u
    · rw [(isLE _ hu).elim x 0]; simp
    by_cases hv : j < v
    · rw [(isLE _ hv).elim y 0]; simp
    obtain rfl : u = i := by omega
    obtain rfl : v = j := by omega
    ext; simp
  · exact (single.subsingleton hw).elim ..

lemma proj_surjective (i : ℤ) : Surjective ((proj X n).f i) := by
  intro a
  by_cases hi : i = n
  · subst i
    obtain ⟨x,hx,h⟩ := cl_surj (single.val a)
    exact ⟨(X.truncLE n).sub x ((mem_eq x).mpr hx), single.ext (by simp [h])⟩
  · exact ⟨0, (single.subsingleton hi).elim ..⟩

end truncLE

/-! ## Good lower truncation -/

/-- Subcomplex cutting out the good truncation ≥ n. -/
def truncGEKer (X : Cx) (n : ℤ) : X.Subcomplex where
  obj i := {
    carrier := { x | (i = n → X.Bdry x) ∧ (n < i → x = 0) }
    zero_mem' := ⟨fun _ => bdry_zero, fun _ => rfl⟩
    add_mem' hx hy := ⟨fun h => (hx.1 h).add (hy.1 h), fun h => by rw [hx.2 h,hy.2 h,add_zero]⟩
    neg_mem' hx := ⟨fun h => (hx.1 h).neg, fun h => by rw [hx.2 h,neg_zero]⟩ }
  d_mem {i j} h _ hx := by
    refine ⟨fun _ => bdry_d .., fun _ => ?_⟩
    by_cases hi : i = n
    · exact (hx.1 hi).cycle.d_zero h
    · rw [hx.2 (by omega), map_zero]

abbrev truncGE (X : Cx) (n : ℤ) := (X.truncGEKer n).quot

namespace truncGEKer

lemma mem (x : X.E i) :
    x ∈ X.truncGEKer n i ↔ (i = n → X.Bdry x) ∧ (n < i → x = 0) := Iff.rfl

instance [X.Scalar R] : (X.truncGEKer n).Stable R :=
  ⟨fun r _ hx => ⟨fun h => (hx.1 h).smul r, fun h => by rw [hx.2 h, smul_zero]⟩⟩

lemma obj_of_lt (hi : i < n) : X.truncGEKer n i = ⊤ := by
  ext; simp [mem, hi.ne, hi.not_gt]

lemma obj_eq : X.truncGEKer n n = X.boundaries n := by ext; simp [mem]

@[simp] lemma mem_eq (x : X.E n) : x ∈ X.truncGEKer n n ↔ X.Bdry x := by simp [mem]

lemma obj_of_gt (hi : n < i) : X.truncGEKer n i = ⊥ := by
  ext; simp [mem, hi.ne', hi]

lemma le : X.truncGEKer n ≤ X.truncLE n :=
  fun _ _ hx => ⟨fun h => (hx.1 h).cycle, hx.2⟩

lemma of_lt (h : i < n) : X.truncLE i ≤ X.truncGEKer n :=
  fun _ _ hx => ⟨fun e => by rw [hx.2 (by omega)]; simp, fun _ => hx.2 (by omega)⟩

lemma mono (h : i ≤ j) : X.truncGEKer i ≤ X.truncGEKer j := by
  obtain h|rfl := h.lt_or_eq
  · exact le.trans (of_lt h)
  · exact le_rfl

lemma mapsTo (f : X ⟶ₖ Y) (n : ℤ) : f.MapsTo (X.truncGEKer n) (Y.truncGEKer n) :=
  fun _ _ hx => ⟨fun h => (hx.1 h).map f, fun h => by rw [hx.2 h,map_zero]⟩

lemma of_isGE (f : X ⟶ₖ Y) (h : Y.IsGE n) {x : X.E i} (hx : x ∈ X.truncGEKer n i) :
    f.f i x = 0 := by
  obtain hi|rfl|hi := lt_trichotomy i n
  · exact (h i hi).elim ..
  · exact (h.bdry_iff _).mp ((hx.1 rfl).map f)
  · rw [hx.2 hi,map_zero]

lemma eq_bot (h : X.IsGE n) : X.truncGEKer n = ⊥ :=
  le_bot_iff.mp (fun _ _ hx => of_isGE (Hom.id _) h hx)

lemma H_injective (i : ℤ) : Injective ((X.truncGEKer n).ι.H i) := by
  obtain hi|hi := le_or_gt i n
  · rw [Hom.H_inj_iff]
    rintro x hx ⟨y,hy⟩
    exact ⟨(X.truncGEKer n).sub y (by rw [obj_of_lt (by omega)]; trivial),
      (X.truncGEKer n).val_ext hy⟩
  · have : Subsingleton ((X.truncGEKer n).cx.E i) :=
      (Subcomplex.cx_zero_iff _).mpr (obj_of_gt hi)
    exact fun _ => by intros; exact Subsingleton.elim ..

lemma H_zero (hi : n ≤ i) : Subsingleton ((X.truncGEKer n).cx.H i) := by
  rw [exact_iff]
  intro x hx
  have hh : X.Bdry ((X.truncGEKer n).val x) := by
    have hm := (X.truncGEKer n).val_mem x
    rcases hi.lt_or_eq with hi|rfl
    · rw [hm.2 hi]; exact bdry_zero
    · exact hm.1 rfl
  exact (Hom.H_inj_iff (X.truncGEKer n).ι i).mp (H_injective i) x hx hh

lemma qiso_inclusion (h : i+1=n) :
    (Subcomplex.inclusion (of_lt (X := X) (by omega : i < n))).Qiso := by
  intro j
  have e :
      ((X.truncGEKer n).ι.H j) ∘
        ((Subcomplex.inclusion (of_lt (X := X) (by omega : i < n))).H j) =
      (X.truncLE i).ι.H j := by
    rw [← AddMonoidHom.coe_comp, ← Hom.comp_H, Subcomplex.ι_inclusion]
  obtain hj|hj := le_or_gt j i
  · have m := truncLE.H_bijective (X := X) hj
    rw [← e] at m
    refine ⟨m.1.of_comp, fun x => ?_⟩
    obtain ⟨y,hy⟩ := m.2 ((X.truncGEKer n).ι.H j x)
    exact ⟨y,H_injective j hy⟩
  · exact bijective_of_subsingletons _ (truncLE.isLE.H _ hj) (H_zero (by omega))

end truncGEKer

namespace truncGE
open truncGEKer

def desc (f : X ⟶ₖ Y) (h : Y.IsGE n) : X.truncGE n ⟶ₖ Y :=
  (X.truncGEKer n).desc f (fun _ _ => of_isGE f h)

@[simp] lemma desc_π_apply (f : X ⟶ₖ Y) (h : Y.IsGE n) (x : X.E i) :
    (desc f h).f i ((X.truncGEKer n).π.f i x) = f.f i x := rfl

@[simp] lemma desc_π (f : X ⟶ₖ Y) (h : Y.IsGE n) :
    (desc f h).comp (X.truncGEKer n).π = f := rfl

lemma isGE : (X.truncGE n).IsGE n :=
  fun _ h => (Subcomplex.quot_zero_iff _).mpr (obj_of_lt h)

lemma isLE (h : X.IsLE i) : (X.truncGE n).IsLE i :=
  fun _ hi => by have := h _ hi; infer_instance

lemma H_surjective (i : ℤ) : Surjective ((X.truncGEKer n).π.H i) := by
  obtain hi|hi := lt_or_ge i n
  · exact fun _ => ⟨0, (isGE.H i hi).elim ..⟩
  · exact surj_of_exact_zero ((X.truncGEKer n).shortExact.les.right rfl)
      (H_zero (by omega))

lemma H_bijective (hi : n ≤ i) : Bijective ((X.truncGEKer n).π.H i) :=
  ⟨inj_of_exact_zero ((X.truncGEKer n).shortExact.les.mid i) (H_zero hi), H_surjective i⟩

lemma qiso_iff : (X.truncGEKer n).π.Qiso ↔ X.IsHGE n := by
  constructor
  · intro q i hi
    exact ((q.equiv i).toEquiv.subsingleton_congr).mpr (isGE.H _ hi)
  · intro h i
    obtain hi|hi := lt_or_ge i n
    · exact bijective_of_subsingletons _ (h _ hi) (isGE.H _ hi)
    · exact H_bijective hi

lemma mapQuot_qiso (f : X ⟶ₖ Y) (n : ℤ) :
    (f.mapQuot (mapsTo f n)).Qiso ↔ ∀ i, n ≤ i → Bijective (f.H i) := by
  have e i (hi : n ≤ i) :=
    bijective_H_iff_square (f.mapQuot_π (mapsTo f n)) (H_bijective hi) (H_bijective hi)
  refine ⟨fun h i hi => (e i hi).mpr (h i), fun h i => ?_⟩
  obtain hi|hi := le_or_gt n i
  · exact (e i hi).mp (h i hi)
  · exact bijective_of_subsingletons _ (isGE.H _ hi) (isGE.H _ hi)

/-- Inclusion of the lowest cohomology group. -/
def incl (X : Cx) (n : ℤ) : single n (X.H n) ⟶ₖ X.truncGE n :=
  single.desc (X.desc ((X.truncGEKer n).π.f n)
    (by simp) (by simp))
    (by
      intro a
      obtain ⟨x,hx,rfl⟩ := cl_surj a
      simp [hx])

lemma incl_cl {x : X.E n} (hx : X.Cycle x) :
    (incl X n).f n (single.mk n (X.cl x)) = (X.truncGEKer n).π.f n x := by
  simp [incl,hx]

lemma naturality (f : X ⟶ₖ Y) (n : ℤ) :
    (f.mapQuot (mapsTo f n)).comp (incl X n) =
      (incl Y n).comp (single.map n (f.H n)) := by
  apply single.desc_ext
  intro a
  obtain ⟨x,hx,rfl⟩ := cl_surj a
  simp [incl_cl,hx]

lemma H_incl (x : (single n (X.H n)).H n) :
    (incl X n).H n x = (X.truncGEKer n).π.H n (single.HEquiv n _ x) := by
  obtain ⟨x,rfl⟩ := (single.HEquiv n _).symm.surjective x
  obtain ⟨x,hx,rfl⟩ := cl_surj x
  simp [single.HEquiv_symm_apply,hx,incl_cl]

@[simp] lemma linear_incl [X.Scalar R] : (incl X n).Linear R := by
  intro i r x
  by_cases hi : i = n
  · subst i
    obtain ⟨a,ha,he⟩ := cl_surj (single.val x)
    have eq : single.mk n (X.cl a) = x := single.ext he
    rw [← eq, show r • single.mk n (X.cl a) = single.mk n (X.cl (r • a)) by ext; simp [ha]]
    rw [incl_cl (ha.smul r), incl_cl ha, Subcomplex.π_smul]
  · rw [(single.subsingleton hi).elim x 0]; simp

lemma diamond (n : ℤ) :
    (incl X n).comp (truncLE.proj X n) =
      (X.truncGEKer n).π.comp (X.truncLE n).ι := by
  ext i x
  obtain hi|hi|hi := lt_trichotomy i n
  · exact (isGE i hi).elim ..
  · subst i
    simp only [Hom.comp_f, AddMonoidHom.comp_apply, Subcomplex.ι_f]
    rw [← single.mk_val ((truncLE.proj X n).f n x), truncLE.val_proj,
      incl_cl (truncLE.cycle_val x)]
  · rw [(truncLE.isLE _ hi).elim x 0,map_zero,map_zero]

end truncGE

/-! ## Truncation fiber sequences -/

/-- A simple truncation test. -/
lemma FiberSeq.of_split_range {f : X ⟶ₖ Y} {g : Y ⟶ₖ Z} (H : Homotopy (g.comp f) 0)
    (n : ℤ) (hx : X.IsHLE n) (hz : Z.IsHGE (n+1))
    (hf : ∀ i, i ≤ n → Bijective (f.H i))
    (hg : ∀ i, n < i → Bijective (g.H i)) :
    FiberSeq f g H := by
  constructor
  intro i
  obtain hi|hi := le_or_gt i n
  · have hp : Bijective ((fiber.π g).H i) :=
      ⟨inj_of_exact_zero ((fiber.les g).left (sub_add_cancel i 1)) (hz _ (by omega)),
       surj_of_exact_zero ((fiber.les g).mid i) (hz _ (by omega))⟩
    rw [← Bijective.of_comp_iff' hp, ← AddMonoidHom.coe_comp, ← Hom.comp_H, fiber.π_lift]
    exact hf i hi
  · have e : Subsingleton ((fiber g).H i) := by
      have h := sub_add_cancel i 1
      refine zero_of_exact_surj_inj ((fiber.les g).right h) ((fiber.les g).left h)
        ((fiber.les g).mid i) ?_ (hg i hi).1
      obtain hj|hj := lt_or_ge n (i-1)
      · exact (hg _ hj).2
      · exact fun _ => ⟨0,(hz _ (by omega)).elim ..⟩
    exact bijective_of_subsingletons _ (hx _ hi) e

lemma zero_of_isLE_isGE (f : X ⟶ₖ Y) (hx : X.IsLE i) (hy : Y.IsGE j) (h : i < j) :
    f = 0 := by
  ext k x
  obtain hk|hk := lt_or_ge i k
  · rw [(hx _ hk).elim x 0,map_zero,map_zero]
  · exact (hy _ (by omega)).elim ..

lemma truncFiberSeq (X : Cx) (h : i+1=j) :
    FiberSeq (X.truncLE i).ι (X.truncGEKer j).π
      (Homotopy.ofEq (zero_of_isLE_isGE _ truncLE.isLE truncGE.isGE (by omega))) := by
  subst j
  exact FiberSeq.of_split_range _ i truncLE.isLE.H truncGE.isGE.H
    (fun _ => truncLE.H_bijective) (fun _ _ => truncGE.H_bijective (by omega))

namespace truncLE

lemma inclusion_H_bijective (h : i ≤ j) (hk : k ≤ i) :
    Bijective ((Subcomplex.inclusion (mono (X := X) h)).H k) := by
  rw [← Bijective.of_comp_iff' (H_bijective (X := X) (hk.trans h)),
    ← AddMonoidHom.coe_comp, ← Hom.comp_H, Subcomplex.ι_inclusion]
  exact H_bijective hk

lemma proj_H_bijective : Bijective ((proj X n).H n) := by
  rw [← Bijective.of_comp_iff' (single.HEquiv n (X.H n)).bijective,
    show single.HEquiv n (X.H n) ∘ (proj X n).H n = (X.truncLE n).ι.H n from funext H_proj]
  exact H_bijective le_rfl

lemma fiberSeq (X : Cx) (h : i+1=j) :
    FiberSeq (Subcomplex.inclusion (mono (X := X) (by omega : i ≤ j))) (proj X j)
      (Homotopy.ofEq (zero_of_isLE_isGE _ isLE single.isGE (by omega))) := by
  subst j
  refine FiberSeq.of_split_range _ i isLE.H single.isGE.H
    (fun _ hk => inclusion_H_bijective (by omega) hk) ?_
  intro k hk
  obtain hk|hk := (show i+1 ≤ k by omega).lt_or_eq
  · exact bijective_of_subsingletons _ (isLE.H _ hk) (single.isLE.H _ hk)
  · subst k; exact proj_H_bijective

lemma proj_zero_iff (x : (X.truncLE n).cx.E i) :
    (proj X n).f i x = 0 ↔ (X.truncLE n).val x ∈ X.truncGEKer n i := by
  obtain hi|hi|hi := lt_trichotomy i n
  · rw [truncGEKer.obj_of_lt hi]
    exact iff_of_true ((single.subsingleton hi.ne).elim ..) trivial
  · subst i
    rw [single.ext_iff, map_zero, val_proj, cl_eq_zero (cycle_val _), truncGEKer.mem_eq]
  · rw [(isLE i hi).elim x 0]
    simp

lemma shortExact (X : Cx) (n : ℤ) :
    ShortExact (Subcomplex.inclusion truncGEKer.le) (proj X n) where
  inj _ := Subcomplex.inclusion_injective _
  surj _ := proj_surjective _
  exact i x := by
    rw [proj_zero_iff, Subcomplex.mem_iff, Set.mem_range]
    exact exists_congr fun _ => by rw [Subcomplex.val_ext_iff,Subcomplex.val_inclusion]

end truncLE

namespace truncGE

lemma projection_H_bijective (h : i ≤ j) (hk : j ≤ k) :
    Bijective ((Subcomplex.projection (truncGEKer.mono (X := X) h)).H k) := by
  rw [← Bijective.of_comp_iff _ (H_bijective (X := X) (h.trans hk)),
    ← AddMonoidHom.coe_comp, ← Hom.comp_H, Subcomplex.projection_π]
  exact H_bijective hk

lemma incl_H_bijective : Bijective ((incl X n).H n) := by
  rw [show ((incl X n).H n : _ → _) =
    (X.truncGEKer n).π.H n ∘ single.HEquiv n (X.H n) from funext H_incl]
  exact (H_bijective le_rfl).comp (single.HEquiv n _).bijective

lemma fiberSeq (X : Cx) (h : i+1=j) :
    FiberSeq (incl X i) (Subcomplex.projection (truncGEKer.mono (by omega : i ≤ j)))
      (Homotopy.ofEq (zero_of_isLE_isGE _ single.isLE isGE (by omega))) := by
  subst j
  refine FiberSeq.of_split_range _ i single.isLE.H isGE.H ?_
    (fun _ hk => projection_H_bijective (by omega) (by omega))
  intro k hk
  obtain hk|hk := hk.lt_or_eq
  · exact bijective_of_subsingletons _ (single.isGE.H _ hk) (isGE.H _ hk)
  · subst k; exact incl_H_bijective

end truncGE

/-! ## Stupid truncations -/

/-- Subcomplex of terms in degrees ≥ n. -/
def cut (X : Cx) (n : ℤ) : X.Subcomplex where
  obj i := supported (n ≤ i) (X.E i)
  d_mem _ _ hx := fun _ => by rw [hx (by omega),map_zero]

namespace cut

lemma mem (x : X.E i) : x ∈ X.cut n i ↔ (¬ n ≤ i → x = 0) := Iff.rfl

instance [X.Scalar R] : (X.cut n).Stable R :=
  ⟨fun _ _ hx h => by rw [hx h,smul_zero]⟩

lemma obj_of_lt (hi : i < n) : X.cut n i = ⊥ := by ext; simp [mem, hi.not_ge]
lemma obj_of_ge (hi : n ≤ i) : X.cut n i = ⊤ := by ext; simp [mem,hi]

lemma isGE : (X.cut n).cx.IsGE n :=
  fun _ hi => (Subcomplex.cx_zero_iff _).mpr (obj_of_lt hi)
lemma quot_isLE : (X.cut n).quot.IsLE (n-1) :=
  fun _ _ => (Subcomplex.quot_zero_iff _).mpr (obj_of_ge (by omega))

lemma eq_bot (h : X.IsLE i) (e : i < n) : X.cut n = ⊥ := by
  rw [← le_bot_iff]
  intro j x hx
  rw [Subcomplex.bot_obj, AddSubgroup.mem_bot]
  obtain hj|hj := le_or_gt n j
  · exact (h _ (e.trans_le hj)).elim ..
  · exact hx hj.not_ge

lemma eq_top (h : X.IsGE n) : X.cut n = ⊤ :=
  top_unique (fun i _ _ hi => (h i (not_le.mp hi)).elim ..)

lemma antitone (h : i ≤ j) : X.cut j ≤ X.cut i :=
  fun _ _ hx hi => hx (by omega)

lemma mapsTo (f : X ⟶ₖ Y) (n : ℤ) : f.MapsTo (X.cut n) (Y.cut n) :=
  fun _ _ hx hi => by rw [hx hi,map_zero]

lemma pairing (p : Pairing X Y Z) (h : k ≤ i+j) :
    p.MapsTo (X.cut i) (Y.cut j) (Z.cut k) := by
  intro a b c e x y hx hy h'
  obtain ha|ha := lt_or_ge a i
  · rw [hx ha.not_ge]; simp
  · rw [hy (by omega), map_zero]

lemma val_bijective (hi : n ≤ i) : Bijective ((X.cut n).val (i := i)) :=
  ⟨(X.cut n).val_injective, fun x => ((X.cut n).mem_iff x).mp (by rw [obj_of_ge hi]; trivial)⟩

lemma H_surjective (hi : n ≤ i) : Surjective ((X.cut n).ι.H i) := by
  rw [Hom.H_surj_iff]
  intro x hx
  exact ⟨(X.cut n).sub x (by rw [obj_of_ge hi]; trivial), by simp [hx], by simp⟩

lemma H_bijective (hi : n < i) : Bijective ((X.cut n).ι.H i) := by
  refine ⟨?_, H_surjective hi.le⟩
  exact inj_of_exact_zero ((X.cut n).shortExact.les.left (sub_add_cancel i 1))
    (quot_isLE.H _ (by omega))

lemma π_bijective (hi : i < n) : Bijective ((X.cut n).π.f i) :=
  ⟨inj_of_exact_zero ((X.cut n).shortExact.exact _) (isGE _ hi), (X.cut n).π_surjective⟩

lemma π_H_injective (hi : i < n) : Injective ((X.cut n).π.H i) :=
  inj_of_exact_zero ((X.cut n).shortExact.les.mid _) (isGE.H _ hi)

lemma π_H_bijective (hi : i+1 < n) : Bijective ((X.cut n).π.H i) :=
  ⟨π_H_injective (by omega),
   surj_of_exact_zero ((X.cut n).shortExact.les.right rfl) (isGE.H _ hi)⟩

def proj (X : Cx) (n : ℤ) : (X.cut n).cx ⟶ₖ single n (X.E n) :=
  single.lift (X.cut n).val (by intro x hx; rw [(isGE.bdry_iff x).mp hx,map_zero])

@[simp] lemma val_proj (x : (X.cut n).cx.E n) :
    single.val ((proj X n).f n x) = (X.cut n).val x := by simp [proj]

lemma proj_bijective : Bijective ((proj X n).f n) := by
  have e : Bijective (single.val : (single n (X.E n)).E n →+ _) :=
    ⟨fun _ _ => single.ext, fun x => ⟨single.mk n x, rfl⟩⟩
  rw [← Bijective.of_comp_iff' e,
    show single.val ∘ (proj X n).f n = (X.cut n).val from funext val_proj]
  exact val_bijective le_rfl

@[simp] lemma linear_proj [X.Scalar R] : (proj X n).Linear R := by
  intro i r x
  by_cases hi : i = n
  · subst i; ext; simp
  · exact (single.subsingleton hi).elim ..

lemma naturality (f : X ⟶ₖ Y) (n : ℤ) :
    (single.map n (f.f n)).comp (proj X n) =
      (proj Y n).comp (f.restrict (mapsTo f n)) := by apply single.lift_ext; simp

lemma shortExact (X : Cx) (h : i+1=j) :
    ShortExact (Subcomplex.inclusion (antitone (by omega : i ≤ j))) (proj X i) where
  inj _ := Subcomplex.inclusion_injective _
  exact k x := by
    constructor
    · intro hx
      by_cases hk : j ≤ k
      · exact ⟨(X.cut j).sub ((X.cut i).val x) (by rw [obj_of_ge hk]; trivial), rfl⟩
      · have : x = 0 := by
          by_cases he : k = i
          · subst k; exact proj_bijective.1 (by rw [hx,map_zero])
          · exact (isGE k (by omega)).elim ..
        exact ⟨0,this.symm⟩
    · rintro ⟨x,rfl⟩
      by_cases he : k = i
      · rw [(isGE k (by omega : k < j)).elim x 0, map_zero,map_zero]
      · exact (single.subsingleton he).elim ..
  surj k := by
    by_cases he : k = i
    · subst k; exact proj_bijective.2
    · exact fun _ => ⟨0, (single.subsingleton he).elim ..⟩

lemma pairing_proj (p : Pairing X Y Z) (h : i+j=k) :
    (p.restrict (pairing p h.ge)).Maps (single.pairing h (p.f h))
      (proj X i) (proj Y j) (proj Z k) := by
  intro u v w e x y
  by_cases hw : w = k
  · obtain rfl := hw
    by_cases hu : u < i
    · rw [(isGE _ hu).elim x 0]; simp
    by_cases hv : v < j
    · rw [(isGE _ hv).elim y 0]; simp
    obtain rfl : u = i := by omega
    obtain rfl : v = j := by omega
    ext; simp
  · exact (single.subsingleton hw).elim ..

end cut
end OAI.NumberTheory.Transcendence.Cx
