module

public import OAI.NumberTheory.Transcendence.Lefschetz.HS
import OAI.NumberTheory.Transcendence.Shared.FilterAverage

/-! # Cohomology of a directed union

For an exhaustion of spaces by subspaces (with each compact contained in some
member), singular cohomology with field coefficients is an inverse limit.
We treat spaces in diagrams and use an averaging argument on cochains.
-/

open CategoryTheory Function Topology Set Filter

noncomputable section

namespace OAI.NumberTheory.Transcendence.Cell

open Betti

variable {C : Type*} [Category* C] {F G : C ⥤ TopCat.{0}}
  {X : Cell C} {m n : ℤ} {K ι : Type}

section
variable [AddCommGroup K]

/-- Pullback for a transformation of diagrams, at cochain level corresponding to `natS`. -/
public abbrev natCS (X : Cell C) (K : Type) [AddCommGroup K] (f : F ⟶ G) :
    X.CS G K ⟶ₖ X.CS F K := X.cohNat (viaPull K f)

public lemma natCS_id : X.natCS K (𝟙 F) = Cx.Hom.id _ := by
  rw [natCS, viaPull_id, cohNat_id]

public lemma natCS_comp {H : C ⥤ TopCat.{0}} (f : F ⟶ G) (g : G ⟶ H) :
    X.natCS K (f ≫ g) = (X.natCS K f).comp (X.natCS K g) := by
  rw [natCS, viaPull_comp, cohNat_comp]

public lemma natCS_natCS {H : C ⥤ TopCat.{0}}
    (f : F ⟶ G) (g : G ⟶ H) (x : (X.CS H K).E n) :
    (natCS X K f).f n ((natCS X K g).f n x) = (natCS X K (f ≫ g)).f n x := by
  rw [natCS, natCS, natCS, viaPull_comp]
  rfl

public lemma natCS_surj (f : F ⟶ G) (hf : ∀ k, Injective (f.app (X.X k))) :
    Surjective ((natCS X K f).f n) := by
  intro x
  have hall (k : X.ι) (q : ℤ) :
      ∃ y : (cochain K (G.obj (X.X k))).E q,
        (X.deg k + q ≠ n → y = 0) ∧
        (Betti.pull K (f.app (X.X k)).hom).f q y = x.val k q := by
    by_cases h : X.deg k + q ≠ n
    · exact ⟨0, fun _ ↦ rfl, by rw [map_zero, x.supp k q h]⟩
    · obtain ⟨y, hy⟩ := pull_surjective _ (hf k) (x.val k q)
      exact ⟨y, fun ne ↦ (h ne).elim, hy⟩
  choose y supp eq using hall
  exact ⟨⟨y, supp⟩, coh_ext eq⟩

private def family (x : ι → (X.CS F K).E n) : (X.CS F (ι → K)).E n :=
  ⟨fun k q s i ↦ (x i).val k q s, fun k q h ↦ funext fun s ↦ funext fun i ↦ by
    rw [(x i).supp k q h]
    rfl⟩

private abbrev proj (X : Cell C) (F : C ⥤ TopCat.{0}) (K : Type) [AddCommGroup K] (i : ι) :
    X.CS F (ι → K) ⟶ₖ X.CS F K :=
  X.cohNat (viaPost _ (Pi.evalAddMonoidHom (fun _ ↦ K) i))

private lemma proj_family (x : ι → (X.CS F K).E n) (i : ι) :
    (proj X F K i).f n (family x) = x i := rfl

private lemma proj_ext {x y : (X.CS F (ι → K)).E n}
    (h : ∀ i, (proj X F K i).f n x = (proj X F K i).f n y) : x = y :=
  coh_ext fun k q ↦ funext fun s ↦ funext fun i ↦ congrArg (fun a ↦ a.val k q s) (h i)

private lemma d_family (h : n + 1 = m) (x : ι → (X.CS F K).E n) :
    (X.CS F (ι → K)).d h (family x) = family (fun i ↦ (X.CS F K).d h (x i)) :=
  proj_ext fun i ↦ by rw [← Cx.Hom.comm, proj_family, proj_family]

end

section
variable [Field K] (l : Filter ι) [NeBot l]

private def avg (x : ι → (X.CS F K).E n) : (X.CS F K).E n :=
  (X.cohNat (viaPost _ (filterAverage l K).toAddMonoidHom)).f n (family x)

private lemma d_avg (h : n + 1 = m) (x : ι → (X.CS F K).E n) :
    (X.CS F K).d h (avg l x) = avg l (fun i ↦ (X.CS F K).d h (x i)) := by
  rw [avg, Cx.Hom.comm, d_family]
  rfl

private lemma natCS_avg (f : F ⟶ G) (x : ι → (X.CS G K).E n) :
    (natCS X K f).f n (avg l x) = avg l (fun i ↦ (natCS X K f).f n (x i)) := rfl

private lemma avg_val (x : ι → (X.CS F K).E n) (k : X.ι) (q : ℤ) (s) :
    (avg l x).val k q s = filterAverage l K (fun i ↦ (x i).val k q s) := rfl

private lemma avg_eq {x : ι → (X.CS F K).E n} {a : (X.CS F K).E n}
    (h : ∀ᶠ i in l, x i = a) : avg l x = a :=
  coh_ext fun _ _ ↦ funext fun _ ↦ by
    rw [avg_val]
    exact filterAverage_eq _ _ (h.mono fun i hi ↦ by rw [hi])

private lemma avg_sub (x y : ι → (X.CS F K).E n) :
    avg l x - avg l y = avg l (fun i ↦ x i - y i) := by
  rw [avg, avg, ← map_sub]; rfl

private lemma avg_bdry {x : ι → (X.CS F K).E n} {a : (X.CS F K).E n}
    (h : ∀ᶠ i in l, (X.CS F K).Bdry (x i - a)) :
    (X.CS F K).Bdry (avg l x - a) := by
  classical
  choose! y hy using show ∀ i, (X.CS F K).Bdry (x i - a) →
      ∃ y, (X.CS F K).d (sub_add_cancel n 1) y = x i - a from fun _ hi ↦ hi
  refine ⟨avg l y, ?_⟩
  have sub_eq : avg l x - (X.CS F K).d (sub_add_cancel n 1) (avg l y) = a := by
    rw [d_avg, avg_sub]
    exact avg_eq l (h.mono fun i hi ↦ by rw [hy i hi, sub_sub_cancel])
  exact (sub_sub_cancel (avg l x) _).symm.trans (congrArg (avg l x - ·) sub_eq)

end

public lemma natCS_H [Ring K] (f : F ⟶ G) (x : X.HS G K n) :
    (X.natCS K f).H n x = X.natS K n f x := rfl

variable {D : ι → C ⥤ TopCat.{0}}

/-- A diagram of spaces presented by a union. The useful case is when
`ι` is a directed order. -/
public structure IsUnion (X : Cell C) [Preorder ι] (inc : ∀ i, D i ⟶ F)
    (step : ∀ i j : ι, i ≤ j → (D i ⟶ D j)) : Prop where
  embedding (i : ι) (k : X.ι) : IsEmbedding ((inc i).app (X.X k))
  factor (i j : ι) (h : i ≤ j) : step i j h ≫ inc j = inc i
  capture (k : X.ι) (T : Set (F.obj (X.X k))) : IsCompact T →
    ∃ i, T ⊆ range ((inc i).app (X.X k))

namespace IsUnion

variable [Preorder ι] {inc : ∀ i, D i ⟶ F}
    {step : ∀ i j : ι, i ≤ j → (D i ⟶ D j)}
    (h : X.IsUnion inc step)
include h

private lemma natCS_step [AddCommGroup K] (i j : ι) (hij : i ≤ j)
    (x : (X.CS F K).E n) :
    (natCS X K (step i j hij)).f n ((natCS X K (inc j)).f n x) =
      (natCS X K (inc i)).f n x := by rw [natCS_natCS, h.factor]

private lemma surj [AddCommGroup K] (i : ι) : Surjective ((natCS X K (inc i)).f n) :=
  natCS_surj _ (fun k ↦ (h.embedding i k).injective)

public lemma natCS_ext [AddCommGroup K] {x y : (X.CS F K).E n}
    (e : ∀ i, (natCS X K (inc i)).f n x = (natCS X K (inc i)).f n y) :
    x = y := by
  refine coh_ext fun k q ↦ ?_
  cases q with
  | negSucc _ => exact funext fun z ↦ isEmptyElim z
  | ofNat m =>
    refine eval_ext m rfl fun s ↦ ?_
    obtain ⟨i, hi⟩ := h.capture k (range s) (isCompact_range s.continuous)
    choose f hf using fun t ↦ hi (mem_range_self t)
    have cf : Continuous f := (h.embedding i k).continuous_iff.mpr
      (s.continuous.congr (fun t ↦ (hf t).symm))
    let s' : C(simplex m, (D i).obj (X.X k)) := ⟨f, cf⟩
    rw [← show ((inc i).app (X.X k)).hom.comp s' = s from ContinuousMap.ext hf,
      ← eval_pull, ← eval_pull]
    exact congrArg (fun z ↦ eval m rfl (z.val k _) s') (e i)

variable [IsDirectedOrder ι] [Nonempty ι]

public lemma natCS_glue [AddCommGroup K] (a : ∀ i, (X.CS (D i) K).E n)
    (ha : ∀ i j, ∀ hij : i ≤ j, (natCS X K (step i j hij)).f n (a j) = a i) :
    ∃ x, ∀ i, (natCS X K (inc i)).f n x = a i := by
  classical
  choose y ey using fun i ↦ h.surj i (a i)
  have avg : ∃ A : (ι → K) → K, ∀ f c, (∀ᶠ i in atTop, f i = c) → A f = c := by
    refine ⟨fun f ↦ if e : ∃ c, ∀ᶠ i in atTop, f i = c then e.choose else 0, ?_⟩
    intro f c eq
    have e : ∃ c, ∀ᶠ i in atTop, f i = c := ⟨_, eq⟩
    simp only [dite_eq_left e]
    exact ((e.choose_spec.and eq).mono fun _ hi ↦ hi.1.symm.trans hi.2).exists.choose_spec
  obtain ⟨A, hA⟩ := avg
  refine ⟨⟨fun k q s ↦ A fun i ↦ (y i).val k q s, ?_⟩, fun i ↦ ?_⟩
  · exact fun k q hq ↦ funext fun s ↦ hA _ _ (.of_forall fun i ↦ by rw [(y i).supp k q hq])
  · refine coh_ext fun k q ↦ funext fun s ↦
      hA (fun j ↦ ((natCS X K (inc i)).f n (y j)).val k q s) _ ?_
    filter_upwards [eventually_ge_atTop i] with j hij
    rw [← h.natCS_step i j hij, ey, ha]

variable [Field K]

public lemma eq_zero {x : X.HS F K n} (e : ∀ i, X.natS K n (inc i) x = 0) :
    x = 0 := by
  obtain ⟨x, hx, rfl⟩ := Cx.cl_surj x
  have ex (i) : ∃ y, (natCS X K (inc i)).f n ((X.CS F K).d (sub_add_cancel n 1) y) =
      (natCS X K (inc i)).f n x := by
    have bd : (X.CS (D i) K).Bdry ((natCS X K (inc i)).f n x) := by
      rw [← Cx.cl_eq_zero (hx.map _), ← Cx.Hom.H_cl _ hx]
      exact e i
    obtain ⟨y, hy⟩ := bd
    obtain ⟨z, rfl⟩ := h.surj i y
    exact ⟨z, by rwa [← Cx.Hom.comm]⟩
  choose y hy using ex
  refine (Cx.cl_eq_zero hx).mpr ⟨avg atTop y, h.natCS_ext fun i ↦ ?_⟩
  rw [d_avg, natCS_avg]
  exact avg_eq _ ((eventually_ge_atTop i).mono fun j hij ↦ by
    rw [← h.natCS_step i j hij, hy, h.natCS_step])

/-- Uniqueness of a class given restrictions to an exhaustion. -/
public lemma ext {x y : X.HS F K n}
    (e : ∀ i, X.natS K n (inc i) x = X.natS K n (inc i) y) :
    x = y :=
  sub_eq_zero.mp (h.eq_zero fun i ↦ by rw [map_sub, e, sub_self])

/-- Existence of a class realizing compatible restrictions to an exhaustion. -/
public lemma glue (a : ∀ i, X.HS (D i) K n)
    (ha : ∀ i j, ∀ hij : i ≤ j, X.natS K n (step i j hij) (a j) = a i) :
    ∃ x, ∀ i, X.natS K n (inc i) x = a i := by
  choose z hz ez using fun i ↦ Cx.cl_surj (a i)
  choose y ey using fun i ↦ h.surj i (z i)
  let x := avg atTop y
  have bd (i) : (X.CS (D i) K).Bdry ((natCS X K (inc i)).f n x - z i) := by
    unfold x
    rw [natCS_avg]
    apply avg_bdry
    filter_upwards [eventually_ge_atTop i] with j hij
    rw [← h.natCS_step i j hij, ey,
      ← Cx.cl_eq_cl ((hz j).map _) (hz i), ← Cx.Hom.H_cl _ (hz j), ez, ez]
    exact ha i j hij
  have hx : (X.CS F K).Cycle x := by
    refine h.natCS_ext fun i ↦ ?_
    have t := (bd i).cycle.add (hz i)
    rw [sub_add_cancel] at t
    rw [map_zero, ← Cx.Hom.comm]
    exact t
  refine ⟨(X.CS F K).cl x, fun i ↦ ?_⟩
  rw [natS_apply, Cx.Hom.H_cl _ hx, ← ez i]
  exact (Cx.cl_eq_cl (hx.map _) (hz i)).mpr (bd i)

end IsUnion

public lemma isUnion_of_interior [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (inc : ∀ i, D i ⟶ F) (step : ∀ i j : ι, i ≤ j → (D i ⟶ D j))
    (emb : ∀ i k, IsEmbedding ((inc i).app (X.X k)))
    (fac : ∀ i j, ∀ h : i ≤ j, step i j h ≫ inc j = inc i)
    (cover : ∀ k x, ∃ i, x ∈ interior (range ((inc i).app (X.X k)))) :
    X.IsUnion inc step where
  embedding := emb
  factor := fac
  capture k T hT := by
    let W i := interior (range ((inc i).app (X.X k)))
    have mono : Monotone W := fun i j h ↦ by
      apply interior_mono
      rw [← fac i j h]
      rintro _ ⟨x, rfl⟩; exact ⟨(step i j h).app _ x, rfl⟩
    obtain ⟨i, hi⟩ := hT.elim_directed_cover W (fun _ ↦ isOpen_interior)
      (fun x _ ↦ mem_iUnion.mpr (cover k x)) mono.directed_le
    exact ⟨i, hi.trans interior_subset⟩

end OAI.NumberTheory.Transcendence.Cell
