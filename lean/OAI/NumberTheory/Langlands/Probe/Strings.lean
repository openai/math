module

public import OAI.NumberTheory.Langlands.Probe.Inclusion
public import OAI.NumberTheory.Langlands.Probe.TriSum
public import OAI.NumberTheory.Langlands.Price.RelationDef
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import OAI.NumberTheory.Langlands.TriCat.StableOrth
import OAI.NumberTheory.Langlands.TriCat.StableImage
import OAI.NumberTheory.Langlands.TriCat.TriBiprod
public import OAI.NumberTheory.Langlands.Probe.Pencil
public import OAI.NumberTheory.Langlands.DG.Kan
public import OAI.NumberTheory.Langlands.Probe.SubLine.Discrete
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.DG.Strict.Adjoint
import OAI.NumberTheory.Langlands.DG.PostH
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri

/-!
# Telescopes to test null sequences

Build a triangle from countable coproducts/products. Orthogonality
of its telescope to a stable image is characterized by bijectivity
of Δ.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory Limits TriCat Function

variable {C D E : TriCat}

private lemma Inclusion.stable_tel {j : E ⥤ C} (a : Inclusion j) : C.Stable (InIm j) := by
  let : j.Full := ⟨fun {_ _} f => (a.bij).2 f⟩
  exact a.exact.stable_essImage

private lemma sandwich {A B : Type*} (q : A → B) (hq : Bijective q)
    {f : A → A} {g : B → B} (c : ∀ a, q (f a) = g (q a)) :
    Bijective f ↔ Bijective g := by
  rw [← hq.of_comp_iff' f, ← hq.of_comp_iff g,
    show q ∘ f = g ∘ q from funext c]

def Contract {X : ℕ → C} (f : ∀ n, X n ⟶ X (n+1)) (Y : C) : Prop :=
  Bijective (fun g : ∀ n, X n ⟶ Y =>
    fun n => g n - (f n ≫ g (n+1)))

def Tel {X : ℕ → C} (f : ∀ n, X n ⟶ X (n+1)) (T : C) : Prop :=
  ∃ (S : C) (i : ∀ n, X n ⟶ S) (δ : S ⟶ S) (p : S ⟶ T),
    (∀ Y, Bijective (fun g : S ⟶ Y => fun n => i n ≫ g)) ∧
    (∀ n, i n ≫ δ = i n - (f n ≫ i (n+1))) ∧
    C.tri δ p

def Contra {X : ℕ → C} (f : ∀ n, X (n+1) ⟶ X n) (Y : C) : Prop :=
  Bijective (fun g : ∀ n, Y ⟶ X n =>
    fun n => g n - (g (n+1) ≫ f n))

def Let {X : ℕ → C} (f : ∀ n, X (n+1) ⟶ X n) (T : C) : Prop :=
  ∃ (S : C) (i : ∀ n, S ⟶ X n) (δ : S ⟶ S) (p : T ⟶ S),
    (∀ Y, Bijective (fun g : Y ⟶ S => fun n => g ≫ i n)) ∧
    (∀ n, δ ≫ i n = i n - (i (n+1) ≫ f n)) ∧
    C.tri p δ

lemma Contract.iso {X : ℕ → C} {f : ∀ n, X n ⟶ X (n+1)} {Y Z}
    (h : Contract f Y) (e : Y ≅ Z) : Contract f Z := by
  have bij : Bijective (fun g : ∀ n, X n ⟶ Y => fun n =>
      g n ≫ e.hom) := by
    exact bijective_iff_has_inverse.mpr
      ⟨fun g n => g n ≫ e.inv, fun g => by simp, fun g => by simp⟩
  unfold Contract at *
  refine (sandwich _ bij ?_).mp h
  intro g
  funext n
  dsimp only
  rw [Preadditive.sub_comp, Category.assoc]

lemma existsTel [HasCoproducts.{0} C] (X : ℕ → C) (f : ∀ n, X n ⟶ X (n+1)) :
    ∃ T, Tel f T := by
  let i := Sigma.ι X
  let δ := Sigma.desc (fun n => i n - (f n ≫ i (n+1)))
  obtain ⟨T,p,t⟩ := C.cone δ
  refine ⟨T,_,i,δ,p,fun Y => ?_, fun _ => Sigma.ι_comp_desc ..,t⟩
  exact ⟨fun _ _ h => Sigma.hom_ext _ _ (congrFun h),
    fun _ => ⟨_,funext fun _ => Sigma.ι_comp_desc ..⟩⟩

lemma Contra.iso {X : ℕ → C} {f : ∀ n, X (n+1) ⟶ X n} {Y Z}
    (h : Contra f Y) (e : Y ≅ Z) : Contra f Z := by
  have bij : Bijective (fun g : ∀ n, Y ⟶ X n => fun n =>
      e.inv ≫ g n) := by
    exact bijective_iff_has_inverse.mpr
      ⟨fun g n => e.hom ≫ g n, fun g => by simp, fun g => by simp⟩
  unfold Contra at *
  refine (sandwich _ bij ?_).mp h
  intro g
  funext n
  dsimp only
  rw [Preadditive.comp_sub, Category.assoc]

lemma existsLet [HasProducts.{0} C] (X : ℕ → C) (f : ∀ n, X (n+1) ⟶ X n) :
    ∃ T, Let f T := by
  let i := Pi.π X
  let δ := Pi.lift (fun n => i n - (i (n+1) ≫ f n))
  obtain ⟨T,p,t⟩ := C.fiber δ
  refine ⟨T,_,i,δ,p,fun Y => ?_, fun _ => Pi.lift_comp_π ..,t⟩
  exact ⟨fun _ _ h => Pi.hom_ext _ _ (congrFun h),
    fun _ => ⟨_,funext fun _ => Pi.lift_comp_π ..⟩⟩

lemma Tel.contract {X : ℕ → C} {f : ∀ n, X n ⟶ X (n+1)} {T : C}
    (h : Tel f T) {P} (s : C.Stable P) :
    (∀ Y, P Y → Contract f Y) ↔ C.lorth P T := by
  obtain ⟨S,i,δ,p,b,w,t⟩ := h
  rw [t.lorth_cone s]
  refine forall_congr' fun Y => forall_congr' fun _ => Iff.symm (sandwich _ (b Y) ?_)
  intro g
  funext n
  dsimp only
  rw [← Category.assoc, w, Preadditive.sub_comp, Category.assoc]

lemma Tel.test {X : ℕ → C} {f : ∀ n, X n ⟶ X (n+1)} {T : C}
    (h : Tel f T) {j : E ⥤ C} (a : Inclusion j) :
    (∀ Y, Contract f (j.obj Y)) ↔ ∀ Y, ∀ g : T ⟶ j.obj Y, g = 0 := by
  constructor
  · intro c
    have k := (h.contract a.stable_tel).mp fun _ ⟨Y,⟨e⟩⟩ => (c Y).iso e
    exact fun _ => k _ (inIm j _)
  · intro k Y
    refine (h.contract a.stable_tel).mpr ?_ _ (inIm j Y)
    rintro _ ⟨Z,⟨e⟩⟩ g
    rw [← cancel_mono e.inv, zero_comp]
    exact k _ _

lemma Let.contract {X : ℕ → C} {f : ∀ n, X (n+1) ⟶ X n} {T : C}
    (h : Let f T) {P} (s : C.Stable P) :
    (∀ Y, P Y → Contra f Y) ↔ C.rorth P T := by
  obtain ⟨S,i,δ,p,b,w,t⟩ := h
  rw [t.rorth_fiber s]
  refine forall_congr' fun Y => forall_congr' fun _ => Iff.symm (sandwich _ (b Y) ?_)
  intro g
  funext n
  dsimp only
  rw [Category.assoc, w, Preadditive.comp_sub, Category.assoc]

lemma Let.test {X : ℕ → C} {f : ∀ n, X (n+1) ⟶ X n} {T : C}
    (h : Let f T) {j : E ⥤ C} (a : Inclusion j) :
    (∀ Y, Contra f (j.obj Y)) ↔ ∀ Y, ∀ g : j.obj Y ⟶ T, g = 0 := by
  constructor
  · intro c
    have k := (h.contract a.stable_tel).mp fun _ ⟨Y,⟨e⟩⟩ => (c Y).iso e
    exact fun _ => k _ (inIm j _)
  · intro k Y
    refine (h.contract a.stable_tel).mpr ?_ _ (inIm j Y)
    rintro _ ⟨Z,⟨e⟩⟩ g
    rw [← cancel_epi e.hom, comp_zero]
    exact k _ _

private lemma isSum_map_left {F : C ⥤ D} (a : F.IsLeftAdjoint)
    {X : ℕ → C} {S : C} {i : ∀ n, X n ⟶ S}
    (b : ∀ Y, Bijective (fun g : S ⟶ Y => fun n => i n ≫ g))
    (Y) :
    Bijective (fun g : F.obj S ⟶ Y =>
      fun n => F.map (i n) ≫ g) := by
  obtain ⟨G,⟨adj⟩⟩ := a.exists_rightAdjoint
  let e Z := (adj.homEquiv Z Y)
  rw [← (Equiv.piCongrRight (fun n => e (X n))).bijective.of_comp_iff']
  have c := (b (G.obj Y)).comp (e S).bijective
  convert c using 1
  ext g n
  exact adj.homEquiv_naturality_left _ _

private lemma isProd_map_right {F : C ⥤ D} (a : F.IsRightAdjoint)
    {X : ℕ → C} {S : C} {i : ∀ n, S ⟶ X n}
    (b : ∀ Y, Bijective (fun g : Y ⟶ S => fun n => g ≫ i n))
    (Y) :
    Bijective (fun g : Y ⟶ F.obj S =>
      fun n => g ≫ F.map (i n)) := by
  obtain ⟨G,⟨adj⟩⟩ := a.exists_leftAdjoint
  let e Z := (adj.homEquiv Y Z).symm
  rw [← (Equiv.piCongrRight (fun n => e (X n))).bijective.of_comp_iff']
  have c := (b (G.obj Y)).comp (e S).bijective
  convert c using 1
  ext g n
  exact adj.homEquiv_naturality_right_symm _ _

lemma Tel.map {X : ℕ → C} {f : ∀ n, X n ⟶ X (n+1)} {T : C}
    (h : Tel f T) {F : C ⥤ D} (a : F.IsLeftAdjoint) (ex : Exact F) :
    Tel (X := fun n => F.obj (X n)) (fun n => F.map (f n)) (F.obj T) := by
  obtain ⟨_,_,_,_,b,w,t⟩ := h
  have := ex.additive
  exact ⟨_,_,_,_,isSum_map_left a b,
    fun n => by rw [← F.map_comp, w, F.map_sub, F.map_comp], ex t⟩

lemma Let.map {X : ℕ → C} {f : ∀ n, X (n+1) ⟶ X n} {T : C}
    (h : Let f T) {F : C ⥤ D} (a : F.IsRightAdjoint) (ex : Exact F) :
    Let (X := fun n => F.obj (X n)) (fun n => F.map (f n)) (F.obj T) := by
  obtain ⟨_,_,_,_,b,w,t⟩ := h
  have := ex.additive
  exact ⟨_,_,_,_,isProd_map_right a b,
    fun n => by rw [← F.map_comp, w, F.map_sub, F.map_comp], ex t⟩

private lemma toIsSum {X : ℕ → C} {S : C} {i : ∀ n, X n ⟶ S}
    (b : ∀ Y, Bijective (fun g : S ⟶ Y => fun n => i n ≫ g)) : IsSum i where
  desc φ := (b _).surjective φ |>.imp (fun _ h => congrFun h)
  ext h := (b _).injective (funext h)

lemma natSumOver [HasCoproducts.{0} C] {F : C ⥤ D} (a : F.IsLeftAdjoint) (ex : Exact F) :
    NatSumOver F where
  sub _ _ := by have := ex.additive; exact F.map_sub
  sum X := by
    obtain ⟨_,_,_,_,_,b,-⟩ := existsTel X (fun _ => 0)
    exact ⟨_,_,toIsSum b, toIsSum (isSum_map_left a b)⟩

end OAI.NumberTheory.Langlands.Probe

/-!
# Strings of positive pencil changes with large coefficients

We embed our coefficients into larger coefficients supporting Kan extensions.
For arbitrary composites of kernels (left extension along one pencil,
restriction along a linked pencil), we track propagation of a high-ness
condition pointwise across open patches. High-ness is tested against small
low objects.
-/

namespace OAI.NumberTheory.Langlands.Probe.Pencil

open _root_.CategoryTheory Limits Filter Topology DG

set_option backward.isDefEq.lazyProjDelta false

variable {A T : DGCat.{0}} [Stable A]
  {B : DGCat.{1}} [Stable B] {i : Strict A B} {P : Price A.triCat}
  {ι κ : Type} {d : ι → ℕ} {e : κ → ℕ}
  {α : Pencil d T} {β : Pencil e T}

/-- Coefficient embedding conditions. -/
structure Quiverful (i : Strict A B) extends Thickened B where
  ff : i.QFF
  detects (X) : (∀ Y, ∀ f : i.obj Y ⟶ X, f = 0) → IsZero X

def Up (i : Strict A B) (P : Price A.triCat) (p : ℝ) (X : B.Obj) : Prop :=
  ∀ Y : A.Obj, P.Low p Y → ∀ f : X ⟶ i.obj Y, f = 0

variable {p : ℝ}

lemma Up.susp {X X' : B.Obj} (h : Up i P p X) (s : B.triCat.susp X X') :
    Up i P p X' := by
  intro Y hY
  obtain ⟨Y',t⟩ := A.triCat.exists_loop Y
  refine (s.hom_zero (t.map i.exact)).mpr (h Y' ?_)
  exact (P.low_susp t).mp (P.low_mono hY (by linarith))

lemma Up.shift {X : B.Obj} (h : Up i P p X) {n : ℤ} (hn : 0 ≤ n) :
    Up i P p (B.triCat.shift X n) := by
  induction n, hn using Int.leInduction with
  | base => simpa
  | succ n _ ih => exact ih.susp (B.triCat.susp_shift _ _)

def Down (i : Strict A B) (P : Price A.triCat) (p : ℝ) (Y : B.Obj) : Prop :=
  ∀ X, Up i P p X → ∀ f : X ⟶ Y, f = 0

omit [Stable B] in
lemma down {Y : A.Obj} (h : P.Low p Y) : Down i P p (i.obj Y) :=
  fun _ g => g _ h

omit [Stable B] in
lemma Down.iso {Y Y' : B.Obj} (h : Down i P p Y) (e : Y ≅ Y') :
    Down i P p Y' := by
  intro X g f
  rw [← cancel_mono e.inv, zero_comp]
  exact h _ g _

lemma Down.susp {Y Y' : B.Obj} (h : Down i P p Y) (s : B.triCat.susp Y' Y) :
    Down i P p Y' := by
  intro X g
  obtain ⟨_,t⟩ := B.triCat.exists_susp X
  exact (t.hom_zero s).mp (h _ (g.susp t))

lemma Down.shift {Y : B.Obj} (h : Down i P p Y) {n : ℤ} (hn : n ≤ 0) :
    Down i P p (B.triCat.shift Y n) := by
  induction n, hn using Int.leInductionDown with
  | base => simpa
  | pred n _ ih => exact ih.susp (B.triCat.susp_shift' _ _)

omit [Stable B] in
lemma Down.product {γ : Type} (Y : γ → B.Obj) [HasProduct Y]
    (h : ∀ j, Down i P p (Y j)) : Down i P p (∏ᶜ Y) := by
  intro X g f
  refine Pi.hom_ext _ _ fun j => ?_
  exact (h j _ g _).trans (by rw [zero_comp])

open SubLine (Patch)

lemma patch_between (x y : ι → ℝ) (h : ∀ j, x j < y j) :
    ∃ s, Patch s ∧ s ⊆ real ⁻¹' Set.Icc x y := by
  choose a l r using fun j => exists_rat_btwn (h j)
  choose b t u using fun j => exists_rat_btwn (r j)
  refine ⟨_, Patch.of_Icc a b (fun j => by exact_mod_cast t j), ?_⟩
  rintro c ⟨d,e⟩
  exact ⟨fun j => (l j).le.trans (Rat.cast_le.mpr (d j)),
    fun j => (Rat.cast_le.mpr (e j)).trans (u j).le⟩

lemma patch_right [Fintype ι] {x : ι → ℝ} {U} (h : U ∈ 𝓝 x) :
    ∃ y s, Patch s ∧ s ⊆ real ⁻¹' U ∧ (∀ j, x j < y j) ∧ ∀ a ∈ s, y ≤ real a := by
  obtain ⟨ε,r,sub⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨s,p,k⟩ := patch_between (fun j => x j + ε/3) (fun j => x j + ε/2) (by intro; linarith)
  refine ⟨_,s,p,fun a ha => sub ((dist_pi_lt_iff r).mpr ?_), ?_, fun _ ha => (k ha).1⟩
  · intro j
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [(k ha).1 j, (k ha).2 j]
  · intro; linarith

lemma patch_left [Fintype ι] {x : ι → ℝ} {U} (h : U ∈ 𝓝 x) :
    ∃ y s, Patch s ∧ s ⊆ real ⁻¹' U ∧ (∀ j, y j < x j) ∧ ∀ a ∈ s, real a ≤ y := by
  obtain ⟨ε,r,sub⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨s,p,k⟩ := patch_between (fun j => x j - ε/2) (fun j => x j - ε/3) (by intro; linarith)
  refine ⟨_,s,p,fun a ha => sub ((dist_pi_lt_iff r).mpr ?_), ?_, fun _ ha => (k ha).2⟩
  · intro j
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [(k ha).1 j, (k ha).2 j]
  · intro; linarith

def Upper (i : Strict A B) (P : Price A.triCat) (p : ℝ)
    (s : Set (ι → ℚ)) (X : (cat ℚ d B).Obj) : Prop :=
  ∀ x ∈ s, Up i P p (X.ob (corner d x))

omit [Stable B] in
lemma Upper.mono {s t : Set (ι → ℚ)} {X : (cat ℚ d B).Obj}
    (h : Upper i P p t X) (k : s ⊆ t) : Upper i P p s X :=
  fun _ a => h _ (k a)

lemma Upper.orth [SubLine.PatchAPI.{1}] [Finite ι] {s} (hs : Patch s)
    {X Y : (cat ℚ d B).Obj} (hx : Upper i P p s X)
    (hy : ∀ y ∈ s, Down i P p (Y.ob (corner d y))) (f : X ⟶ Y) : f = 0 := by
  apply hs.ext
  · intro x a y b n hn
    constructor
    intro r t
    apply (DGCat.Shift.targetTri ..).injective
    have h := (hy _ b).shift hn.le _ (hx _ a)
    exact (h _).trans (h _).symm
  · intro x a
    have h := hy _ a _ (hx _ a)
    exact (h _).trans (h _).symm

/-- Propagation across patches around spots x and y. -/
def Transmit (i : Strict A B) (P : Price A.triCat)
    (K : (cat ℚ d B).Obj ⥤ (cat ℚ e B).Obj)
    (x : ι → ℝ) (y : κ → ℝ) : Prop :=
  ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∀ s, Patch s → s ⊆ real ⁻¹' U → ∀ p X,
    Upper i P p s X → Upper i P p (real ⁻¹' V) (K.obj X)

/-- Route followed on a string of kernels. -/
structure Route (i : Strict A B) (P : Price A.triCat)
    (K : (cat ℚ d B).Obj ⥤ (cat ℚ e B).Obj)
    (z : ι → ℂ) (w : κ → ℂ) : Prop where
  exact : TriCat.Exact (C := (cat ℚ d B).triCat) (D := (cat ℚ e B).triCat) K
  adj : K.IsLeftAdjoint
  lift {D : DGCat.{0}} (F : Enh D (cat ℚ d B)) :
    ∃ H : Enh D (cat ℚ e B), H.h = F.h ⋙ K
  link : ∃ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ t in cocountable, Transmit i P K (spot z (t+s)) (spot w t)

variable {ν : Type} {g : ν → ℕ} {K : (cat ℚ d B).Obj ⥤ (cat ℚ e B).Obj}
  {J : (cat ℚ e B).Obj ⥤ (cat ℚ g B).Obj}
  {z : ι → ℂ} {w : κ → ℂ} {v : ν → ℂ}

omit [Stable B] in
lemma Transmit.comp [Fintype κ] {x y a}
    (h : Transmit i P K x y) (k : Transmit i P J y a) :
    Transmit i P (K ⋙ J) x a := by
  obtain ⟨_,hU,_,hV,f⟩ := h
  obtain ⟨_,hR,_,hS,q⟩ := k
  obtain ⟨_,_,b,l,-⟩ := patch_right (inter_mem hV hR)
  exact ⟨_,hU,_,hS,fun s r t p X hx =>
    q _ b (fun _ m => (l m).2) p _ ((f s r t p X hx).mono fun _ m => (l m).1)⟩

lemma Route.comp [Fintype κ] (h : Route i P K z w) (k : Route i P J w v) :
    Route i P (K ⋙ J) z v where
  exact := h.exact.comp k.exact
  adj := by have := h.adj; have := k.adj; infer_instance
  lift F := by
    obtain ⟨G,q⟩ := h.lift F
    rw [← Functor.assoc, ← q]
    exact k.lift G
  link := by
    intro ban
    obtain ⟨s,hs,op,h0⟩ := mem_nhds_iff.mp ban
    obtain ⟨r,k1,kr⟩ := (k.link.and_eventually (op.mem_nhds h0)).exists
    have tc : Tendsto (fun t => r+t) (𝓝 0) (𝓝 r) := by
      simpa using tendsto_const_nhds (x := r) |>.add (tendsto_id (x := 𝓝 0))
    obtain ⟨u,h1,q⟩ := (h.link.and_eventually (tc (op.mem_nhds kr))).exists
    apply hs q
    have add : Tendsto (fun t => t+r) cocountable cocountable := by
      intro s hs
      rw [mem_map, mem_cocountable, ← Set.preimage_compl]
      exact (mem_cocountable.mp hs).preimage (add_left_injective r)
    filter_upwards [add.eventually h1,k1] with t ht kt
    simpa only [add_assoc] using ht.comp kt

variable {L : (cat ℚ d B).Obj ⥤ (T ⇉ B).Obj}

private lemma transmit_kernel [SubLine.PatchAPI.{1}] [Finite ι] {x y}
    (q : Thickened B) (h : LinkAt α x β y) (a : L ⊣ (α.restrict B).h) :
    Transmit i P (L ⋙ (β.restrict B).h) x y := by
  obtain ⟨_,hU,_,hV,l⟩ := h
  refine ⟨_,hU,_,hV,?_⟩
  intro s b k p X hx y hy Y hY
  obtain ⟨R,⟨a'⟩⟩ := (q.vertR (K := T.bar) (beam β y)).exists_rightAdjoint
  have ort : ∀ u ∈ s,
      Down i P p ((R.obj (i.obj Y)).ob (beam α u)) := by
    intro u hu
    have := q.products
    obtain ⟨I,n,non,⟨e⟩⟩ := q.right_value _ a' (i.obj Y) (beam α u)
    refine .iso (.product _ fun j => ?_) e.symm
    exact (down hY).shift (not_lt.mp fun hn => non j (l u (k hu) y hy _ hn))
  have van : ∀ f : X ⟶ (α.restrict B).h.obj (R.obj (i.obj Y)), f = 0 :=
    hx.orth b ort
  intro f
  apply (a'.homEquiv (L.obj X) (i.obj Y)).injective
  apply (a.homEquiv X (R.obj (i.obj Y))).injective
  exact (van _).trans (van _).symm

lemma route_kernel [SubLine.PatchAPI.{1}] [Finite ι] (q : Thickened B)
    (a : L ⊣ (α.restrict B).h) (h : Linked α z β w) :
    Route i P (L ⋙ (β.restrict B).h) z w where
  exact := ((α.restrict B).exact_left a).comp (β.restrict B).exact
  adj := by
    have := a.isLeftAdjoint
    have : (β.restrict B).h.IsLeftAdjoint := q.pullR _
    infer_instance
  lift {D} F := by
    obtain ⟨G,_,k,-⟩ := (α.restrict B).lift_left a F
    refine ⟨((β.restrict B).post D.bar).obj G, ?_⟩
    rw [← Functor.assoc, ← k]
    exact Functor.hext (fun _ => rfl) (fun _ _ f => heq_of_eq ((β.restrict B).post_h_map G f))
  link := h.mono fun _ hs => hs.mono fun _ ht => transmit_kernel q ht a

end OAI.NumberTheory.Langlands.Probe.Pencil
