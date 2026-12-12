module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.TailTri
public import OAI.NumberTheory.Transcendence.MixedTate.MT.Post
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-! # Formal stabilization and the mixed t-structure

Take an effective triangulated category C with objects Tₙ and
twist functor F carrying Tₙ to Tₙ₊₁. Pass to the stable category,
i.e. formally invert F, giving Tₙ for n ∈ ℤ.

* `OneRange` passes from effective to stable. Thus, under the
  concentration hypothesis, we have the mixed t-structure on
  the stable triangulated hull, with heart the extension closure
  of stable Tates (`Heart`), and likewise effectively.
* An object is in that heart iff represented, after clearing
  denominators, in the effective heart.
* If we have fully faithful realizations on the effective
  heart compatible with F-successor, they assemble to a fully
  faithful realization on the stable heart. Thus to identify
  the stable heart we only need effectively presented data;
  see `Window` and `realize`.

This uses `Tail` for formal stabilization (colimit over
iterations of F).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open CategoryTheory Category Limits Preadditive ZeroObject Triangulated Pretriangulated Filter

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

section

variable {I : Type*}

/-- The heart as a property. -/
def Env (T : I → C) : ObjectProperty C := Heart T

abbrev ECat (T : I → C) := (Env T).FullSubcategory

variable {T : I → C}

instance : (Env T).IsClosedUnderIsomorphisms := ⟨fun e h => Filt.iso h e⟩

theorem env_hull : Env T ≤ Hull T := fun _ x => (stone_zero.mpr x).hull

variable [IsTriangulated C]

@[implicit_reducible]
def OneRange.hasHeart (s : OneRange T) : s.mixed.Heart (ECat T) where
  ι := ObjectProperty.ιOfLE env_hull
  additive_ι := ⟨by intros; rfl⟩
  essImage_eq_heart := by
    ext X
    rw [s.mixed_heart]
    constructor
    · rintro ⟨Y, ⟨e⟩⟩
      exact Filt.iso Y.property ((Hull T).ι.mapIso e)
    · intro h
      exact ⟨⟨X.obj, h⟩, ⟨Iso.refl _⟩⟩

theorem OneRange.envAbelian (s : OneRange T) : Nonempty (Abelian (ECat T)) := by
  have e : Env T = Stone T 0 := by ext; exact stone_zero.symm
  unfold ECat
  rw [e]
  exact ⟨s.abelian 0⟩

end

/-- The structure in C needed to express the inversion of a twist:
Tate objects T and an endofunctor F incrementing the index.
Used below with triangulated F. -/
def Step (F : C ⥤ C) (T : ℕ → C) : Prop :=
  ∀ n, Nonempty (F.obj (T n) ≅ T (n+1))

/-- The stable objects T(z). -/
def Stable (F : C ⥤ C) (T : ℕ → C) (z : ℤ) : Tail F :=
  (Tail.inc F (-z).toNat).obj (T z.toNat)

namespace Step

variable {T : ℕ → C} {F : C ⥤ C}

open Tail

section
omit [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

theorem stage (s : Step F T) (z : ℤ) (m : ℕ) (h : 0 ≤ z + m) :
    Live (Stable F T z) m ∧ Nonempty ((Stable F T z).val m ≅ T (z+m).toNat) := by
  have l : (-z).toNat ≤ m := by omega
  induction m, l using Nat.le_induction with
  | base =>
    rw [show (z+(-z).toNat).toNat = z.toNat by omega]
    exact ⟨live_inc F _ _, ⟨atInc ..⟩⟩
  | succ m l ih =>
    obtain ⟨u, ⟨e⟩⟩ := ih (by omega)
    have := u m le_rfl
    rw [show (z+m.succ).toNat = (z+m).toNat + 1 by omega]
    exact ⟨u.inc (Nat.le_succ m), ⟨(asIso ((Stable F T z).go m)).symm ≪≫
      F.mapIso e ≪≫ (s _).some⟩⟩

theorem terms (s : Step F T) (z : ℤ) :
    ∀ᶠ n in atTop, ∃ i, Nonempty (T i ≅ (Stable F T z).val n) := by
  filter_upwards [eventually_ge_atTop (-z).toNat] with n hn
  obtain ⟨e⟩ := (s.stage z n (by omega)).2
  exact ⟨_, ⟨e.symm⟩⟩

theorem symbol (s : Step F T) (i n : ℕ) :
    Nonempty (Stable F T (i-n) ≅ (inc F n).obj (T i)) := by
  obtain ⟨u, h⟩ := s.stage (i-n) n (by omega)
  rw [show ((i : ℤ)-n+n).toNat = i by omega] at h
  exact ⟨(live_iso u).some.symm ≪≫ (inc F n).mapIso h.some⟩

end

variable [F.CommShift ℤ] [F.IsTriangulated]

theorem range (s : Step F T) (h : OneRange T) : OneRange (Stable F T) where
  simple i j f := by
    obtain ⟨n, r, ⟨a, ⟨x⟩⟩, b, ⟨y⟩⟩ := ((rep f).and ((s.terms i).and (s.terms j))).exists
    rcases h.simple a b (x.hom ≫ atN f n ≫ y.inv) with z | m
    · exact .inl (r.eq (.zero r.src r.tgt) (by simpa using z))
    · have := IsIso.of_isIso_comp_left x.hom (atN f n ≫ y.inv)
      have := IsIso.of_isIso_comp_right (atN f n) y.inv
      obtain ⟨e, t, _⟩ := iso r.src r.tgt (asIso (atN f n))
      right
      rw [r.eq t rfl]
      exact e.isIso_hom
  vanish i j k l m f := by
    obtain ⟨n, r, ⟨a, ⟨x⟩⟩, b, ⟨y⟩⟩ := ((rep f).and ((s.terms i).and (s.terms j))).exists
    let t : (T b)⟦k⟧ ≅ ((Stable F T j)⟦k⟧).val n := (shiftFunctor C k).mapIso y
    exact r.eq (.zero r.src r.tgt) (by
      simpa using h.vanish a b k l m (x.hom ≫ atN f n ≫ t.inv))

theorem slice_inc (s : Step F T) {x} {P : ℤ → Prop} (p : Slice T P x) (n : ℕ) :
    Slice (Stable F T) P ((inc F n).obj x) :=
  Filt.map p (triangulated_pairs _) fun i t =>
    Slice.iso (Slice.line _ P ((i.1:ℤ)-n) t)
      ((shiftFunctor _ i.2).mapIso (s.symbol _ _).some ≪≫ ((inc F n).commShiftIso i.2).symm.app (T i.1))

theorem slice (s : Step F T) (X : Tail F) (P : ℤ → Prop) :
    Slice (Stable F T) P X ↔ ∀ᶠ n in atTop, Slice T P (X.val n) := by
  constructor
  · intro h
    induction h with
    | zero z => exact (zero_iff.mp z).mono fun _ => Slice.zero
    | line i t =>
      filter_upwards [s.terms i.1] with n hn
      obtain ⟨a, ⟨e⟩⟩ := hn
      exact Slice.iso (Slice.line T P a t) ((shiftFunctor C i.2).mapIso e)
    | ext r _ _ a b =>
      obtain ⟨_, _, _, d⟩ := r
      filter_upwards [(dist_iff _).mp d, a, b] with n u using Slice.ext ⟨_, _, _, u⟩
  · intro h
    obtain ⟨n, v, x⟩ := ((live X).and h).exists
    exact Slice.iso (s.slice_inc x n) (live_iso v).some

theorem env (s : Step F T) (X : Tail F) :
    Env (Stable F T) X ↔ ∀ᶠ n in atTop, Env T (X.val n) :=
  stone_zero.symm.trans ((s.slice X _).trans (eventually_congr
    (Eventually.of_forall fun _ => stone_zero)))

theorem env_step (s : Step F T) {x} (p : Env T x) : Env T (F.obj x) :=
  Filt.map p (triangulated_pairs _) fun i _ =>
    Filt.iso (Filt.line (i+1) trivial) (s i).some.symm

theorem env_inc (s : Step F T) {x} (p : Env T x) (n : ℕ) :
    Env (Stable F T) ((inc F n).obj x) :=
  stone_zero.mp (s.slice_inc (stone_zero.mpr p) n)

end Step

variable {T : ℕ → C} {F : C ⥤ C} [F.CommShift ℤ] [F.IsTriangulated]

abbrev SCat (F : C ⥤ C) [F.CommShift ℤ] [F.IsTriangulated] (T : ℕ → C) :=
  ECat (Stable F T)

open Tail

def Step.advance (s : Step F T) : ECat T ⥤ ECat T :=
  (Env T).lift ((Env T).ι ⋙ F) fun x => s.env_step x.property

def Step.includeAt (s : Step F T) (n : ℕ) : ECat T ⥤ SCat F T :=
  (Env (Stable F T)).lift ((Env T).ι ⋙ inc F n) fun x => s.env_inc x.property n

/-- Ready means the denominator n suffices in the effective heart. -/
def Ready (X : SCat F T) (n : ℕ) := Live X.obj n ∧ Env T (X.obj.val n)

variable (s : Step F T) {X Y : SCat F T} {n : ℕ}

def Ready.term (h : Ready X n) : ECat T := ⟨_, h.2⟩

theorem Step.ready (s : Step F T) (X : SCat F T) : ∀ᶠ n in atTop, Ready X n :=
  (live X.obj).and ((s.env X.obj).mp X.property)

theorem Ready.mono (h : Ready X n) (s : Step F T) {m : ℕ} (l : n ≤ m) : Ready X m :=
  ⟨h.1.inc l, h.1.prop (Env T) (fun e p => Filt.iso p e) (fun _ => s.env_step) h.2 m l⟩

theorem Ready.next (h : Ready X n) (s : Step F T) : Ready X (n+1) :=
  h.mono s (Nat.le_succ n)

def Ready.go (h : Ready X n) : s.advance.obj h.term ≅ (h.next s).term :=
  have := h.1 n le_rfl
  let e := asIso (X.obj.go n)
  (Env T).isoMk e

variable {D : Type*} [Category* D]

/-- Realization data on the effective hearts (one copy for each
denominator), with a natural transition isomorphism. -/
structure Levels (s : Step F T) (D : Type*) [Category* D] where
  layer (n : ℕ) : ECat T ⥤ D
  next (n : ℕ) : layer n ≅ s.advance ⋙ layer (n+1)

variable {s} (L : Levels s D)

def Levels.go (h : Ready X n) : (L.layer n).obj h.term ≅ (L.layer (n+1)).obj (h.next s).term :=
  (L.next n).app h.term ≪≫ (L.layer (n+1)).mapIso (h.go s)

/-- A realization R of the stable heart agreeing level-by-level
with L. [More precisely: the data of the agreement.] -/
structure Window (R : SCat F T ⥤ D) where
  view {X : SCat F T} {n : ℕ} (h : Ready X n) : R.obj X ≅ (L.layer n).obj h.term
  go {X : SCat F T} {n : ℕ} (h : Ready X n) : view (h.next s) = view h ≪≫ L.go h
  read {X Y : SCat F T} {n : ℕ} (hx : Ready X n) (hy : Ready Y n)
    (f : X ⟶ Y) (u : hx.term ⟶ hy.term) :
    Rep (n := n) f.hom u.hom → R.map f ≫ (view hy).hom = (view hx).hom ≫ (L.layer n).map u

namespace Window

variable {L} {R : SCat F T ⥤ D} (B : Window L R)

theorem readyInclude (s : Step F T) (n : ℕ) (x : ECat T) : Ready ((s.includeAt n).obj x) n :=
  ⟨live_inc F n _, Filt.iso x.property (atInc F n _).symm⟩

def through (s : Step F T) (n : ℕ) (x : ECat T) : (readyInclude s n x).term ≅ x :=
  (Env T).isoMk (atInc F n _)

def part (n : ℕ) (x : ECat T) :
    R.obj ((s.includeAt n).obj x) ≅ (L.layer n).obj x :=
  B.view _ ≪≫ (L.layer n).mapIso (through s n x)

set_option backward.isDefEq.respectTransparency false in
/-- In particular, level realizations are restrictions of R. -/
def restrict (n : ℕ) : s.includeAt n ⋙ R ≅ L.layer n :=
  NatIso.ofComponents (B.part n) fun {x y} u => by
    let v := (through s n x).hom ≫ u ≫ (through s n y).inv
    have p := B.read _ _ ((s.includeAt n).map u) v (rep_inc F n u.hom)
    dsimp [part, Iso.trans, Functor.mapIso]
    rw [← assoc, p, assoc, ← (L.layer n).map_comp]
    unfold v
    rw [assoc, assoc u, Iso.inv_hom_id, comp_id, (L.layer n).map_comp, assoc]

include B

theorem full [∀ n, (L.layer n).Full] : R.Full where
  map_surjective {X Y} g := by
    obtain ⟨n, x, y⟩ := ((s.ready X).and (s.ready Y)).exists
    obtain ⟨u, e⟩ := (L.layer n).map_surjective ((B.view x).inv ≫ g ≫ (B.view y).hom)
    obtain ⟨f, r⟩ := lift x.1 y.1 u.hom
    refine ⟨⟨f⟩, ?_⟩
    rw [← cancel_mono (B.view y).hom, B.read x y _ u r, e, Iso.hom_inv_id_assoc]

theorem faithful [∀ n, (L.layer n).Faithful] : R.Faithful where
  map_injective {X Y f g} e := by
    obtain ⟨n, x, y, r, t⟩ := ((s.ready X).and ((s.ready Y).and ((rep f.hom).and (rep g.hom)))).exists
    let u : x.term ⟶ y.term := ⟨atN f.hom n⟩
    let v : x.term ⟶ y.term := ⟨atN g.hom n⟩
    have h : u = v := (L.layer n).map_injective (by
      rw [← cancel_epi (B.view x).hom, ← B.read x y f u r, ← B.read x y g v t, e])
    exact (Env (Stable F T)).ι.map_injective (r.eq t (congrArg (Env T).ι.map h))

theorem dense (surj : ∀ d, ∃ n, (L.layer n).essImage d) : R.EssSurj where
  mem_essImage d := by
    obtain ⟨n, x, ⟨e⟩⟩ := surj d
    exact ⟨_, ⟨B.part n x ≪≫ e⟩⟩

end Window

namespace Levels

private theorem chart (X : SCat F T) :
    ∃ (o : D) (z : ∀ n (h : Ready X n), o ≅ (L.layer n).obj h.term),
      ∀ n h, z (n+1) (Ready.next h s) = z n h ≪≫ L.go h := by
  classical
  have w := (s.ready X).exists
  let m := Nat.find w
  have r : Ready X m := Nat.find_spec w
  have b n (h : Ready X n) : m ≤ n := Nat.find_min' w h
  let Z := (L.layer m).obj r.term
  let P n (e : m ≤ n) := Z ≅ (L.layer n).obj (r.mono s e).term
  let step ⦃n⦄ (e : m ≤ n) (h : P n e) : P (n+1) (e.trans (Nat.le_succ _)) :=
    h ≪≫ L.go (r.mono s e)
  let z {n} (e : m ≤ n) := Nat.leRec (motive := P) (Iso.refl Z) step e
  exact ⟨Z, fun n h => z (b n h), fun n h => Nat.leRec_succ (motive := P) _ step (b n h)⟩

variable (o : SCat F T → D)
  (z : ∀ (X : SCat F T) (n) (h : Ready X n), o X ≅ (L.layer n).obj h.term)
  (law : ∀ X n h, z X (n+1) (Ready.next h s) = z X n h ≪≫ L.go h)

/-- Single-level compatibility with a candidate image map g. -/
private def Fits (g : o X ⟶ o Y) (x : Ready X n) (y : Ready Y n)
    (u : X.obj.val n ⟶ Y.obj.val n) :=
  g ≫ (z Y n y).hom = (z X n x).hom ≫ (L.layer n).map (⟨u⟩ : x.term ⟶ y.term)

set_option backward.isDefEq.respectTransparency false in
private theorem go_comm (x : Ready X n) (y : Ready Y n)
    (u : x.term ⟶ y.term) (v : (x.next s).term ⟶ (y.next s).term)
    (h : F.map u.hom ≫ Y.obj.go n = X.obj.go n ≫ v.hom) :
    (L.layer n).map u ≫ (L.go y).hom = (L.go x).hom ≫ (L.layer (n+1)).map v := by
  have e : s.advance.map u ≫ (y.go s).hom = (x.go s).hom ≫ v :=
    (Env T).ι.map_injective h
  dsimp [go, Iso.trans, Iso.app, Functor.mapIso]
  rw [(L.next n).hom.naturality_assoc, Functor.comp_map, ← Functor.map_comp, e,
    Functor.map_comp, assoc]

include law

private theorem fits_next (g : o X ⟶ o Y) (x : Ready X n) (y : Ready Y n)
    (a : Family X.obj Y.obj) (h : Along a n)
    (u : Fits L o z g x y (a n)) :
    Fits L o z g (x.next s) (y.next s) (a (n+1)) := by
  rw [Fits, law _ _ y, law _ _ x, Iso.trans_hom, Iso.trans_hom, ← assoc, u, assoc, assoc,
    go_comm L x y _ ⟨a (n+1)⟩ h]

private theorem fits_later (f : X ⟶ Y) (g : o X ⟶ o Y)
    (x : Ready X n) (y : Ready Y n) (u : X.obj.val n ⟶ Y.obj.val n)
    (r : Rep f.hom u) (h : Fits L o z g x y u) :
    ∀ᶠ i in atTop, ∃ (x' : Ready X i) (y' : Ready Y i), Fits L o z g x' y' (atN f.hom i) := by
  obtain ⟨a, p, t, rfl⟩ := r.extend
  have k m (e : n ≤ m) : Fits L o z g (x.mono s e) (y.mono s e) (a m) := by
    induction m, e using Nat.le_induction with
    | base => exact h
    | succ m e ih => exact fits_next L o z law _ _ _ _ (p _ e) ih
  filter_upwards [eventually_ge_atTop n, t] with m e hm
  exact ⟨_, _, hm.symm ▸ (k m e)⟩

omit law in
private theorem form (x : Ready X n) (y : Ready Y n) (u : X.obj.val n ⟶ Y.obj.val n) :
    ∃ g, Fits L o z g x y u :=
  ⟨(z _ _ x).hom ≫ (L.layer n).map (⟨u⟩ : x.term ⟶ y.term) ≫ (z _ _ y).inv, by rw [Fits, assoc, assoc, Iso.inv_hom_id, comp_id]⟩

private theorem form_all (f : X ⟶ Y) :
    ∃ g, ∀ m (x : Ready X m) (y : Ready Y m) (u : x.term ⟶ y.term),
      Rep (n := m) f.hom u.hom →
      g ≫ (z Y m y).hom = (z X m x).hom ≫ (L.layer m).map u := by
  obtain ⟨n, x, y, r⟩ := ((s.ready X).and ((s.ready Y).and (rep f.hom))).exists
  obtain ⟨g, h⟩ := form L o z x y (atN f.hom n)
  refine ⟨g, fun m x' y' u r' => ?_⟩
  obtain ⟨g', h'⟩ := form L o z x' y' u.hom
  obtain ⟨i, ⟨_, y'', hi⟩, _, _, hi'⟩ := ((fits_later L o z law f _ _ _ _ r h).and
    (fits_later L o z law f _ _ _ _ r' h')).exists
  have : g = g' := (cancel_mono (z Y i y'').hom).mp (hi.trans hi'.symm)
  rw [this]; exact h'

end Levels

/-- Level realizations assemble. -/
theorem realize : ∃ R, Nonempty (Window L R) := by
  choose o z law using Levels.chart L
  choose g spec using fun X Y (f : X ⟶ Y) => Levels.form_all L o z law f
  let R : SCat F T ⥤ D :=
    { obj := o
      map := g _ _
      map_id X := by
        obtain ⟨m, x⟩ := (s.ready X).exists
        rw [← cancel_mono (z X m x).hom, spec _ _ (𝟙 X) m x x (𝟙 _) (.id x.1),
          (L.layer m).map_id, comp_id, id_comp]
      map_comp {X Y Z} p q := by
        obtain ⟨m, x, y, t, r, u⟩ := ((s.ready X).and ((s.ready Y).and ((s.ready Z).and
          ((rep p.hom).and (rep q.hom))))).exists
        let a : x.term ⟶ y.term := ⟨atN p.hom m⟩
        let b : y.term ⟶ t.term := ⟨atN q.hom m⟩
        rw [← cancel_mono (z Z m t).hom,
          spec _ _ (p ≫ q) m x t (a ≫ b) (r.comp u), assoc, spec _ _ q m y t b u,
          ← assoc (g _ _ p), spec _ _ p m x y a r, Functor.map_comp, assoc] }
  exact ⟨R, ⟨⟨z _ _, law _ _, fun {_ _ _} x y f => spec _ _ f _ x y⟩⟩⟩

/-- Fully faithful level realizations, jointly covering the target,
identify it with the heart on stable motives. -/
theorem realize_equivalence [∀ n, (L.layer n).Full] [∀ n, (L.layer n).Faithful]
    (cover : ∀ d, ∃ n, (L.layer n).essImage d) :
    ∃ R : SCat F T ≌ D, Nonempty (Window L R.functor) := by
  obtain ⟨R, ⟨B⟩⟩ := realize L
  have := B.full; have := B.faithful; have := B.dense cover
  have : R.IsEquivalence := {}
  exact ⟨R.asEquivalence, ⟨B⟩⟩

open MonoidalCategory

section

variable [MonoidalCategory C]

def pureObj (T : ℕ → C) (n : ℕ) : ECat T := ⟨T n, Filt.line n trivial⟩

/-- Standard Tate tower. -/
structure TensorTower (T : ℕ → C) : Prop where
  unit : Nonempty (T 0 ≅ 𝟙_ C)
  mul (i j : ℕ) : Nonempty (T i ⊗ T j ≅ T (i+j))

omit [Preadditive C] [HasShift C ℤ]
    [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] in
theorem TensorTower.step (a : TensorTower T) : Step (tensorRight (T 1)) T :=
  fun _ => a.mul _ 1

theorem TensorTower.isMonoidal (a : TensorTower T) (l : ∀ x : C, Pairs (tensorLeft x))
    (r : ∀ x : C, Pairs (tensorRight x)) :
    (Env T).IsMonoidal where
  prop_unit := Filt.iso (Filt.line 0 trivial) a.unit.some
  prop_tensor _ _ x y := Filt.map x (r _) fun i _ =>
    Filt.map (F := tensorLeft (T i)) y (l _) fun j _ => Filt.iso (Filt.line _ trivial) (a.mul i j).some.symm

variable [(Env T).IsMonoidal]

def Step.tensorIso (s : Step F T) (a : tensorRight (T 1) ≅ F) :
    tensorRight (pureObj T 1) ≅ s.advance :=
  NatIso.ofComponents (fun x => (Env T).isoMk (a.app x.obj))
    fun f => (Env T).ι.map_injective (a.hom.naturality f.hom)

end

variable [MonoidalCategory D]

/-- Denominators in a tensor category: negative powers of U. -/
structure Denoms (U : D) where
  neg (n : ℕ) : D
  unit : neg 0 ≅ 𝟙_ D
  cancel (n : ℕ) : neg n ≅ U ⊗ neg (n+1)

namespace Denoms

variable {U : D} (N : Denoms U)

theorem splits (n : ℕ) : ∃ X, Nonempty (X ⊗ N.neg n ≅ 𝟙_ D) := by
  induction n with
  | zero => exact ⟨_, ⟨(λ_ _) ≪≫ N.unit⟩⟩
  | succ n ih =>
    obtain ⟨X, ⟨e⟩⟩ := ih
    exact ⟨X ⊗ U, ⟨(α_ _ _ _) ≪≫ (tensorLeft X).mapIso (N.cancel n).symm ≪≫ e⟩⟩

def tens {X Y : D} (e : X ≅ Y) : tensorRight X ≅ tensorRight Y :=
  (curriedTensor D).flip.mapIso e

def trivialize {X Y : D} (e : X ⊗ Y ≅ 𝟙_ D) :
    tensorRight X ⋙ tensorRight Y ≅ 𝟭 D :=
  (tensorRightTensor X Y).symm ≪≫ tens e ≪≫ rightUnitorNatIso D

instance [BraidedCategory D] (n : ℕ) : (tensorRight (N.neg n)).IsEquivalence := by
  obtain ⟨X, ⟨e⟩⟩ := N.splits n
  exact .mk' (tensorRight X) (trivialize ((β_ _ _) ≪≫ e)).symm (trivialize e)

end Denoms

variable [MonoidalCategory C] [(Env T).IsMonoidal]

/-- Given an effective tensor realization H into D, and negative powers N
of the Tate line H(1), compute the stable realization by clearing
denominators. -/
def tensorLevels (s : Step F T) (a : tensorRight (T 1) ≅ F)
    (H : ECat T ⥤ D) [H.Monoidal] (N : Denoms (H.obj (pureObj T 1))) :
    Levels s D where
  layer n := H ⋙ tensorRight (N.neg n)
  next n := Functor.isoWhiskerLeft H
      (Denoms.tens (N.cancel n) ≪≫ tensorRightTensor _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.Monoidal.commTensorRight H (pureObj T 1) ≪≫
      Functor.isoWhiskerRight (s.tensorIso a) H) _ ≪≫
    Functor.associator _ _ _

def Window.effective {a : tensorRight (T 1) ≅ F}
    {H : ECat T ⥤ D} [H.Monoidal] {N : Denoms (H.obj (pureObj T 1))}
    {R : SCat F T ⥤ D}
    (B : Window (tensorLevels s a H N) R) : s.includeAt 0 ⋙ R ≅ H :=
  B.restrict 0 ≪≫ Functor.isoWhiskerLeft H
    (Denoms.tens N.unit ≪≫ rightUnitorNatIso D) ≪≫ Functor.rightUnitor H

variable [SymmetricCategory C] [SymmetricCategory D]

/--
The tensor heart, via a model.

We spell out how we specify the actual tensor structure on mixed
motives. We define the triangulated category by formal stabilization
at the level of triangulated categories. We need the induced tensor
on the mixed heart, **not** an ambient stable tensor.

All category identifications are up to equivalence; to give the tensor
structure here we use an equivalent category as a model, and the tensor
structure in that model. (We don't transport a typeclass back through
the equivalence.) By "induced" tensor we use ordinary formal inversion
with denominators:

* On the effective heart we already have the inherited symmetric
  monoidal structure. In the stable model we have a symmetric
  monoidal category, with a strong symmetric monoidal functor H
  from the effective heart.
* The image U of T(1) is tensor invertible, with negative powers N n
  (N 0 unit; N n ≅ U ⊗ N (n+1)).
* And the model identifies with the stable heart as follows. A
  stable object, written as effective x at denominator n, maps to
  H x ⊗ N n. On increasing denominator these identifications agree
  via the canonical iso from monoidality of H and cancellation
  U ⊗ N (n+1) ≅ N n. Germ morphisms represented at a finite level
  between such representatives are acted on by the same prescription,
  i.e. via H(-) ⊗ N n. Precise sense: this extends to an equivalence,
  see `Window` and `tensorLevels`.

This specification is a tensor structure on **precisely** the stable
heart (up to equivalence), implementing the usual symbol and Hom rules
for formal inversion. Even products between symbols at different
denominators are accounted for: tensor the corresponding expressions
in the model, where one has actual symmetric monoidal structure and H
is symmetric monoidal, and U is invertible.

We don't need any additional theorem such as a universal property or
uniqueness up to monoidal equivalence.
-/
def TensorModel (s : Step F T) (a : tensorRight (T 1) ≅ F)
    (H : ECat T ⥤ D) [H.Braided] (N : Denoms (H.obj (pureObj T 1))) : Prop :=
  ∃ R : SCat F T ≌ D, Nonempty (Window (tensorLevels s a H N) R.functor)

/-- Criterion to have a tensor model from a fully faithful effective
tensor realization. -/
theorem tensor_model (s : Step F T) (a : tensorRight (T 1) ≅ F)
    (H : ECat T ⥤ D) [H.Braided] [H.Full] [H.Faithful]
    (N : Denoms (H.obj (pureObj T 1)))
    (dense : ∀ d, ∃ n x, Nonempty (H.obj x ⊗ N.neg n ≅ d)) :
    TensorModel s a H N := by
  have (n : ℕ) : ((tensorLevels s a H N).layer n).Full :=
    inferInstanceAs (H ⋙ tensorRight (N.neg n)).Full
  have (n : ℕ) : ((tensorLevels s a H N).layer n).Faithful :=
    inferInstanceAs (H ⋙ tensorRight (N.neg n)).Faithful
  exact realize_equivalence (tensorLevels s a H N) dense

end OAI.NumberTheory.Transcendence.MixedTate.MT
