module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.Tail
public import Mathlib.CategoryTheory.Triangulated.Functor

/-! # Triangulated formal stabilization

Put a triangulated structure on the category of tails for a triangulated
endofunctor. Distinguished means eventually distinguished on terms;
accordingly, finite axioms such as octahedral transfer pointwise.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open CategoryTheory Category Limits Preadditive ZeroObject Filter

namespace Tail

variable {C : Type*} [Category* C] {F : C ⥤ C} {X Y Z : Tail F}

theorem tr_eq (e : X = Y) : Trace (eqToHom e)
    (fun _ => eqToHom (by rw [e])) := by
  subst e; exact Trace.id X

theorem iso_terms (e : ∀ n, X.val n ≅ Y.val n)
    (h : ∀ m, Along (fun n => (e n).hom) m) :
    ∃ g : X ≅ Y, Trace g.hom (fun n => (e n).hom) ∧ Trace g.inv (fun n => (e n).inv) := by
  have k (m) : Along (fun n => (e n).inv) m := by
    rw [Along, ← cancel_epi (F.map (e m).hom), ← assoc, ← F.map_comp, Iso.hom_inv_id,
      F.map_id, id_comp, ← assoc, h m, assoc, Iso.hom_inv_id, comp_id]
  have a : Trace (X := X) _ _ := at_pack (Y := Y) _ (.of_forall h)
  have b : Trace (X := Y) _ _ := at_pack (Y := X) _ (.of_forall k)
  exact ⟨⟨_, _, (a.comp b).eq (.id X) (fun _ => (e _).hom_inv_id),
    (b.comp a).eq (.id Y) (fun _ => (e _).inv_hom_id)⟩, a, b⟩

theorem iso_at (e : X ≅ Y) : ∀ᶠ n in atTop, IsIso (atN e.hom n) := by
  filter_upwards [((tr e.hom).comp (tr e.inv) |>.eq_iff (.id X)).mp e.hom_inv_id,
    ((tr e.inv).comp (tr e.hom) |>.eq_iff (.id Y)).mp e.inv_hom_id] with n a b
  exact ⟨_, a, b⟩

theorem iso_val (e : X ≅ Y) : ∀ᶠ n in atTop, Nonempty (X.val n ≅ Y.val n) :=
  (iso_at e).mono fun n _ => ⟨asIso (atN e.hom n)⟩

theorem zero_iff [Preadditive C] [F.Additive] :
    IsZero X ↔ ∀ᶠ n in atTop, IsZero (X.val n) := by
  simp only [IsZero.iff_id_eq_zero]
  exact (Trace.id X).eq_iff .zero

theorem at_square {D : Tail F} {p : X ⟶ Y} {q : Y ⟶ D} {r : X ⟶ Z} {s : Z ⟶ D}
    (e : p ≫ q = r ≫ s) :
    ∀ᶠ n in atTop, atN p n ≫ atN q n = atN r n ≫ atN s n :=
  (((tr p).comp (tr q)).eq_iff ((tr r).comp (tr s))).mp e

theorem isIso_at (f : X ⟶ Y) [IsIso f] : ∀ᶠ n in atTop, IsIso (atN f n) := iso_at (asIso f)

variable [HasShift C ℤ] [F.CommShift ℤ]

-- Compositions often connect X⟦i⟧.val n to (X.val n)⟦i⟧ by defeq.
set_option backward.isDefEq.respectTransparency false

def move (X : Tail F) (i : ℤ) : Tail F where
  val n := (X.val n)⟦i⟧
  go n := (F.commShiftIso i).hom.app (X.val n) ≫ (X.go n)⟦i⟧'
  coherent := X.coherent.mono fun n _ =>
    ((F.commShiftIso i).app (X.val n) ≪≫ (shiftFunctor C i).mapIso (asIso (X.go n))).isIso_hom

variable {n : ℕ} {a : Family X Y}

theorem Along.move (h : Along a n) (i : ℤ) :
    Along (X := X.move i) (Y := Y.move i) (fun m => (a m)⟦i⟧') n := by
  dsimp [Along, Tail.move]
  rw [F.commShiftIso_hom_naturality_assoc, assoc, ← Functor.map_comp, h, Functor.map_comp]

def moveMap (f : X ⟶ Y) (i : ℤ) : X.move i ⟶ Y.move i :=
  pack _ ((coherent_at f).mono fun _ h => h.move i)

theorem tr_move {f : X ⟶ Y} (h : Trace f a) (i : ℤ) :
    Trace (moveMap f i) (fun n => (a n)⟦i⟧') := by
  have t : Trace (moveMap f i) (fun n => (atN f n)⟦i⟧') := at_pack ..
  exact (t.and h).mono fun _ ⟨w, e⟩ => w.trans (by beta_reduce; rw [e])

def shiftF (F : C ⥤ C) [F.CommShift ℤ] (i : ℤ) : Tail F ⥤ Tail F where
  obj X := X.move i
  map f := moveMap f i
  map_id X := (tr_move (.id X) i).eq (.id _) fun _ => (shiftFunctor C i).map_id _
  map_comp f g := (tr_move ((tr f).comp (tr g)) i).eq
    ((tr_move (tr f) i).comp (tr_move (tr g) i)) fun _ => (shiftFunctor C i).map_comp ..

theorem tr_move' {f : X ⟶ Y} (h : Trace f a) (i : ℤ) :
    Trace ((shiftF F i).map f) (fun n => (a n)⟦i⟧') := tr_move h i

theorem along_mul (X : Tail F) (i j : ℤ) (n : ℕ) :
    Along (X := (shiftF F (i+j)).obj X)
      (Y := (shiftF F j).obj ((shiftF F i).obj X))
      (fun n => (shiftFunctorAdd C i j).hom.app (X.val n)) n := by
  dsimp [Along, shiftF, move]
  rw [F.commShiftIso_add, Functor.CommShift.isoAdd_hom_app]
  simp only [assoc, Functor.map_comp]
  rw [(shiftFunctorAdd C i j).hom.naturality, Iso.inv_hom_id_app_assoc]
  rfl

theorem along_unit (X : Tail F) (n : ℕ) :
    Along (X := (shiftF F 0).obj X) (Y := X)
      (fun n => (shiftFunctorZero C ℤ).hom.app (X.val n)) n := by
  dsimp [Along, shiftF, move]
  rw [F.commShiftIso_zero, Functor.CommShift.isoZero_hom_app, assoc, assoc,
    (shiftFunctorZero C ℤ).hom.naturality, Iso.inv_hom_id_app_assoc]
  rfl

theorem mulIso (X : Tail F) (i j : ℤ) :
    ∃ e : (shiftF F (i+j)).obj X ≅ (shiftF F j).obj ((shiftF F i).obj X),
      Trace e.hom (fun n => (shiftFunctorAdd C i j).hom.app (X.val n)) := by
  refine (iso_terms (X := (shiftF F (i+j)).obj X)
    (Y := (shiftF F j).obj ((shiftF F i).obj X))
    (fun n => (shiftFunctorAdd C i j).app (X.val n)) ?_).imp (fun _ => And.left)
  exact along_mul X i j

theorem unitIso (X : Tail F) :
    ∃ e : (shiftF F 0).obj X ≅ X,
      Trace e.hom (fun n => (shiftFunctorZero C ℤ).hom.app (X.val n)) ∧
      Trace e.inv (fun n => (shiftFunctorZero C ℤ).inv.app (X.val n)) := by
  apply iso_terms (X := (shiftF F 0).obj X) (Y := X) (fun n => (shiftFunctorZero C ℤ).app (X.val n))
  exact along_unit X

def unit (F : C ⥤ C) [F.CommShift ℤ] : shiftF F 0 ≅ 𝟭 (Tail F) :=
  NatIso.ofComponents (fun X => (unitIso X).choose) (fun {X Y} f =>
    ((tr_move' (tr f) 0).comp (unitIso Y).choose_spec.1).eq
      ((unitIso X).choose_spec.1.comp (tr f))
      fun n => (shiftFunctorZero C ℤ).hom.naturality (atN f n))

def mul (F : C ⥤ C) [F.CommShift ℤ] (i j : ℤ) :
    shiftF F (i+j) ≅ shiftF F i ⋙ shiftF F j :=
  NatIso.ofComponents (fun X => (mulIso X i j).choose) (fun {X Y} f =>
    ((tr_move' (tr f) _).comp (mulIso Y i j).choose_spec).eq
      ((mulIso X i j).choose_spec.comp (tr_move' (tr_move' (tr f) i) j))
      fun n => (shiftFunctorAdd C i j).hom.naturality (atN f n))

theorem tr_mul (X : Tail F) (i j : ℤ) :
    Trace ((mul F i j).hom.app X)
      (fun n => (shiftFunctorAdd C i j).hom.app (X.val n)) :=
  (mulIso X i j).choose_spec

theorem tr_unit (X : Tail F) :
    Trace ((unit F).inv.app X) (fun n => (shiftFunctorZero C ℤ).inv.app (X.val n)) :=
  (unitIso X).choose_spec.2

theorem tr_reidx (X : Tail F) {i j : ℤ} (e : i = j) :
    Trace (eqToHom (congrArg (fun k => (shiftF F k).obj X) e))
      (fun _ => eqToHom (by rw [e])) :=
  tr_eq _

def core (F : C ⥤ C) [F.CommShift ℤ] : ShiftMkCore (Tail F) ℤ where
  F := shiftF F
  zero := unit F
  add := mul F
  assoc_hom_app i j k X := ((tr_mul X _ _).comp (tr_move' (tr_mul X i j) k)).eq
    ((tr_reidx X (add_assoc i j k)).comp ((tr_mul X _ _).comp (tr_mul _ j k))) fun n => by
      have := shiftFunctorAdd_assoc_hom_app i j k (X.val n)
      simp only [shiftFunctorAdd', Iso.trans_hom, eqToIso, NatTrans.comp_app,
        eqToHom_app, assoc] at this
      exact this
  zero_add_hom_app i X := (tr_mul X 0 i).eq
    ((tr_reidx X (zero_add i)).comp (tr_move' (tr_unit X) i))
    fun n => shiftFunctorAdd_zero_add_hom_app i (X.val n)
  add_zero_hom_app i X := (tr_mul X i 0).eq
    ((tr_reidx X (add_zero i)).comp (tr_unit ((shiftF F i).obj X)))
    fun n => shiftFunctorAdd_add_zero_hom_app i (X.val n)

instance : HasShift (Tail F) ℤ := hasShiftMk _ _ (core F)

theorem shift_val (X : Tail F) (i : ℤ) (n : ℕ) :
    (X⟦i⟧).val n = (X.val n)⟦i⟧ := rfl

theorem Trace.shift {f : X ⟶ Y} (h : Trace f a) (i : ℤ) :
    Trace (f⟦i⟧') (fun n => (a n)⟦i⟧') :=
  tr_move h i

theorem Live.shift (x : Live X n) (i : ℤ) : Live (X⟦i⟧) n := fun m l =>
  have := x m l
  ((F.commShiftIso i).app (X.val m) ≪≫ (shiftFunctor C i).mapIso (asIso (X.go m))).isIso_hom

theorem Rep.shift {f : X ⟶ Y} {u : X.val n ⟶ Y.val n} (r : Rep f u) (i : ℤ) :
    Rep (n := n) (f⟦i⟧') (u⟦i⟧') := by
  obtain ⟨a, h, t, rfl⟩ := r.extend
  exact ⟨r.src.shift _, r.tgt.shift _, _, fun m l => (h m l).move i, t.shift i, rfl⟩

theorem rep_mul (x : Live X n) (i j : ℤ) :
    Rep (n := n) ((shiftFunctorAdd (Tail F) i j).hom.app X)
      ((shiftFunctorAdd C i j).hom.app (X.val n)) :=
  ⟨x.shift _, (x.shift i).shift j, _, fun _ _ => along_mul X i j _, tr_mul X i j, rfl⟩

theorem rep_unit (x : Live X n) :
    Rep (n := n) ((shiftFunctorZero (Tail F) ℤ).hom.app X)
      ((shiftFunctorZero C ℤ).hom.app (X.val n)) :=
  ⟨x.shift _, x, _, fun _ _ => along_unit X _, (unitIso X).choose_spec.1, rfl⟩

variable [Preadditive C]

section
variable (F) (n : ℕ)

theorem commIso (x : C) (i : ℤ) :
    ∃ e : (inc F n).obj (x⟦i⟧) ≅ ((inc F n).obj x)⟦i⟧,
      Rep (n := n) e.hom ((atInc F n _).hom ≫ (atInc F n x).inv⟦i⟧') := by
  obtain ⟨e, u, _⟩ := iso (live_inc F n _) ((live_inc F n _).shift i)
    (atInc F n _ ≪≫ (shiftFunctor C i).mapIso (atInc F n x).symm)
  exact ⟨e, u⟩

def comm (i : ℤ) : shiftFunctor C i ⋙ inc F n ≅ inc F n ⋙ shiftFunctor (Tail F) i :=
  NatIso.ofComponents (fun x => (commIso F n x i).choose)
    (fun {x y} f => ((rep_inc F n (f⟦i⟧')).comp (commIso F n y i).choose_spec).eq
      ((commIso F n x i).choose_spec.comp ((rep_inc F n f).shift i)) (by
        rw [assoc, assoc, Iso.inv_hom_id_assoc, assoc, ← Functor.map_comp,
          ← Functor.map_comp, Iso.inv_hom_id_assoc]))

theorem rep_comm (i : ℤ) (x : C) :
    Rep (n := n) ((comm F n i).hom.app x) ((atInc F n _).hom ≫ (atInc F n x).inv⟦i⟧') :=
  (commIso F n x i).choose_spec

theorem comm_zero : comm F n 0 = Functor.CommShift.isoZero (inc F n) ℤ := by
  ext x
  rw [Functor.CommShift.isoZero_hom_app]
  have e := ((rep_comm F n 0 x).comp (rep_unit (live_inc F n x))).eq
    (rep_inc F n ((shiftFunctorZero C ℤ).hom.app x))
    (by rw [assoc, (shiftFunctorZero C ℤ).hom.naturality]; rfl)
  rw [← e, assoc, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

theorem comm_add (i j : ℤ) :
    comm F n (i+j) = Functor.CommShift.isoAdd (comm F n i) (comm F n j) := by
  ext x
  rw [Functor.CommShift.isoAdd_hom_app]
  have e := ((rep_comm F n (i+j) x).comp (rep_mul (live_inc F n x) i j)).eq
    ((rep_inc F n ((shiftFunctorAdd C i j).hom.app x)).comp
      ((rep_comm F n j _).comp ((rep_comm F n i x).shift j)))
    (by
      simp only [assoc]
      rw [(shiftFunctorAdd C i j).hom.naturality, ← Functor.map_comp, Iso.inv_hom_id_assoc]
      erw [Iso.inv_hom_id_assoc (atInc F n ((x⟦i⟧)⟦j⟧))]
      rfl)
  rw [← assoc ((comm F n j).hom.app _), ← assoc ((inc F n).map _), ← e, assoc,
    Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

instance : (inc F n).CommShift ℤ where
  commShiftIso := comm F n
  commShiftIso_zero := comm_zero F n
  commShiftIso_add := comm_add F n

theorem rep_last (i : ℤ) {x y : C} (u : x ⟶ y⟦i⟧) :
    Rep (n := n) ((inc F n).map u ≫ ((inc F n).commShiftIso i).hom.app y)
      ((atInc F n x).hom ≫ u ≫ (atInc F n y).inv⟦i⟧') := by
  have r := (rep_inc F n u).comp (rep_comm F n i y)
  rw [assoc, assoc, Iso.inv_hom_id_assoc] at r
  exact r

end

variable [∀ i : ℤ, (shiftFunctor C i).Additive]

instance [F.Additive] (i : ℤ) : (shiftFunctor (Tail F) i).Additive where
  map_add {_ _ f g} := (((tr f).add (tr g)).shift i).eq
    (((tr f).shift i).add ((tr g).shift i)) fun _ => (shiftFunctor C i).map_add ..

open Pretriangulated

def row (t : Triangle (Tail F)) (n : ℕ) : Triangle C :=
  Triangle.mk (atN t.mor₁ n) (atN t.mor₂ n) (atN t.mor₃ n)

variable [HasZeroObject C] [Pretriangulated C]

def DT (t : Triangle (Tail F)) := ∀ᶠ n in atTop, row t n ∈ distTriang C

theorem dt_iso {t u : Triangle (Tail F)} (h : DT t) (e : u ≅ t) : DT u := by
  have w := (((tr u.mor₃).comp ((tr e.hom.hom₁).shift 1)).eq_iff
    ((tr e.hom.hom₃).comp (tr t.mor₃))).mp e.hom.comm₃
  filter_upwards [h, isIso_at e.hom.hom₁, isIso_at e.hom.hom₂, isIso_at e.hom.hom₃,
    at_square e.hom.comm₁, at_square e.hom.comm₂, w] with n hn s t' v a b c
  exact isomorphic_distinguished _ hn _ (Triangle.isoMk _ _
    (asIso (atN e.hom.hom₁ n)) (asIso (atN e.hom.hom₂ n)) (asIso (atN e.hom.hom₃ n)) a b c)

variable {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}

theorem dt_iff {b : Family Y Z} {c : Family Z (X⟦(1 : ℤ)⟧)}
    (p : Trace f a) (q : Trace g b) (r : Trace h c) :
    DT (Triangle.mk f g h) ↔ ∀ᶠ n in atTop, Triangle.mk (a n) (b n) (c n) ∈ distTriang C := by
  apply eventually_congr
  filter_upwards [p, q, r] with n u v w
  rw [← u, ← v, ← w]
  rfl

theorem dt_rotate [F.Additive] (t : Triangle (Tail F)) : DT t ↔ DT t.rotate := by
  refine Iff.trans ?_ (dt_iff (tr t.mor₂) (tr t.mor₃) ((tr t.mor₁).shift 1).neg).symm
  exact eventually_congr (Eventually.of_forall fun n => rotate_distinguished_triangle (row t n))

theorem dt_contract [F.Additive] (X : Tail F) : DT (contractibleTriangle X) := by
  refine (dt_iff (Z := 0) (.id X) .zero .zero).mpr ?_
  filter_upwards [zero_iff.mp (isZero_zero (Tail F))] with n z
  refine isomorphic_distinguished _ (contractible_distinguished (X.val n)) _
    (Triangle.isoMk _ _ (.refl _) (.refl _) (z.iso (isZero_zero C)) rfl ?_ ?_)
  · exact (isZero_zero C).eq_of_tgt _ _
  · exact z.eq_of_src _ _

theorem dt_rep {u : Triangle (Tail F)} (d : DT u) :
    ∀ᶠ n in atTop, row u n ∈ distTriang C ∧ Rep u.mor₁ (atN u.mor₁ n) ∧
      Rep u.mor₂ (atN u.mor₂ n) ∧ Rep u.mor₃ (atN u.mor₃ n) :=
  d.and ((rep _).and ((rep _).and (rep _)))

theorem dt_complete {t u : Triangle (Tail F)} (d : DT t) (e : DT u)
    (p : t.obj₁ ⟶ u.obj₁) (q : t.obj₂ ⟶ u.obj₂) (hc : t.mor₁ ≫ q = p ≫ u.mor₁) :
    ∃ r : t.obj₃ ⟶ u.obj₃, t.mor₂ ≫ r = q ≫ u.mor₂ ∧
      t.mor₃ ≫ p⟦(1 : ℤ)⟧' = r ≫ u.mor₃ := by
  obtain ⟨n, ⟨D, _, v, w⟩, ⟨E, _, v', w'⟩, a, b, c⟩ := ((dt_rep d).and
    ((dt_rep e).and ((rep p).and ((rep q).and (at_square hc))))).exists
  obtain ⟨k, sq, last⟩ := complete_distinguished_triangle_morphism _ _ D E
    (atN p n) (atN q n) c
  obtain ⟨r, s⟩ := lift w.src w'.src k
  exact ⟨r, (v.comp s).eq (b.comp v') sq, (w.comp (a.shift 1)).eq (s.comp w') last⟩

variable [F.IsTriangulated]

/-- A distinguished representative is enough. -/
theorem promote {u : X.val n ⟶ Y.val n} {v : Y.val n ⟶ Z.val n}
    {w : Z.val n ⟶ (X.val n)⟦(1 : ℤ)⟧} (p : Rep f u) (q : Rep g v) (r : Rep (n := n) h w)
    (d : Triangle.mk u v w ∈ distTriang C) : DT (Triangle.mk f g h) := by
  obtain ⟨a, aa, ta, rfl⟩ := p.extend
  obtain ⟨b, bb, tb, rfl⟩ := q.extend
  obtain ⟨c, cc, tc, rfl⟩ := r.extend
  refine (dt_iff ta tb tc).mpr (eventually_atTop.2 ⟨n, fun m l => ?_⟩)
  induction m, l using Nat.le_induction with
  | base => exact d
  | succ m l ih =>
    have := p.src m l
    have := q.src m l
    have := r.src m l
    refine isomorphic_distinguished _ (F.map_distinguished _ ih) _ (Iso.symm (Triangle.isoMk _ _
      (asIso (X.go m)) (asIso (Y.go m)) (asIso (Z.go m)) (aa m l) (bb m l) ?_))
    exact (assoc (F.map (c m)) ((F.commShiftIso 1).hom.app (X.val m)) ((X.go m)⟦(1 : ℤ)⟧')).trans (cc m l)

theorem dt_cone (f : X ⟶ Y) :
    ∃ (Z : Tail F) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧), DT (Triangle.mk f g h) := by
  obtain ⟨n, p⟩ := (rep f).exists
  obtain ⟨z, v, w, d⟩ := distinguished_cocone_triangle (atN f n)
  obtain ⟨Z, a, rfl⟩ := symbol F n z
  obtain ⟨g, q⟩ := lift p.tgt a v
  obtain ⟨h, r⟩ := lift a (p.src.shift 1) w
  exact ⟨_, _, _, promote p q r d⟩

instance : Pretriangulated (Tail F) where
  distinguishedTriangles := {t | DT t}
  isomorphic_distinguished _ h _ e := dt_iso h e
  contractible_distinguished := dt_contract
  distinguished_cocone_triangle := dt_cone
  rotate_distinguished_triangle := dt_rotate
  complete_distinguished_triangle_morphism _ _ := dt_complete

theorem dist_iff (t : Triangle (Tail F)) :
    t ∈ distTriang (Tail F) ↔ ∀ᶠ n in atTop, row t n ∈ distTriang C :=
  Iff.rfl

private theorem stage (d : Triangle.mk f g h ∈ distTriang (Tail F)) :
    ∀ᶠ n in atTop, Triangle.mk (atN f n) (atN g n) (atN h n) ∈ distTriang C ∧
      Rep f (atN f n) ∧ Rep g (atN g n) ∧ Rep h (atN h n) :=
  dt_rep d

instance [IsTriangulated C] : IsTriangulated (Tail F) where
  octahedron_axiom := by
    intro A B D I J K u v w e _ _ t _ _ r _ _ s
    have c := (((tr u).comp (tr v)).eq_iff (tr w)).mp e
    obtain ⟨n, m, ⟨d, a, b, h⟩, ⟨d', a', b', h'⟩, d'', _, b'', h''⟩ :=
      (c.and ((stage t).and ((stage r).and (stage s)))).exists
    obtain ⟨o⟩ := IsTriangulated.octahedron_axiom m d d' d''
    obtain ⟨p, k⟩ := lift b.tgt b''.tgt o.m₁
    obtain ⟨q, l⟩ := lift b''.tgt b'.tgt o.m₃
    exact ⟨⟨p, q,
      (b.comp k).eq (a'.comp b'') o.comm₁,
      (k.comp h'').eq h o.comm₂,
      (b''.comp l).eq b' o.comm₃,
      (h''.comp (a.shift 1)).eq (l.comp h') o.comm₄,
      promote k l (h'.comp (b.shift 1)) o.mem⟩⟩

instance : (inc F n).IsTriangulated where
  map_distinguished t d := promote (rep_inc F n t.mor₁) (rep_inc F n t.mor₂)
    (rep_last F n 1 t.mor₃)
    (isomorphic_distinguished _ d _ (Triangle.isoMk _ _
      (atInc F n _) (atInc F n _) (atInc F n _)
      (by simp) (by simp) (by simp [← Functor.map_comp])))

/-- Distinguished triangles too have the colimit description. -/
theorem dist_origin (t : Triangle (Tail F)) (d : t ∈ distTriang (Tail F)) :
    ∀ᶠ n in atTop, ∃ s ∈ distTriang C, Nonempty ((inc F n).mapTriangle.obj s ≅ t) := by
  filter_upwards [dt_rep d] with n h₀
  obtain ⟨e, r, s, w⟩ := h₀
  obtain ⟨a, p, _⟩ := iso (live_inc F n _) r.src (atInc F n _)
  obtain ⟨b, q, _⟩ := iso (live_inc F n _) s.src (atInc F n _)
  obtain ⟨c, z, _⟩ := iso (live_inc F n _) w.src (atInc F n _)
  exact ⟨_, e, ⟨Triangle.isoMk _ _ a b c
    (((rep_inc F n (atN t.mor₁ n)).comp q).eq (p.comp r) (by simp))
    (((rep_inc F n (atN t.mor₂ n)).comp z).eq (q.comp s) (by simp))
    (((rep_last F n 1 (y := t.obj₁.val n) (atN t.mor₃ n)).comp (p.shift 1)).eq (z.comp w)
      (by rw [assoc, assoc, ← Functor.map_comp, Iso.inv_hom_id, (shiftFunctor C (1 : ℤ)).map_id,
        Category.comp_id]))⟩⟩

end Tail

end OAI.NumberTheory.Transcendence.MixedTate.MT
