module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.SymbolicRoot

/-! # Symbolic scheme points

Like terms, scheme points are known if their names are (as a graph),
plus the values of elements of the base ring. We can quantify over all
points over a given base point.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.Symbolic

open AGFrame PP

section
variable {D R A : Type} [CommRing D] [ERep D] [CommRing R] [CommRing A]
variable {δ : D →+* A}

/-- A symbolically known base point (just like kBase for ring homs). -/
def kSp [ERep R] (G : Ctx δ) (s : (Sp R).pt A) :=
  kBase G s.toRingHom

/-- We can symbolically compute the naming relation at x. -/
def kNames [IsLocalRing A] (G : Ctx δ) (X : SchFT R) [AGFrame X]
    (x : X.X.pt A) : ETask :=
  ⟨(ALL a, kP (G.snoc a) (names a x)).criterion⟩

lemma kNames_eq [IsLocalRing A] (G : Ctx δ) (X : SchFT R) [AGFrame X]
    (x : X.X.pt A) :
    kNames G X x = (ALL a, kP (G.snoc a) (names a x)) :=
  rfl

/-- A symbolic point: know its names, and where it lies. -/
def kPt [IsLocalRing A] [ERep R] (G : Ctx δ) (X : SchFT R) [AGFrame X]
    (x : X.X.pt A) :=
  kNames G X x ∧ₑ kSp G (X.π.pt x)

end

/-- Symbolic context in a local ring. -/
scoped macro "SL " D:ident A:ident d:ident G:ident ", " t:term : term =>
  `(RR $D, LOCALMODEL $D $A $d $G, $t)

/-- Framed scheme, no data assumed. -/
scoped macro "SCH " R:term:max ppSpace X:ident ", " t:term : term =>
  `(ALL ($X:ident : SchFT $R) [AGFrame $X], $t)

local macro "BASE " R:ident ", " t:term : term =>
  `(ALL ($R:ident : Type) [CommRing $R], $t)

lemma wkNames :
    Can (SL D A δ G, BASE R, SCH R X, ALL x, kNames G X x ⟶ₑ EXTENDING G H, kNames H X x) := by
  simp only [kNames_eq]
  eff_intro' D A δ G R X x H a
  eff_apply wkP D A δ (G.snoc a) <;> eff [ext_lift]

lemma wkSp :
    Can (SYMB D A δ G, RR R, ALL s : (Sp R).pt A, kSp G s ⟶ₑ
      EXTENDING G H, kSp H s) := by
  eff_intro' D A δ G R s
  eff_apply wkBase D A δ G R s.toRingHom
  eff

lemma wkPt :
    Can (SL D A δ G, RR R, SCH R X, ALL x, kPt G X x ⟶ₑ
      EXTENDING G H, kPt H X x) := by
  eff_intro' D A δ G R X x H
  eff_split
  · eff_apply wkNames D A δ G <;> eff
  · eff_apply wkSp D A δ G <;> eff

@[scoped effect low] lemma snocNames :
    Can (SL D A δ G, BASE R, SCH R X, ALL x, kNames G X x ⟶ₑ
      IDX ι, ALL a : ι → A, kNames (G.snoc a) X x) := by
  eff_intro' D A δ G R X x ι a
  eff_apply wkNames D A δ G <;> eff

/-! ## Base points -/

@[scoped effect] lemma ofHomSp :
    Can (SYMB D A δ G, RR R, ALL ρ : R →+* A, kBase G ρ ⟶ₑ kSp G (Sp.pt ρ)) := by
  unfold kSp
  simp only [Sp.toRingHom_pt]
  eff

@[scoped effect low] lemma mapSp :
    Can (SYMB D A δ G, RR R, RR S, INPUT u : Sp R ⟶ Sp S,
      ALL s : (Sp R).pt A, kSp G s ⟶ₑ kSp G (u.pt s)) := by
  eff_intro' D A δ G R S u s
  rw [← Sp.map_pre u,Sp.map_pt]
  eff

@[scoped effect] lemma homSp :
    Can (SYMB D A δ G, RR R, ALL (X Y : SchFT R) (f : X ⟶ Y) (x : X.X.pt A),
      kSp G (X.π.pt x) ⟶ₑ kSp G (Y.π.pt (f.hom.pt x))) := by
  simp only [Hom.pt_over]
  eff

@[scoped effect] lemma fiberSp :
    Can (SYMB D A δ G, RR R, ALL (X : SchFT R) (s : (Sp R).pt A) (x : X.pt s),
      kSp G s ⟶ₑ kSp G (X.π.pt x.val)) := by
  eff_intro' D A δ G R X s x
  rw [x.property]
  eff

/-! ## Computing naming relations -/

lemma introNames :
    Can (SL D A δ G, BASE R, SCH R X, ALL x,
      (ALL a, (EXTENDING (G.snoc a) H, kTuple H a) ⟶ₑ kP (G.snoc a) (names a x)) ⟶ₑ
      kNames G X x) := by
  simp only [kNames_eq]
  eff_intro' D A δ G R X x +alg a
  eff_apply alg a
  eff_apply varsTuple

@[scoped effect] lemma namesP :
    Can (SL D A δ G, BASE R, SCH R X, getE (arity X) ⟶ₑ
      ALL x, kNames G X x ⟶ₑ ALL a, kTuple G a ⟶ₑ kP G (names a x)) := by
  simp only [kNames_eq]
  eff_intro' D A δ G R X x a
  eff_kvia ∃ b, a = b ∧ names b x
  · eff
  · simp

lemma pointEq :
    Can (SL D A δ G, BASE R, SCH R X, getE (arity X) ⟶ₑ
      ALL (x y : X.X.pt A) (_ : X.π.pt x = X.π.pt y),
        kNames G X x ⟶ₑ kNames G X y ⟶ₑ kP G (x = y)) := by
  eff_intro' D A δ G R X x y h
  eff_kvia ∃ a, names a x ∧ names a y
  · eff
  · exact ⟨fun ⟨_,e,g⟩ => AGFrame.unique h e g, by
      rintro rfl
      obtain ⟨a,e⟩ := exists_name x
      exact ⟨a,e,e⟩⟩

@[scoped effect] lemma fiberEq :
    Can (SL D A δ G, BASE R, SCH R X, getE (arity X) ⟶ₑ
      ALL (s : (Sp R).pt A) (x y : X.pt s),
        kNames G X x.1 ⟶ₑ kNames G X y.1 ⟶ₑ kP G (x = y)) := by
  eff_intro' D A δ G R X s x y
  rw [Subtype.ext_iff]
  eff_apply pointEq
  · rw [x.2,y.2]
  all_goals eff

/-! ## Using the kernel data of a frame -/

section
variable {R A : Type} [CommRing R] [CommRing A] [IsLocalRing A]

def shares (X : SchFT R) [AGFrame X] (s : (Sp R).pt A) (a b : Vars X → A) : Prop :=
  ∃ x : X.pt s, names a x.1 ∧ names b x.1

variable {X : SchFT R} [AGFrame X] {s : (Sp R).pt A}

lemma uniqueNamed {x y : X.pt s} {a} (hx : names a x.1) (hy : names a y.1) : x = y :=
  Subtype.ext (AGFrame.unique (x.2.trans y.2.symm) hx hy)

lemma shares_iff_of_names {x : X.pt s} {a b} (h : names a x.1) :
    shares X s a b ↔ names b x.1 :=
  ⟨by rintro ⟨y,g,e⟩; exact uniqueNamed g h ▸ e,
    fun e => ⟨x,h,e⟩⟩

lemma shares_self (a : Vars X → A) :
    shares X s a a ↔ ∃ x : X.pt s, names a x.1 := by
  simp [shares]

end

@[scoped effect] lemma sharesP :
    Can (SL D A δ G, RR R, ESCH R X,
      ALL s a b, kSp G s ⟶ₑ kTuple G a ⟶ₑ kTuple G b ⟶ₑ kP G (shares X s a b)) := by
  eff_intro' D A δ G R X s a b
  eff_kvia applied (ker X) s.toRingHom (Sum.elim a b)
  · eff
  · simp [applied, ker, graph, shares, and_left_comm]

lemma pointOfName :
    Can (SL D A δ G, RR R, ESCH R X, ALL (s : (Sp R).pt A) (x : X.pt s)
        (a : Vars X → A) (_ : names a x.1),
      kSp G s ⟶ₑ kTuple G a ⟶ₑ kPt G X x.1) := by
  eff_intro' D A δ G R X s x a h
  eff_split
  · eff_apply introNames
    eff_intro b _
    rw [← shares_iff_of_names h]
    eff
  · eff

/-! ## Quantification over fibers

Projection over a point-fiber is projection over tuples, guarded by the
predicate that the tuple names a point (then unique).
-/

@[scoped effect] lemma pointExists :
    Can (SL D A δ G, RR R, ESCH R X, ALL s : (Sp R).pt A, kSp G s ⟶ₑ
      ALL p : X.pt s → Prop,
        (ALL (x : X.pt s) (a : Vars X → A),
          (EXTENDING (G.snoc a) H, kPt H X x.1) ⟶ₑ kP (G.snoc a) (p x)) ⟶ₑ
        kP G (∃ x, p x)) := by
  eff_intro' D A δ G R X s p +alg
  eff_kvia ∃ a, shares X s a a ∧ ∃ x, names a x.1 ∧ p x
  · eff_apply tupleExistsP
    · eff
    eff_intro a _
    eff_apply andP
    · eff
    eff_intro h
    obtain ⟨x,hx⟩ := (shares_self a).mp h
    eff_kvia p x
    · eff_apply alg x a
      eff_apply wkPt
      eff_apply pointOfName D A δ _ R X s x a hx <;> eff
    · exact ⟨fun e => ⟨x,hx,e⟩,fun ⟨_,hy,e⟩ => uniqueNamed hy hx ▸ e⟩
  · refine ⟨fun ⟨_,_,x,_,e⟩ => ⟨x,e⟩,fun ⟨x,e⟩ => ?_⟩
    obtain ⟨a,h⟩ := exists_name x.1
    exact ⟨a,⟨x,h,h⟩,x,h,e⟩

@[scoped effect] lemma pointForall :
    Can (SL D A δ G, RR R, ESCH R X, ALL s : (Sp R).pt A, kSp G s ⟶ₑ
      ALL p : X.pt s → Prop,
        (ALL (x : X.pt s) (a : Vars X → A),
          (EXTENDING (G.snoc a) H, kPt H X x.1) ⟶ₑ kS (G.snoc a) (p x)) ⟶ₑ
        kS G (∀ x, p x)) := by
  eff_intro' D A δ G R X s p +alg
  eff_kvia ∀ a, shares X s a a → ∀ x, names a x.1 → p x
  · eff_apply tupleForallS
    · eff
    eff_intro a _
    eff_apply impS
    · eff
    eff_intro h
    obtain ⟨x,hx⟩ := (shares_self a).mp h
    eff_kvia p x
    · eff_apply alg x a
      eff_apply wkPt
      eff_apply pointOfName D A δ _ R X s x a hx <;> eff
    · exact ⟨fun e _ hy => uniqueNamed hx hy ▸ e,fun h => h x hx⟩
  · refine ⟨fun h x => ?_,fun h _ _ x _ => h x⟩
    obtain ⟨a,e⟩ := exists_name x.1
    exact h a ⟨x,e,e⟩ x e

@[scoped effect] lemma rawPointExists :
    Can (SL D A δ G, RR R, ESCH R X, ALL s : (Sp R).pt A, kSp G s ⟶ₑ
      ALL p : X.X.pt A → Prop,
        (ALL (x : X.X.pt A) (_ : X.π.pt x = s) (a : Vars X → A),
          (EXTENDING (G.snoc a) H, kPt H X x) ⟶ₑ kP (G.snoc a) (p x)) ⟶ₑ
        kP G (∃ x, X.π.pt x = s ∧ p x)) := by
  eff_intro' D A δ G R X s p +alg
  eff_kvia ∃ x : X.pt s, p x.1
  · eff_apply pointExists
    · eff
    · eff
    eff_intro x
    eff_apply alg x.1 x.2
  · simp

@[scoped effect] lemma rawPointForall :
    Can (SL D A δ G, RR R, ESCH R X, ALL s : (Sp R).pt A, kSp G s ⟶ₑ
      ALL p : (x : X.X.pt A) → X.π.pt x = s → Prop,
        (ALL (x : X.X.pt A) (h : X.π.pt x = s) (a : Vars X → A),
          (EXTENDING (G.snoc a) H, kPt H X x) ⟶ₑ kS (G.snoc a) (p x h)) ⟶ₑ
        kS G (∀ x h, p x h)) := by
  eff_intro' D A δ G R X s p
  eff_kvia ∀ x : X.pt s, p x.1 x.2
  · eff_apply pointForall <;> eff
  · simp

/-! ## Action of morphisms -/

@[scoped effect] lemma mapNames :
    Can (SL D A δ G, RR R, SCH R X, getE (arity X) ⟶ₑ
      BASE S, SCH S Y, ALL f, mapData X Y f ⟶ₑ
        ALL x, kPt G X x ⟶ₑ kNames G Y (f.pt x)) := by
  eff_intro' D A δ G R X S Y f x
  eff_apply introNames
  eff_intro b _
  eff_kvia ∃ a, names a x ∧
    applied (mapGraph X Y f) (X.π.pt x).toRingHom (Sum.elim a b)
  · eff
  · simp only [applied,mapGraph,Sp.pt_toRingHom,Sum.elim_comp_inl,Sum.elim_comp_inr]
    constructor
    · rintro ⟨_,h,y,e,g,k⟩
      exact AGFrame.unique e g h ▸ k
    · intro k
      obtain ⟨a,h⟩ := exists_name x
      exact ⟨a,h,x,rfl,h,k⟩

@[scoped effect] lemma homNames :
    Can (SL D A δ G, BASE R, SCH R Y, ALL (X : SchFT R) (f : X ⟶ Y)
        (s : (Sp R).pt A) (x : X.pt s),
      kNames G Y (f.hom.pt x.1) ⟶ₑ kNames G Y (f.pt x).1) := by
  simp only [pt_val]
  eff

/-- It suffices to act symbolically into naming relations. -/
lemma introMapData :
    Can (ER R, ESCH R X, BASE S, SCH S Y, getE (arity Y) ⟶ₑ
      ALL f : X.X ⟶ Y.X,
        (LOCALMODEL R A ρ G, ALL (x : X.X.pt A) (_ : X.π.pt x = Sp.pt ρ),
          kPt G X x ⟶ₑ kNames G Y (f.pt x)) ⟶ₑ
        mapData X Y f) := by
  eff_intro' R X S Y f
  eff_symbolic
  unfold mapGraph
  eff


end OAI.NumberTheory.Transcendence.Effective.Symbolic
