module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Defs
public import OAI.NumberTheory.Transcendence.Geo.Point.Cart
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub

/-! # Frames for scheme constructions
Some qualitative calculus of coherent formulas; frame constructors for
products, open and closed subschemes, and base change.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective

variable {R S : Type} [CommRing R] [CommRing S]

namespace PP

open MvPolynomial
variable {ι κ μ A B : Type} [CommRing A] [CommRing B]

lemma clauseHolds.map {c : Clause R ι} {ρ : R →+* A} {a}
    (h : clauseHolds c ρ a) (φ : A →+* B) :
    clauseHolds c (φ.comp ρ) (φ ∘ a) := by
  obtain ⟨w, h⟩ := h
  refine ⟨φ ∘ w, fun p hp => ?_⟩
  rw [← Sum.comp_elim, ← eval₂_comp_left, h p hp, map_zero]

lemma holds.map {e : Expr R ι} {ρ : R →+* A} {a}
    (h : holds e ρ a) (φ : A →+* B) :
    holds e (φ.comp ρ) (φ ∘ a) := by
  obtain ⟨c, h, hc⟩ := h
  exact ⟨c, h, hc.map φ⟩

lemma Definable.map {p : Pred R ι} (hp : Definable p)
    [IsLocalRing A] [IsLocalRing B] {ρ : R →+* A} {a}
    (h : p ρ a) (φ : A →+* B) : p (φ.comp ρ) (φ ∘ a) :=
  hp.elim fun _ H => (H _ _).mp (((H _ _).mpr h).map φ)

/-! ## Syntax constructors -/

variable (ρ : R →+* A) (a : ι → A)

@[simp] lemma holds_nil : ¬ holds [] ρ a := by simp [holds]
@[simp] lemma holds_singleton (c : Clause R ι) :
    holds [c] ρ a ↔ clauseHolds c ρ a := by simp [holds]

lemma holds_append (e e' : Expr R ι) :
    holds (e ++ e') ρ a ↔ holds e ρ a ∨ holds e' ρ a := by
  simp [holds, or_and_right, exists_or]

lemma holds_flatMap (L : List κ) (f : κ → Expr R ι) :
    holds (L.flatMap f) ρ a ↔ ∃ k ∈ L, holds (f k) ρ a := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp [holds_append, ih]

lemma holds_on_map (L : List κ) (f : κ → Clause R ι) :
    holds (L.map f) ρ a ↔ ∃ k ∈ L, clauseHolds (f k) ρ a := by
  have : (L.flatMap fun k => [f k]) = L.map f := by induction L <;> simp_all
  simpa [this] using (holds_flatMap ρ a L fun k => [f k])

def equations (L : List (MvPolynomial ι R)) : Expr R ι :=
  [⟨0, L.map fun p => rename Sum.inl p⟩]

lemma holds_equations (L : List (MvPolynomial ι R)) :
    holds (equations L) ρ a ↔ ∀ p ∈ L, eval₂ ρ a p = 0 := by
  simp [equations, clauseHolds, eval₂_rename, Sum.elim_comp_inl]

def reindex (f : κ → ι) (e : Expr R κ) : Expr R ι :=
  e.map fun c => ⟨c.1, c.2.map fun p => rename (Sum.map f id) p⟩

lemma holds_reindex (f : κ → ι) (e : Expr R κ) :
    holds (reindex f e) ρ a ↔ holds e ρ (a ∘ f) := by
  rw [reindex, holds_on_map, holds]
  simp [clauseHolds, eval₂_rename, Sum.elim_comp_map]

def baseChange (φ : S →+* R) (e : Expr S ι) : Expr R ι :=
  e.map fun c => ⟨c.1, c.2.map fun p => MvPolynomial.map φ p⟩

lemma holds_baseChange (φ : S →+* R) (e : Expr S ι) :
    holds (baseChange φ e) ρ a ↔ holds e (ρ.comp φ) a := by
  rw [baseChange, holds_on_map, holds]
  simp [clauseHolds, eval₂_map]

def andClause (c d : Clause R ι) : Clause R ι :=
  ⟨c.1 + d.1,
    (c.2.map fun p => rename (Sum.map id (Fin.castAdd d.1)) p) ++
    (d.2.map fun p => rename (Sum.map id (Fin.natAdd c.1)) p)⟩

lemma append_comp_left {m n : ℕ} {α : Type*} (f : Fin m → α) (g : Fin n → α) :
    Fin.append f g ∘ Fin.castAdd n = f := funext (Fin.append_left f g)

lemma append_comp_right {m n : ℕ} {α : Type*} (f : Fin m → α) (g : Fin n → α) :
    Fin.append f g ∘ Fin.natAdd m = g := funext (Fin.append_right f g)

lemma clauseHolds_andClause (c d : Clause R ι) :
    clauseHolds (andClause c d) ρ a ↔ clauseHolds c ρ a ∧ clauseHolds d ρ a := by
  dsimp only [andClause, clauseHolds]
  simp only [List.forall_mem_append, List.forall_mem_map, eval₂_rename, Sum.elim_comp_map, Function.comp_id]
  refine ⟨fun ⟨_, h, g⟩ => ⟨⟨_, h⟩, _, g⟩, fun ⟨⟨x, h⟩, y, g⟩ => ⟨Fin.append x y, ?_⟩⟩
  rw [append_comp_left, append_comp_right]
  exact ⟨h, g⟩

def conj (e e' : Expr R ι) : Expr R ι :=
  e.flatMap fun c => e'.map (andClause c)

lemma holds_conj (e e' : Expr R ι) :
    holds (conj e e') ρ a ↔ holds e ρ a ∧ holds e' ρ a := by
  simp only [conj, holds_flatMap, holds_on_map, clauseHolds_andClause]
  exact ⟨fun ⟨_, c, _, d, h, g⟩ => ⟨⟨_, c, h⟩, _, d, g⟩,
    fun ⟨⟨_, c, h⟩, _, d, g⟩ => ⟨_, c, _, d, h, g⟩⟩

def projClause {n : ℕ} (f : κ ≃ Fin n) (c : Clause R (ι ⊕ κ)) : Clause R ι :=
  ⟨n + c.1,
    c.2.map fun p => rename (Sum.elim
      (Sum.map id (Fin.castAdd c.1 ∘ f)) (Sum.inr ∘ Fin.natAdd n)) p⟩

lemma clauseHolds_projClause {n : ℕ} (f : κ ≃ Fin n) (c : Clause R (ι ⊕ κ)) :
    clauseHolds (projClause f c) ρ a ↔ ∃ b, clauseHolds c ρ (Sum.elim a b) := by
  dsimp only [clauseHolds, projClause]
  simp only [List.forall_mem_map, eval₂_rename, Sum.comp_elim, Sum.elim_comp_map,
    ← Function.comp_assoc, Sum.elim_comp_inr, Function.comp_id]
  refine ⟨fun ⟨_, h⟩ => ⟨_, _, h⟩, fun ⟨b, w, h⟩ => ⟨Fin.append (b ∘ f.symm) w, ?_⟩⟩
  rw [append_comp_left, append_comp_right, Function.comp_assoc,
    f.symm_comp_self, Function.comp_id]
  exact h

def proj {n : ℕ} (f : κ ≃ Fin n) (e : Expr R (ι ⊕ κ)) : Expr R ι :=
  e.map (projClause f)

lemma holds_proj {n : ℕ} (f : κ ≃ Fin n) (e : Expr R (ι ⊕ κ)) :
    holds (proj f e) ρ a ↔ ∃ b, holds e ρ (Sum.elim a b) := by
  simp only [proj, holds_on_map, clauseHolds_projClause]
  exact ⟨fun ⟨_, c, _, h⟩ => ⟨_, _, c, h⟩, fun ⟨_, _, c, h⟩ => ⟨_, c, _, h⟩⟩

/-! ## Definability -/

def IsSub (p q : Pred R ι) : Prop :=
  ∀ ⦃A : Type⦄ [CommRing A] [IsLocalRing A] (ρ : R →+* A) a, p ρ a → q ρ a

lemma pred_ext {p q : Pred R ι}
    (h : ∀ ⦃A : Type⦄ [CommRing A] [IsLocalRing A] (ρ : R →+* A) a, p ρ a ↔ q ρ a) :
    p = q := by
  funext A _ _ ρ a
  exact propext (h _ _)

lemma pred_eq_iff {p q : Pred R ι} :
    p = q ↔ IsSub p q ∧ IsSub q p :=
  ⟨by rintro rfl; exact ⟨fun _ _ _ _ _ => id, fun _ _ _ _ _ => id⟩,
    fun h => pred_ext fun _ _ _ ρ a => ⟨h.1 ρ a, h.2 ρ a⟩⟩

namespace Definable

variable {p q : Pred R ι}

lemma congr (hp : Definable p)
    (h : ∀ ⦃A : Type⦄ [CommRing A] [IsLocalRing A] (ρ : R →+* A) a, p ρ a ↔ q ρ a) :
    Definable q :=
  pred_ext h ▸ hp

lemma eqns (L : List (MvPolynomial ι R)) :
    Definable (R := R) (fun _ _ _ ρ a => ∀ p ∈ L, eval₂ ρ a p = 0) :=
  ⟨equations L, fun _ _ _ ρ a => holds_equations ρ a L⟩

lemma eqn (p q : MvPolynomial ι R) :
    Definable (R := R) (fun _ _ _ ρ a => eval₂ ρ a p = eval₂ ρ a q) :=
  (eqns [p - q]).congr (fun _ _ _ _ _ => by simp [eval₂_sub, sub_eq_zero])

lemma top : Definable (R := R) (ι := ι) (fun _ _ _ _ _ => True) :=
  (eqns []).congr (fun _ _ _ _ _ => by simp)

lemma bot : Definable (R := R) (ι := ι) (fun _ _ _ _ _ => False) :=
  ⟨[], fun _ _ _ _ _ => by simp⟩

lemma and (hp : Definable p) (hq : Definable q) :
    Definable (fun _ _ _ ρ a => p ρ a ∧ q ρ a) := by
  obtain ⟨e, he⟩ := hp
  obtain ⟨f, hf⟩ := hq
  exact ⟨conj e f, fun _ _ _ ρ a => by rw [holds_conj, he ρ a, hf ρ a]⟩

lemma or (hp : Definable p) (hq : Definable q) :
    Definable (fun _ _ _ ρ a => p ρ a ∨ q ρ a) := by
  obtain ⟨e, he⟩ := hp
  obtain ⟨f, hf⟩ := hq
  exact ⟨e ++ f, fun _ _ _ ρ a => by rw [holds_append, he ρ a, hf ρ a]⟩

variable {I : Type*}

lemma all [Finite I] {p : I → Pred R ι} (hp : ∀ i, Definable (p i)) :
    Definable (fun _ _ _ ρ a => ∀ i, p i ρ a) := by
  classical
  cases nonempty_fintype I
  have aux (s : Finset I) : Definable (fun _ _ _ ρ a => ∀ i ∈ s, p i ρ a) := by
    induction s using Finset.induction_on with
    | empty => exact top.congr fun _ _ _ _ _ => by simp
    | insert i s hi ih => exact ((hp i).and ih).congr fun _ _ _ _ _ => by simp
  simpa using aux Finset.univ

lemma any [Finite I] {p : I → Pred R ι} (hp : ∀ i, Definable (p i)) :
    Definable (fun _ _ _ ρ a => ∃ i, p i ρ a) := by
  classical
  cases nonempty_fintype I
  have aux (s : Finset I) : Definable (fun _ _ _ ρ a => ∃ i ∈ s, p i ρ a) := by
    induction s using Finset.induction_on with
    | empty => exact bot.congr fun _ _ _ _ _ => by simp
    | insert i s hi ih => exact ((hp i).or ih).congr fun _ _ _ _ _ => by simp
  simpa using aux Finset.univ

lemma reindex (hp : Definable p) (f : ι → κ) :
    Definable (fun _ _ _ ρ a => p ρ (a ∘ f)) := by
  obtain ⟨e, he⟩ := hp
  exact ⟨PP.reindex f e, fun _ _ _ ρ a => (holds_reindex ..).trans (he ρ _)⟩

lemma baseChange (hp : Definable p) (φ : R →+* S) :
    Definable (fun _ _ _ ρ a => p (ρ.comp φ) a) := by
  obtain ⟨e, he⟩ := hp
  exact ⟨PP.baseChange φ e, fun _ _ _ ρ a => (holds_baseChange ..).trans (he _ a)⟩

lemma proj [Finite κ] {p : Pred R (ι ⊕ κ)} (hp : Definable p) :
    Definable (fun _ _ _ ρ a => ∃ b, p ρ (Sum.elim a b)) := by
  obtain ⟨e, he⟩ := hp
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin κ
  exact ⟨PP.proj f e, fun _ _ _ ρ _ =>
    (holds_proj ..).trans (exists_congr fun _ => he ρ _)⟩

lemma vars_eq_const [Finite ι] (x : ι → R) :
    Definable (R := R) (fun _ _ _ ρ a => a = ρ ∘ x) :=
  (all (fun i => eqn (X i) (C (x i)))).congr fun _ _ _ _ _ =>
    by simp [funext_iff]

end Definable

end PP

namespace AGFrame

open AlgebraicGeometry.SFT PP

variable {A : Type} [CommRing A] [IsLocalRing A]

instance frameBase : AGFrame (SFT.base (Sp R)) where
  arity := 0
  names _ _ _ _ _ := True
  unique := by
    intro A _ _ a x y h _ _
    change Scheme.Hom.pt (𝟙 _) x = Scheme.Hom.pt (𝟙 _) y at h
    simpa using h
  exists_name := fun _ _ _ _ => ⟨0, trivial⟩
  definable := fun _ _ _ _ => .top

section Products

variable (X Y : SchFT R) [AGFrame X] [AGFrame Y]

instance frameProd : AGFrame (X.prod Y) where
  arity := arity X + arity Y
  names _ _ _ a x :=
    names (a ∘ Fin.castAdd _) ((fst X Y).hom.pt x) ∧
    names (a ∘ Fin.natAdd _) ((snd X Y).hom.pt x)
  unique := by
    intro A _ _ a x y h hx hy
    have h₁ := AGFrame.unique (by simpa) hx.1 hy.1
    have h₂ := AGFrame.unique (by simpa) hx.2 hy.2
    apply Scheme.pt.ext
    exact (prod_pb X Y).hom_ext (congrArg Scheme.pt.hom h₁) (congrArg Scheme.pt.hom h₂)
  exists_name _ _ _ x := by
    obtain ⟨a, h⟩ := AGFrame.exists_name ((fst X Y).hom.pt x)
    obtain ⟨b, g⟩ := AGFrame.exists_name ((snd X Y).hom.pt x)
    refine ⟨Fin.append a b, ?_⟩
    rw [append_comp_left, append_comp_right]
    exact ⟨h, g⟩
  definable _ _ _ x := by
    simp only [Scheme.pt.pt_map]
    exact ((AGFrame.definable _).reindex _).and ((AGFrame.definable _).reindex _)

instance frameProdFunctor (p : SchFT R × SchFT R) [AGFrame p.1] [AGFrame p.2] :
    AGFrame ((prodFunctor (Sp R)).obj p) :=
  frameProd p.1 p.2

lemma prod_names (a : Vars (X.prod Y) → A) (x : (X.prod Y).X.pt A) :
    names a x ↔
      names (a ∘ Fin.castAdd (arity Y)) ((fst X Y).hom.pt x) ∧
      names (a ∘ Fin.natAdd (arity X)) ((snd X Y).hom.pt x) :=
  Iff.rfl

end Products

section BaseChange

variable (X : SchFT R) [AGFrame X] (f : Sp S ⟶ Sp R)

/-- Frame inherited through a cartesian arrow. -/
@[implicit_reducible] def ofCart {Y : SchFT S} (u : Cart f Y X) : AGFrame Y where
  arity := arity X
  names _ _ _ a x := names a (u.hom.pt x)
  unique := by
    intro A _ _ a x y h hx hy
    have hx' := AGFrame.unique (by
      simpa only [← Scheme.pt.pt_comp, u.over] using congrArg f.pt h) hx hy
    exact Scheme.pt.ext (u.pb.hom_ext (congrArg Scheme.pt.hom hx') (congrArg Scheme.pt.hom h))
  exists_name _ _ _ x := AGFrame.exists_name (u.hom.pt x)
  definable _ _ _ x := by
    simp only [Scheme.pt.pt_map]
    exact AGFrame.definable _

instance frameBaseChange : AGFrame (X.baseChange f) :=
  ofCart X f (X.cart f)

instance frameBaseChangeFunctor : AGFrame ((baseChangeFunctor f).obj X) :=
  frameBaseChange X f

lemma baseChange_names (a : Vars (X.baseChange f) → A) (x : (X.baseChange f).X.pt A) :
    names a x ↔ names (X := X) a ((X.cart f).hom.pt x) :=
  Iff.rfl

end BaseChange

section Sub

variable (X : SchFT R) [AGFrame X]

/-- Frame inherited by a subscheme. -/
@[implicit_reducible] def ofMono {Y : SchFT R} (f : Y ⟶ X) [Mono f.hom] : AGFrame Y where
  arity := arity X
  names _ _ _ a x := names a (f.hom.pt x)
  unique := by
    intro A _ _ a x y h hx hy
    have he := AGFrame.unique (by simpa) hx hy
    apply Scheme.pt.ext
    rw [← cancel_mono f.hom]
    exact congrArg Scheme.pt.hom he
  exists_name _ _ _ x := AGFrame.exists_name (f.hom.pt x)
  definable _ _ _ x := by
    simp only [Scheme.pt.pt_map]
    exact AGFrame.definable _

instance (priority := low) frameOpen [IsLocallyNoetherian (Sp R)] (U : X.X.Opens) :
    AGFrame (no_index (X.openSub U)) :=
  ofMono X (X.openImm U)

instance (priority := low) frameClosed (I : X.X.IdealSheafData) : AGFrame (no_index (X.closedSub I)) :=
  ofMono X (X.closedImm I)

lemma openSub_names [IsLocallyNoetherian (Sp R)] (U : X.X.Opens)
    (a : Vars (X.openSub U) → A) (x : (X.openSub U).X.pt A) :
    names a x ↔ names (X := X) a ((X.openImm U).hom.pt x) :=
  Iff.rfl

lemma closedSub_names (I : X.X.IdealSheafData)
    (a : Vars (X.closedSub I) → A) (x : (X.closedSub I).X.pt A) :
    names a x ↔ names (X := X) a ((X.closedImm I).hom.pt x) :=
  Iff.rfl

end Sub

end AGFrame

end OAI.NumberTheory.Transcendence.Effective
