module

public import OAI.NumberTheory.Transcendence.Geo.SA.Tactic

/-! # Basic closure rules for semialgebraic functions -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Geo

variable {k : Set ℝ} {X Y Z : Type*} [SACoord X] [SACoord Y] [SACoord Z]

namespace SA

attribute [sadef] self prod_mk real_zero real_one
attribute [sadef const] const_univ prop_const
attribute [sadef const 1] of_mem

universe u
@[sadef] lemma punit_unit : SA k (fun _ : X => PUnit.unit.{u+1}) := punit

@[sadef] lemma fst {f : X → Y × Z} (hf : SA k f) :
    SA k (fun x => (f x).1) :=
  ⟨fun _ h => hf.coord (SACoord.fst h)⟩

@[sadef] lemma snd {f : X → Y × Z} (hf : SA k f) :
    SA k (fun x => (f x).2) :=
  ⟨fun _ h => hf.coord (SACoord.snd h)⟩

lemma prod_iff {f : X → Y × Z} :
    SA k f ↔ SA k (fun x => (f x).1) ∧ SA k (fun x => (f x).2) :=
  ⟨fun h => ⟨h.fst,h.snd⟩, fun h => h.1.prod_mk h.2⟩

section Pi

variable {ι : Type*} {Y : ι → Type*} [∀ i, SACoord (Y i)]

@[sadef] lemma pi {f : X → ∀ i, Y i} (h : ∀ i, SA k (fun x => f x i)) :
    SA k (fun x i => f x i) := by
  constructor
  rintro _ ⟨i,c,hc,rfl⟩
  exact (h i).coord hc

lemma pi_iff {f : X → ∀ i, Y i} :
    SA k f ↔ ∀ i, SA k (fun x => f x i) :=
  ⟨app, pi⟩

end Pi

section Subtype

variable {s : Y → Prop}

lemma subtype_iff {f : X → Subtype s} :
    SA k f ↔ SA k (fun x => (f x).val) := by
  constructor <;> intro h <;> constructor
  · exact fun c hc => h.coord (c := c ∘ Subtype.val) ⟨c,hc,rfl⟩
  · rintro _ ⟨c,hc,rfl⟩
    exact h.coord hc

@[sadef] lemma val {f : X → Subtype s} (hf : SA k f) :
    SA k (fun x => (f x).val) :=
  subtype_iff.mp hf

@[sadef] lemma subtype_mk {f : X → Y} (hf : SA k f) (h : ∀ x, s (f x)) :
    SA k (fun x => (⟨f x, h x⟩ : Subtype s)) :=
  subtype_iff.mpr hf

lemma restrict {f : X → Y} (hf : SA k f) (s : Set X) :
    SA k (fun x : s => f x) := by sadef

end Subtype

section Logic

variable {p q : X → Prop}

@[sadef] lemma and (hp : SA k p) (hq : SA k q) :
    SA k (fun x => p x ∧ q x) :=
  (hp.raw.and hq.raw).sa

@[sadef] lemma or (hp : SA k p) (hq : SA k q) :
    SA k (fun x => p x ∨ q x) :=
  (hp.raw.or hq.raw).sa

@[sadef] lemma not (hp : SA k p) :
    SA k (fun x => ¬ p x) :=
  hp.raw.not.sa

@[sadef] lemma imp (hp : SA k p) (hq : SA k q) :
    SA k (fun x => p x → q x) :=
  (hp.not.or hq).congr' fun _ => imp_iff_not_or.symm

@[sadef] lemma iff (hp : SA k p) (hq : SA k q) :
    SA k (fun x => p x ↔ q x) :=
  ((hp.imp hq).and (hq.imp hp)).congr' fun _ => iff_iff_implies_and_implies.symm

/-- Extend a definable predicate from an arbitrary subspace. -/
lemma extend_pred {q : Subtype p → Prop} (hq : SA k q) :
    ∃ q', SA k q' ∧ ∀ x : Subtype p, q x ↔ q' x.val := by
  obtain ⟨q',h,e⟩ := hq.raw.rename (fun x y => x.val = y) (by
    rintro _ ⟨c,hc,rfl⟩
    exact ⟨c,hc,fun _ _ => congrArg c⟩)
  exact ⟨q',h.sa,fun _ => e _ _ rfl⟩

@[sadef] lemma exists_proof {q : ∀ x, p x → Prop} (hp : SA k p)
    (hq : SA k (fun x : Subtype p => q x.1 x.2)) :
    SA k (fun x => ∃ h : p x, q x h) := by
  obtain ⟨q',hq',e⟩ := hq.extend_pred
  refine (hp.and hq').congr' fun x => ?_
  exact ⟨fun ⟨h,h'⟩ => ⟨h,(e ⟨x,h⟩).mpr h'⟩, fun ⟨h,h'⟩ => ⟨h,(e ⟨x,h⟩).mp h'⟩⟩

@[sadef 950] lemma forall_proof {q : ∀ x, p x → Prop} (hp : SA k p)
    (hq : SA k (fun x : Subtype p => q x.1 x.2)) :
    SA k (fun x => ∀ h : p x, q x h) :=
  (hp.exists_proof (q := fun x h => ¬ q x h) hq.not).not.congr' fun _ =>
    not_exists.trans (forall_congr' fun _ => not_not)

@[sadef] lemma real_exists {p : X → ℝ → Prop} (hp : SA k (fun t : X × ℝ => p t.1 t.2)) :
    SA k (fun x => ∃ y, p x y) :=
  hp.raw.ex.sa

end Logic

section Finite

variable {ι : Type*} {p : X → ι → Prop}

@[sadef 900] lemma forall_mem_finset {s : Finset ι} (hp : ∀ i ∈ s, SA k (fun x => p x i)) :
    SA k (fun x => ∀ i ∈ s, p x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true]
    exact prop_const
  | @insert i s _ ih =>
    have hi := hp i (Finset.mem_insert_self ..)
    exact (hi.and (ih fun j hj => hp j (Finset.mem_insert_of_mem hj))).congr'
      fun _ => by simp

@[sadef 900] lemma exists_mem_finset {s : Finset ι} (hp : ∀ i ∈ s, SA k (fun x => p x i)) :
    SA k (fun x => ∃ i ∈ s, p x i) :=
  (forall_mem_finset (p := fun x i => ¬ p x i) fun i hi => (hp i hi).not).not.congr'
    fun _ => by simp

@[sadef 850] lemma forall_finite [Finite ι] (hp : ∀ i, SA k (fun x => p x i)) :
    SA k (fun x => ∀ i, p x i) := by
  let := Fintype.ofFinite ι
  exact (forall_mem_finset (s := Finset.univ) (p := p) fun i _ => hp i).congr'
    fun _ => by simp

@[sadef 850] lemma exists_finite [Finite ι] (hp : ∀ i, SA k (fun x => p x i)) :
    SA k (fun x => ∃ i, p x i) :=
  (forall_finite (p := fun x i => ¬ p x i) fun i => (hp i).not).not.congr'
    fun _ => by simp

end Finite

attribute [sadef] real_eq

section Glue

/-- Check definability on each of a finite covering family of definable sets. -/
lemma glue {ι : Type*} [Finite ι] {f : X → Y} (s : ι → Set X)
    (cover : ∀ x, ∃ i, x ∈ s i)
    (hs : ∀ i, SA k (fun x => x ∈ s i))
    (hf : ∀ i, SA k (fun x : s i => f x)) :
    SA k f := by
  constructor
  intro c hc
  have hc' : ∀ i, SA k (fun x : s i => c (f x)) := fun i => by_coord.1 (hf i) hc
  have h : SA k (fun p : X × ℝ => ∃ i, ∃ _ : p.1 ∈ s i, c (f p.1) = p.2) := by
    apply exists_finite
    intro i
    apply exists_proof (by sadef)
    change SA k (fun p : {p : X × ℝ // p.1 ∈ s i} => c (f p.1.1) = p.1.2)
    apply real_eq _ (by sadef)
    exact (hc' i).comp (f := fun p : {p : X × ℝ // p.1 ∈ s i} => ⟨p.1.1,p.2⟩) (by sadef)
  exact (h.congr' fun p => by
    constructor
    · rintro ⟨_,_,h⟩; exact h
    · obtain ⟨i,hi⟩ := cover p.1
      exact fun e => ⟨i,hi,e⟩).raw

variable {p : X → Prop}

lemma split {f : X → Y} (hp : SA k p)
    (hy : SA k (fun x : Subtype p => f x))
    (hn : SA k (fun x : {x // ¬ p x} => f x)) :
    SA k f := by
  apply glue (fun b : Bool => cond b {x | p x} {x | ¬ p x})
  · exact fun x => (em (p x)).elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
  · rintro (_|_)
    · exact hp.not
    · exact hp
  · rintro (_|_)
    · exact hn
    · exact hy

@[sadef] lemma dite {f : ∀ x, p x → Y} {g : ∀ x, ¬ p x → Y} [DecidablePred p]
    (hp : SA k p)
    (hf : SA k (fun x : Subtype p => f x.1 x.2))
    (hg : SA k (fun x : {x // ¬ p x} => g x.1 x.2)) :
    SA k (fun x => dite (p x) (f x) (g x)) :=
  hp.split
    (hf.congr fun x => (dite_eq_left x.property).symm)
    (hg.congr fun x => (dite_eq_right x.property).symm)

@[sadef] lemma ite {f g : X → Y} [DecidablePred p]
    (hp : SA k p) (hf : SA k f) (hg : SA k g) :
    SA k (fun x => if p x then f x else g x) :=
  hp.dite (f := fun x _ => f x) (g := fun x _ => g x) (by sadef) (by sadef)

end Glue

@[sadef] lemma fin_cons {n : ℕ} {Y : Fin (n+1) → Type*} [∀ i, SACoord (Y i)]
    {f : X → Y 0} {g : X → ∀ i : Fin n, Y i.succ} (hf : SA k f) (hg : SA k g) :
    SA k (fun x => Fin.cons (α := Y) (f x) (g x)) := by
  apply pi
  intro i
  cases i using Fin.cases
  · exact hf
  · simpa only [Fin.cons_succ] using hg.app _

private lemma tuple_exists {n : ℕ} {p : X → (Fin n → ℝ) → Prop}
    (hp : SA k (fun t : X × _ => p t.1 t.2)) :
    SA k (fun x => ∃ y, p x y) := by
  induction n with
  | zero =>
    have h : SA k (fun x => p x (fun _ => 0)) := by sadef
    exact h.congr' fun _ =>
      ⟨fun h => ⟨_,h⟩, fun ⟨y,hy⟩ => (Subsingleton.elim y (fun _ => 0)) ▸ hy⟩
  | succ n ih =>
    have h : SA k (fun x => ∃ y : Fin n → ℝ, ∃ t : ℝ, p x (Fin.cons t y)) := by
      apply ih
      sadef
    refine h.congr' fun x => ⟨fun ⟨_,_,h⟩ => ⟨_,h⟩, fun ⟨y,hy⟩ => ?_⟩
    exact ⟨Fin.tail y,y 0, (Fin.cons_self_tail y).symm ▸ hy⟩

section Object

variable [SAObject k Y]

@[sadef 800] lemma ex {p : X → Y → Prop} (hp : SA k (fun t : X × Y => p t.1 t.2)) :
    SA k (fun x => ∃ y, p x y) := by
  obtain ⟨n,s,e,hs,_,he⟩ := SAObject.exists_equiv (k := k) (X := Y)
  have h : SA k (fun x => ∃ t, ∃ ht : t ∈ s, p x (e.symm ⟨t,ht⟩)) := by
    apply tuple_exists
    sadef
  refine h.congr' fun x => ⟨fun ⟨_,_,h⟩ => ⟨_,h⟩, fun ⟨y,hy⟩ => ?_⟩
  exact ⟨(e y).1, (e y).2, (e.symm_apply_apply y).symm ▸ hy⟩

@[sadef 800] lemma all {p : X → Y → Prop} (hp : SA k (fun t : X × Y => p t.1 t.2)) :
    SA k (fun x => ∀ y, p x y) :=
  (ex (p := fun x y => ¬ p x y) hp.not).not.congr' fun _ => by simp

@[sadef 800] lemma eq {f g : X → Y} (hf : SA k f) (hg : SA k g) :
    SA k (fun x => f x = g x) := by
  obtain ⟨n,s,e,_,he,_⟩ := SAObject.exists_equiv (k := k) (X := Y)
  have h : SA k (fun x => ∀ i, (e (f x)).1 i = (e (g x)).1 i) := by sadef
  exact h.congr' fun _ => ⟨fun h => e.injective (Subtype.ext (funext h)), fun h _ => by rw [h]⟩

/-- Prove a function definable by giving a predicate satisfied exactly by
its value(s). -/
lemma of_unique {f : X → Y} {p : X → Y → Prop}
    (hp : SA k (fun t : X × Y => p t.1 t.2))
    (ok : ∀ x, p x (f x)) (uniq : ∀ x y, p x y → f x = y) : SA k f := by
  constructor
  intro c hc
  have hc : SA k c := of_coord hc
  have h : SA k (fun t : X × ℝ => ∃ y, p t.1 y ∧ c y = t.2) := by sadef
  exact (h.congr' fun t =>
    ⟨fun ⟨y,hy,e⟩ => by rw [uniq _ y hy]; exact e, fun e => ⟨_,ok _,e⟩⟩).raw

lemma of_iff {f : X → Y} (p : X → Y → Prop)
    (hp : SA k (fun t : X × Y => p t.1 t.2))
    (h : ∀ x y, f x = y ↔ p x y) : SA k f :=
  of_unique hp (fun _ => (h _ _).mp rfl) fun _ _ => (h _ _).mpr

lemma graph_iff {f : X → Y} : SA k f ↔ SA k (fun t : X × Y => f t.1 = t.2) :=
  ⟨fun _ => by sadef,
    fun h => of_unique (p := fun x y => f x = y) h (fun _ => rfl) fun _ _ p => p⟩

end Object

lemma range [SAObject k X] [SAObject k Y] {f : X → Y} (hf : SA k f) :
    SA k (fun y => y ∈ Set.range f) := by sadef

lemma equiv_symm [SAObject k X] [SAObject k Y] {e : X ≃ Y} (h : SA k e) :
    SA k e.symm :=
  of_iff (fun y x => y = e x) (by sadef) fun _ _ => e.symm_apply_eq

end SA

namespace SAObject

lemma of_equiv [SAObject k Y] (e : X ≃ Y) (h : SA k e) (h' : SA k e.symm) :
    SAObject k X := by
  obtain ⟨n,s,f,hs,hf,hf'⟩ := exists_equiv (k := k) (X := Y)
  exact ⟨n,s,e.trans f,hs,hf.comp h,h'.comp hf'⟩

lemma of_subtype [SAObject k Y] (p : Y → Prop) (hp : SA k p)
    (e : X ≃ Subtype p) (he : SA k e) (he' : SA k e.symm) :
    SAObject k X := by
  obtain ⟨n,s,f,hs,hf,hf'⟩ := exists_equiv (k := k) (X := Y)
  let t : Set (Fin n → ℝ) := {x | ∃ h : x ∈ s, p (f.symm ⟨x,h⟩)}
  let et : Subtype p ≃ t := {
    toFun y := ⟨(f y.1).1, (f y.1).2, by simpa using y.2⟩
    invFun x := ⟨f.symm ⟨x.1,x.2.choose⟩, x.2.choose_spec⟩
    left_inv y := Subtype.ext (f.symm_apply_apply _)
    right_inv x := Subtype.ext (congrArg (fun x : s => x.1) (f.apply_symm_apply _)) }
  refine ⟨n,t,e.trans et,?_,?_,?_⟩
  · show SA k (fun x => ∃ h : x ∈ s, p (f.symm ⟨x,h⟩))
    sadef
  · apply SA.subtype_iff.mpr
    show SA k (fun x => (f (e x).1).1)
    sadef
  · apply he'.comp
    apply SA.subtype_iff.mpr
    show SA k (fun x : t => f.symm ⟨x.1,x.2.choose⟩)
    sadef

lemma subtype [SAObject k X] {p : X → Prop} (hp : SA k p) :
    SAObject k (Subtype p) :=
  of_subtype p hp (.refl _) SA.self SA.self

lemma mono {l : Set ℝ} (h : SAObject k X) (hkl : k ⊆ l) : SAObject l X := by
  obtain ⟨n,s,f,hs,hf,hf'⟩ := h.exists_equiv
  exact ⟨n,s,f,hs.mono hkl,hf.mono hkl,hf'.mono hkl⟩

local instance tuple {n : ℕ} : SAObject k (Fin n → ℝ) :=
  ⟨n,Set.univ,(Equiv.Set.univ _).symm,SA.prop_const,
    SA.subtype_iff.mpr SA.self, SA.self.val⟩

variable {ι : Type*}

local instance pi_real [Finite ι] : SAObject k (ι → ℝ) :=
  of_equiv (Equiv.arrowCongr (Finite.equivFin ι) (.refl _))
    (SA.pi fun _ => SA.self.app _) (SA.pi fun _ => SA.self.app _)

instance real : SAObject k ℝ :=
  of_equiv (Equiv.funUnique Unit ℝ).symm (SA.pi fun _ => SA.self) (SA.self.app _)

instance pi [Finite ι] {X : ι → Type*} [∀ i, SACoord (X i)] [∀ i, SAObject k (X i)] :
    SAObject k (∀ i, X i) := by
  choose n s e hs he he' using fun i => exists_equiv (k := k) (X := X i)
  let p := fun t : (Σ i, Fin (n i)) → ℝ => ∀ i, (fun j => t ⟨i,j⟩) ∈ s i
  let f : (∀ i, X i) ≃ Subtype p := {
    toFun x := ⟨fun u => ((e u.1) (x u.1)).1 u.2, fun i => ((e i) (x i)).2⟩
    invFun t i := (e i).symm ⟨fun j => t.1 ⟨i,j⟩, t.2 i⟩
    left_inv x := funext fun i => (e i).symm_apply_apply (x i)
    right_inv t := by
      apply Subtype.ext
      funext u
      exact congrArg (fun x : s u.1 => x.1 u.2)
        ((e u.1).apply_symm_apply ⟨_, t.2 u.1⟩)
  }
  refine of_subtype p ?_ f ?_ ?_
  · unfold p; sadef
  · apply SA.subtype_iff.mpr
    show SA k (fun (x : ∀ i, X i) (u : Σ i, Fin (n i)) => ((e u.1) (x u.1)).1 u.2)
    sadef
  · show SA k (fun t : Subtype p => fun i => (e i).symm ⟨fun j => t.1 ⟨i,j⟩, t.2 i⟩)
    sadef

instance prod [SAObject k X] [SAObject k Y] : SAObject k (X × Y) := by
  obtain ⟨m,s,e,hs,he,he'⟩ := exists_equiv (k := k) (X := X)
  obtain ⟨n,t,d,ht,hd,hd'⟩ := exists_equiv (k := k) (X := Y)
  let p := fun z : (Fin m ⊕ Fin n) → ℝ =>
    (fun i => z (.inl i)) ∈ s ∧ (fun i => z (.inr i)) ∈ t
  let f : X × Y ≃ Subtype p := {
    toFun x := ⟨Sum.elim (e x.1).1 (d x.2).1, (e x.1).2, (d x.2).2⟩
    invFun z :=
      (e.symm ⟨fun i => z.1 (.inl i), z.2.1⟩, d.symm ⟨fun i => z.1 (.inr i), z.2.2⟩)
    left_inv x := Prod.ext (e.symm_apply_apply x.1) (d.symm_apply_apply x.2)
    right_inv z := by
      apply Subtype.ext
      funext i
      cases i <;> simp
  }
  refine of_subtype p (by unfold p; sadef) f ?_ ?_
  · apply SA.subtype_iff.mpr
    apply SA.pi
    rintro (i|i)
    · exact (he.comp SA.self.fst).val.app i
    · exact (hd.comp SA.self.snd).val.app i
  · change SA k (fun z : Subtype p =>
      (e.symm ⟨fun i => z.1 (.inl i), z.2.1⟩, d.symm ⟨fun i => z.1 (.inr i), z.2.2⟩))
    sadef

instance prop : SAObject k Prop := by
  classical
  let e : Prop ≃ {x : ℝ // x = 1 ∨ x = 0} := {
    toFun p := ⟨if p then 1 else 0, by split <;> simp⟩
    invFun x := x.1 = 1
    left_inv p := by simp
    right_inv x := by
      rcases x with ⟨_, rfl|rfl⟩ <;> simp
  }
  refine of_subtype _ ?_ e ?_ ?_
  · sadef
  · exact SA.subtype_iff.mpr (SA.of_coord rfl)
  · exact SA.real_eq SA.self.val SA.real_one

universe u
instance punit : SAObject k PUnit.{u+1} :=
  of_equiv (Equiv.ofUnique _ (Empty → ℝ))
    (SA.pi (by rintro ⟨⟩)) SA.punit

end SAObject

namespace SA
section Subtype

variable [SAObject k Y] {s : Y → Prop}

/-- Lower priority rules avoid a subtype `SAObject` instance. -/
@[sadef 50] lemma exists_subtype {p : X → Subtype s → Prop} (hs : SA k s)
    (hp : SA k (fun t : X × Subtype s => p t.1 t.2)) :
    SA k (fun x => ∃ y, p x y) :=
  let := SAObject.subtype hs
  ex hp

@[sadef 50] lemma forall_subtype {p : X → Subtype s → Prop} (hs : SA k s)
    (hp : SA k (fun t : X × Subtype s => p t.1 t.2)) :
    SA k (fun x => ∀ y, p x y) :=
  let := SAObject.subtype hs
  all hp

@[sadef 50] lemma eq_subtype {f g : X → Subtype s} (hf : SA k f) (hg : SA k g) :
    SA k (fun x => f x = g x) :=
  (hf.val.eq hg.val).congr' fun _ => Subtype.ext_iff.symm

end Subtype
end SA

namespace SASpace

open Topology

variable [TopologicalSpace X] [TopologicalSpace Y] {ι : Type*}

/-- Low-priority forgetful instance. -/
instance (priority := 100) object [SASpace k X] : SAObject k X := by
  obtain ⟨n,s,e,hs,he,he'⟩ := exists_homeomorph (k := k) (X := X)
  exact ⟨n,s,e.toEquiv,hs,he,he'⟩

lemma mono {l : Set ℝ} (h : SASpace k X) (hkl : k ⊆ l) : SASpace l X := by
  obtain ⟨n,s,e,hs,he,he'⟩ := h.exists_homeomorph
  exact ⟨n,s,e,hs.mono hkl,he.mono hkl,he'.mono hkl⟩

lemma exists_embedding (k : Set ℝ) (X : Type*) [SACoord X] [TopologicalSpace X]
    [SASpace k X] :
    ∃ (n : ℕ) (f : X → Fin n → ℝ), SA k f ∧ IsEmbedding f := by
  obtain ⟨n,s,e,_,he,_⟩ := exists_homeomorph (k := k) (X := X)
  exact ⟨n,_,he.val, IsEmbedding.subtypeVal.comp e.isEmbedding⟩

lemma of_tuple [SAObject k X] {n : ℕ} {f : X → Fin n → ℝ}
    (hf : SA k f) (h : IsEmbedding f) : SASpace k X := by
  have hs := hf.range
  let : SAObject k (Set.range f) := SAObject.subtype hs
  have he : SA k h.toHomeomorph.toEquiv := SA.subtype_iff.mpr hf
  exact ⟨n, _, h.toHomeomorph, hs, he, he.equiv_symm⟩

lemma of_embedding [SAObject k X] [SASpace k Y] {f : X → Y}
    (hf : SA k f) (h : IsEmbedding f) : SASpace k X := by
  obtain ⟨n,g,hg,eg⟩ := exists_embedding k Y
  exact of_tuple (hg.comp hf) (eg.comp h)

lemma subtype [SASpace k X] {p : X → Prop} (hp : SA k p) : SASpace k (Subtype p) :=
  let := SAObject.subtype hp
  of_embedding SA.self.val IsEmbedding.subtypeVal

lemma of_homeomorph [SASpace k Y] (e : X ≃ₜ Y)
    (he : SA k e) (he' : SA k e.symm) : SASpace k X :=
  let := SAObject.of_equiv e.toEquiv he he'
  of_embedding he e.isEmbedding

local instance [Finite ι] : SASpace k (ι → ℝ) :=
  let e := Homeomorph.piCongrLeft (Y := fun _ => ℝ) (Finite.equivFin ι).symm
  of_tuple (SA.pi fun _ => SA.self.app _) e.symm.isEmbedding

instance real : SASpace k ℝ :=
  of_embedding (SA.pi fun _ => SA.self) (Homeomorph.funUnique Unit ℝ).symm.isEmbedding

instance prod [SASpace k X] [SASpace k Y] : SASpace k (X × Y) := by
  obtain ⟨m,f,hf,ef⟩ := exists_embedding k X
  obtain ⟨n,g,hg,eg⟩ := exists_embedding k Y
  have h := Homeomorph.sumArrowHomeomorphProdArrow.symm.isEmbedding.comp (ef.prodMap eg)
  refine of_embedding ?_ h
  apply SA.pi
  rintro (i|i)
  · exact (hf.comp SA.self.fst).app i
  · exact (hg.comp SA.self.snd).app i

instance pi [Finite ι] {X : ι → Type*} [∀ i, SACoord (X i)] [∀ i, TopologicalSpace (X i)]
    [∀ i, SASpace k (X i)] : SASpace k (∀ i, X i) := by
  choose n f hf ef using fun i => exists_embedding k (X i)
  have e :
      IsEmbedding (fun x : ∀ i, Fin (n i) → ℝ => fun j : Σ i, Fin (n i) => x j.1 j.2) :=
    .of_leftInverse (f := fun x i j => x ⟨i,j⟩) (fun _ => rfl)
      (by fun_prop) (by fun_prop)
  refine of_embedding ?_ (e.comp (.piMap ef))
  exact SA.pi fun j => ((hf j.1).comp (SA.self.app j.1)).app j.2

universe u
instance punit : SASpace k PUnit.{u+1} :=
  of_embedding (f := fun _ => (0:ℝ)) SA.real_zero
    (.of_leftInverse (f := fun _ => ⟨⟩) (fun _ => rfl) continuous_const continuous_const)

end SASpace

end OAI.NumberTheory.Transcendence.Geo
