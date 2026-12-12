module

public import OAI.NumberTheory.Transcendence.Deep.Comonad.Geom
public import Mathlib.Data.Set.Finite.Basic

/-!
# Finite products and predicates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Site.G

variable {S : Site} {A : S.pt → Type*} {p : S.pt}
variable {ι : Type*} {P : ι → ∀ q, A q → Prop}

theorem pred_true (a : G A p) : Pred (fun _ _ => True) a := by
  induction a using inductionOn
  exact pred_germ _ (by simp)

theorem pred_forall_mem_iff {s : Set ι} (hs : s.Finite) (a : G A p) :
    Pred (fun q x => ∀ i ∈ s, P i q x) a ↔ ∀ i ∈ s, Pred (P i) a := by
  refine ⟨fun h i hi => h.mono (fun _ _ hh => hh _ hi), ?_⟩
  induction s, hs using Set.Finite.induction_on with
  | empty => simp [pred_true]
  | @insert i s _ _ ih =>
    simp
    exact fun hi hs => hi.and (ih hs)

theorem pred_forall_iff [Finite ι] (a : G A p) :
    Pred (fun q x => ∀ i, P i q x) a ↔ ∀ i, Pred (P i) a := by
  simpa using pred_forall_mem_iff (P := P) Set.finite_univ a

variable {B : ι → S.pt → Type*}

/-- Represent a finite family of germs at the same plot. -/
theorem exists_common {s : Set ι} (hs : s.Finite) (a : ∀ i, G (B i) p) :
    ∃ (U : S.Obj) (x : S.ptOver U p), ∀ i ∈ s, ∃ t, germ t x = a i := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    obtain ⟨U, ⟨x⟩⟩ := S.inhabited p
    exact ⟨U, x, by simp⟩
  | @insert i s _ _ ih =>
    obtain ⟨U, x, h⟩ := ih
    obtain ⟨V, v, y, e⟩ : ∃ V v, ∃ (y : S.ptOver V p), germ v y = a i := by
      induction a i using inductionOn
      exact ⟨_, _, _, rfl⟩
    obtain ⟨W, w, f, g, rfl, rfl⟩ := S.refine_pair x y
    refine ⟨W, w, ?_⟩
    rintro j (rfl|hj)
    · exact ⟨_, (germ_res v g w).trans e⟩
    · obtain ⟨t, ht⟩ := h j hj
      exact ⟨_, (germ_res t f w).trans ht⟩

def split (a : G (fun q => ∀ i, B i q) p) (i : ι) : G (B i) p :=
  map (fun _ x => x i) a

variable [Finite ι]

@[elab_as_elim] theorem inductionOnPi {F : (∀ i, G (B i) p) → Prop}
    (a : ∀ i, G (B i) p)
    (of_germ : ∀ (U : S.Obj) (s : ∀ i, S.Fam (B i) U) (x : S.ptOver U p),
      F (fun i => germ (s i) x)) : F a := by
  obtain ⟨U, x, h⟩ := exists_common Set.finite_univ a
  obtain ⟨t, e⟩ := Classical.axiom_of_choice (fun i => h i (Set.mem_univ _))
  exact funext e ▸ of_germ U t x

def splitEquiv : G (fun q => ∀ i, B i q) p ≃ (∀ i, G (B i) p) :=
  Equiv.ofBijective split <| by
    constructor
    · intro a b e
      have h : Pred (fun q (x : (∀ i, B i q) × (∀ i, B i q)) => ∀ i, x.1 i = x.2 i) (pair a b) := by
        rw [pred_forall_iff]
        intro i
        rw [pred_eq_iff]
        induction a, b using inductionOn₂
        rw [pair_germ]
        exact congrFun e i
      have h' := h.mono (fun _ _ => funext)
      rw [pred_eq_iff] at h'
      induction a, b using inductionOn₂
      rw [pair_germ] at h'; exact h'
    · intro a
      induction a using inductionOnPi with | _ U s x =>
      exact ⟨germ (fun q y i => s i q y) x, rfl⟩

def bundle (a : ∀ i, G (B i) p) : G (fun q => ∀ i, B i q) p :=
  splitEquiv.symm a

@[simp] theorem split_bundle (a : ∀ i, G (B i) p) : split (bundle a) = a :=
  splitEquiv.apply_symm_apply ..

@[simp] theorem bundle_split (a : G (fun q => ∀ i, B i q) p) : bundle (split a) = a :=
  splitEquiv.symm_apply_apply ..

@[simp] theorem bundle_germ {U : S.Obj} (s : ∀ i, S.Fam (B i) U) (x : S.ptOver U p) :
    bundle (fun i => germ (s i) x) = germ (fun q y i => s i q y) x :=
  bundle_split (B := B) (germ (fun q y i => s i q y) x)

@[simp] theorem extract_bundle (a : ∀ i, G (B i) p) (i : ι) :
    (bundle a).extract i = (a i).extract := by
  induction a using inductionOnPi; simp

theorem dup_bundle (a : ∀ i, G (B i) p) :
    (bundle a).dup = map (fun _ => bundle) (bundle (fun i => (a i).dup)) := by
  induction a using inductionOnPi; simp

theorem gMap_bundle {T : Site} (f : Geom T S) (q : T.pt)
    (a : ∀ i, G (B i) (f q)) :
    f.gMap (bundle a) = bundle (fun i => f.gMap (a i)) := by
  induction a using inductionOnPi with | _ U s x =>
  obtain ⟨_, _, u, hu, rfl⟩ := (f.over U).exists_good x
  simp [f.gMap_germ_good _ hu]

end OAI.NumberTheory.Transcendence.Site.G

namespace OAI.NumberTheory.Transcendence.Sheets
open Site (G)
open CategoryTheory

variable {S : Site} {A : S.pt → Type*} {B : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B}
variable {P Q : ∀ p, A p → Prop}

/-- A predicate on the stalks defines a subsheaf. -/
def Open (a : Sheets A) (P : ∀ p, A p → Prop) : Prop :=
  ∀ ⦃U : S.Obj⦄ ⦃s : S.Fam A U⦄, a.Good s → ∀ ⦃p : S.pt⦄ (x : S.ptOver U p),
    P p (s p x) → ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U),
      S.map i p y = x ∧ ∀ q z, P q (s q (S.map i q z))

theorem open_iff_coact (a : Sheets A) (P : ∀ p, A p → Prop) :
    a.Open P ↔ ∀ p x, P p x → G.Pred P (a.coact p x) := by
  constructor
  · intro h p x hx
    obtain ⟨_, y, s, e, hs, rfl⟩ := a.coact_repr p x
    rw [e, G.pred_germ_iff]
    exact h hs y hx
  · intro h _ _ hs _ x hx
    rw [← G.pred_germ_iff, ← a.coact_good hs]
    exact h _ _ hx

theorem Open.coact (h : a.Open P) {p : S.pt} {x : A p} (hx : P p x) :
    G.Pred P (a.coact p x) := (a.open_iff_coact _).1 h p x hx

theorem open_true (a : Sheets A) : a.Open (fun _ _ => True) :=
  (a.open_iff_coact _).2 (fun _ _ _ => G.pred_true _)

theorem open_false (a : Sheets A) : a.Open (fun _ _ => False) :=
  (a.open_iff_coact _).2 (fun _ _ => False.elim)

theorem Open.and (hp : a.Open P) (hq : a.Open Q) :
    a.Open (fun p x => P p x ∧ Q p x) :=
  (a.open_iff_coact _).2 (fun _ _ h => (hp.coact h.1).and (hq.coact h.2))

theorem open_forall {ι : Type*} [Finite ι] {P : ι → ∀ p, A p → Prop}
    (hp : ∀ i, a.Open (P i)) : a.Open (fun p x => ∀ i, P i p x) :=
  (a.open_iff_coact _).2 (fun _ _ h =>
    (G.pred_forall_iff _).2 (fun i => (hp i).coact (h i)))

theorem Open.or (hp : a.Open P) (hq : a.Open Q) :
    a.Open (fun p x => P p x ∨ Q p x) :=
  (a.open_iff_coact _).2 (fun _ _ h => h.elim
    (fun l => (hp.coact l).mono (fun _ _ => Or.inl))
    (fun r => (hq.coact r).mono (fun _ _ => Or.inr)))

theorem open_exists {ι : Sort*} {P : ι → ∀ p, A p → Prop}
    (hp : ∀ i, a.Open (P i)) : a.Open (fun p x => ∃ i, P i p x) :=
  (a.open_iff_coact _).2 (fun _ _ ⟨i, h⟩ =>
    ((hp i).coact h).mono (fun _ _ h => ⟨i, h⟩))

theorem Open.congr (hp : a.Open P) (e : ∀ p x, P p x ↔ Q p x) : a.Open Q :=
  show a.Open Q from (show P = Q from funext fun p => funext fun x => propext (e p x)) ▸ hp

theorem Open.preimage (hp : a.Open P) {f : ∀ p, B p → A p} (hf : b.Map a f) :
    b.Open (fun p x => P p (f p x)) := by
  intro _ _ hs _ x hx
  exact hp (hf hs) x hx

theorem Open.image (hp : a.Open P) {f : ∀ p, A p → B p} (hf : a.Map b f) :
    b.Open (fun p y => ∃ x, P p x ∧ f p x = y) := by
  rw [open_iff_coact]
  rintro p _ ⟨x, hx, rfl⟩
  rw [hf.coact]
  exact (hp.coact hx).map (fun _ u h => ⟨u, h, rfl⟩)

theorem Map.open_range {f : ∀ p, A p → B p} (hf : a.Map b f) :
    b.Open (fun p y => ∃ x, f p x = y) := by
  simpa using a.open_true.image hf

theorem Map.open_equal {f g : ∀ p, A p → B p} (hf : a.Map b f) (hg : a.Map b g) :
    a.Open (fun p x => f p x = g p x) := by
  intro _ _ hs _ x h
  exact b.local_eq (hf hs) (hg hs) x h

theorem Open.pull {T : Site} (hp : a.Open P) (f : Geom T S) :
    (f.pullSheets a).Open (fun p => P (f p)) := by
  rw [open_iff_coact]
  intro p x hx
  rw [Geom.coact_pull]
  exact f.gMap_pred (hp.coact hx)

/-- Sheaf induced on a family by an injection with open range. -/
def induceOpen (a : Sheets A) (i : ∀ p, B p → A p)
    (hi : ∀ p, Function.Injective (i p))
    (ho : a.Open (fun p y => ∃ x, i p x = y)) : Sheets B where
  Good s := a.Good (fun p x => i p (s p x))
  res f _ hs := a.res f hs
  locality h := a.locality h
  exists_good := by
    intro p x
    obtain ⟨U, u, s, hs, e⟩ := a.exists_good (i p x)
    obtain ⟨V, v, j, rfl, h⟩ := ho hs u ⟨x, e.symm⟩
    obtain ⟨t, ht⟩ := Classical.axiom_of_choice (fun q => Classical.axiom_of_choice (h q))
    refine ⟨V, v, t, ?_, hi p ((ht ..).trans e)⟩
    exact (hs.res j).congr (fun q y => (ht q y).symm)
  local_eq hs ht p x h := by
    obtain ⟨V, v, j, e, f⟩ := a.local_eq hs ht x (congrArg (i p) h)
    exact ⟨V, v, j, e, fun q y => hi q (f q y)⟩

theorem map_induceOpen (a : Sheets A) (i : ∀ p, B p → A p)
    (hi : ∀ p, Function.Injective (i p))
    (ho : a.Open (fun p y => ∃ x, i p x = y)) :
    (a.induceOpen i hi ho).Map a i := fun _ _ h => h

theorem Map.eq_induceOpen {i : ∀ p, B p → A p} (h : b.Map a i)
    (hi : ∀ p, Function.Injective (i p)) :
    b = a.induceOpen i hi h.open_range :=
  eq_of_le (fun _ _ hs => h hs)

theorem pull_induceOpen {T : Site} (f : Geom T S)
    (a : Sheets A) (i : ∀ p, B p → A p)
    (hi : ∀ p, Function.Injective (i p))
    (ho : a.Open (fun p y => ∃ x, i p x = y)) :
    f.pullSheets (a.induceOpen i hi ho) =
      (f.pullSheets a).induceOpen (fun p => i (f p)) (fun p => hi (f p)) (ho.pull f) :=
  (f.pull_map (a.map_induceOpen i hi ho)).eq_induceOpen _

def Open.sub (hp : a.Open P) : Sheets (fun p => Subtype (P p)) :=
  a.induceOpen (fun _ => Subtype.val) (fun _ => Subtype.val_injective)
    (hp.congr (by simp))

theorem Open.map_val (hp : a.Open P) : hp.sub.Map a (fun _ => Subtype.val) :=
  fun _ _ h => h

theorem Open.pull_sub {T : Site} (hp : a.Open P) (f : Geom T S) :
    f.pullSheets hp.sub = (hp.pull f).sub := pull_induceOpen ..

end OAI.NumberTheory.Transcendence.Sheets
