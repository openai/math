module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Basic

/-!
# Quotient sheaves

Descent of morphisms/operations along surjections. Construction of a quotient
sheaf, given stalkwise quotient maps whose kernel pairs are open.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Sheets

open CategoryTheory

variable {S : Site}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {A' : S.pt → Type*} {B' : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {a' : Sheets A'} {b' : Sheets B'}
variable {f : ∀ p, A p → B p}

/-- Stalkwise surjective morphisms are locally surjective.
Here we need just a preimage of the given value. -/
theorem Map.local_lift (hf : a.Map b f)
    {U : S.Obj} {s : S.Fam B U} (hs : b.Good s)
    {p : S.pt} {x : S.ptOver U p} {v : A p} (h : f p v = s p x) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ t : S.Fam A V, a.Good t ∧ t p y = v ∧
        ∀ q z, f q (t q z) = s q (S.map i q z) := by
  obtain ⟨V, y, i, rfl, t, ht, rfl⟩ := a.exists_good_over x v
  obtain ⟨W, z, j, rfl, e⟩ := b.local_eq (hf ht) (hs.res i) y h
  exact ⟨W, z, j ≫ i, S.map_comp .., _, ht.res j, rfl, by simpa using e⟩

theorem Map.local_surj (hf : a.Map b f) (hsurj : ∀ p, Function.Surjective (f p))
    {U : S.Obj} {s : S.Fam B U} (hs : b.Good s) {p : S.pt} (x : S.ptOver U p) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ t : S.Fam A V, a.Good t ∧
        ∀ q z, f q (t q z) = s q (S.map i q z) := by
  obtain ⟨v, hv⟩ := hsurj p (s p x)
  obtain ⟨V, y, i, rfl, t, ht, -, e⟩ := hf.local_lift hs hv
  exact ⟨V, y, i, rfl, t, ht, e⟩

/-- A function on the stalks of `b` is a morphism if its composite with a surjection is. -/
theorem Map.of_surjective (hf : a.Map b f) (hsurj : ∀ p, Function.Surjective (f p))
    {g : ∀ p, B p → C p} (h : a.Map c (fun p x => g p (f p x))) :
    b.Map c g := by
  intro U s hs
  refine c.locality fun p x => ?_
  obtain ⟨V, y, i, rfl, t, ht, e⟩ := hf.local_surj hsurj hs x
  exact ⟨V, y, i, rfl, (h ht).congr (fun q z => congrArg (g q) (e q z))⟩

theorem Map₂.of_surjective (hf : a.Map b f) (hsurj : ∀ p, Function.Surjective (f p))
    {f' : ∀ p, A' p → B' p} (hf' : a'.Map b' f') (hsurj' : ∀ p, Function.Surjective (f' p))
    {g : ∀ p, B p → B' p → C p}
    (h : a.Map₂ a' c (fun p x y => g p (f p x) (f' p y))) :
    b.Map₂ b' c g := by
  intro U s s' hs hs'
  refine c.locality fun p x => ?_
  obtain ⟨V, y, i, rfl, t, ht, e⟩ := hf.local_surj hsurj hs x
  obtain ⟨W, z, j, rfl, t', ht', e'⟩ := hf'.local_surj hsurj' (hs'.res i) y
  exact ⟨W, z, j ≫ i, S.map_comp .., (h (ht.res j) ht').congr (fun q z => by
    simp only [e, e', S.map_comp])⟩

/-- Operations descend along a quotient on which they're well-defined. -/
theorem Map.additive_of_surjective [∀ p, AddCommGroup (A p)] [∀ p, AddCommGroup (B p)]
    [ha : a.Additive] (f : ∀ p, A p →+ B p) (hf : a.Map b (fun p => f p))
    (hsurj : ∀ p, Function.Surjective (f p)) : b.Additive where
  zero U := (hf (ha.zero U)).congr fun _ _ => map_zero _
  add := Map₂.of_surjective hf hsurj hf hsurj
    (fun _ _ _ hs ht => (hf (ha.add hs ht)).congr fun _ _ => map_add _ _ _)
  neg := Map.of_surjective hf hsurj
    (fun _ _ hs => (hf (ha.neg hs)).congr fun _ _ => map_neg _ _)

/-- Kernel pair open: sections agreeing at one point under `f` agree locally under `f`. -/
def KernelPairOpen (a : Sheets A) (f : ∀ p, A p → B p) : Prop :=
  ∀ ⦃U : S.Obj⦄ ⦃s t : S.Fam A U⦄, a.Good s → a.Good t →
    ∀ ⦃p : S.pt⦄ (x : S.ptOver U p), f p (s p x) = f p (t p x) →
      ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
        ∀ q z, f q (s q (S.map i q z)) = f q (t q (S.map i q z))

theorem Map.kernelPairOpen (hf : a.Map b f) : a.KernelPairOpen f :=
  fun _ _ _ hs ht _ x h => b.local_eq (hf hs) (hf ht) x h

def quotientBasis (a : Sheets A) (f : ∀ p, A p → B p)
    (hf : a.KernelPairOpen f) (hsurj : ∀ p, Function.Surjective (f p)) :
    Basis B where
  Basic {U} s := ∃ t : S.Fam A U, a.Good t ∧ s = fun p x => f p (t p x)
  res := by
    rintro _ _ i _ ⟨_, ht, rfl⟩
    exact ⟨_, ht.res i, rfl⟩
  exists_basic {p} v := by
    obtain ⟨w, rfl⟩ := hsurj p v
    obtain ⟨U, x, t, ht, rfl⟩ := a.exists_good w
    exact ⟨U, x, _, ⟨_, ht, rfl⟩, rfl⟩
  local_eq := by rintro _ _ _ ⟨_, hs, rfl⟩ ⟨_, ht, rfl⟩; exact fun x => hf hs ht x

/-- Give a stalkwise quotient its sheaf structure. -/
def quotient (a : Sheets A) (f : ∀ p, A p → B p)
    (hf : a.KernelPairOpen f) (hsurj : ∀ p, Function.Surjective (f p)) : Sheets B :=
  (a.quotientBasis f hf hsurj).generate

theorem map_quotient (hf : a.KernelPairOpen f) (hsurj : ∀ p, Function.Surjective (f p)) :
    a.Map (a.quotient f hf hsurj) f :=
  fun _ _ hs => (a.quotientBasis f hf hsurj).good ⟨_, hs, rfl⟩

theorem quotient_eq_of_map (hf : a.KernelPairOpen f)
    (hsurj : ∀ p, Function.Surjective (f p)) (h : a.Map b f) :
    a.quotient f hf hsurj = b :=
  eq_of_le (Map.of_surjective (map_quotient hf hsurj) hsurj h)

end OAI.NumberTheory.Transcendence.Sheets
