module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Primitives

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
variable {I : Obj.{u}}

attribute [rich] IsInternal.pair_internal

/- Reindexed primitive contexts. -/
variable {D : I → Obj.{v}}

@[rich] theorem IsInternal.boxed_slot_pullback (h : IsInternal D)
    {J : Obj} {r : J → Extend D} (hr : IsInternal r) :
    Boxed (fun j => h.slot (r j)) :=
  h.boxed_slot.pull hr

@[rich] theorem IsInternal.index_pullback (h : IsInternal D)
    {J : Obj} {r : J → Extend D} (hr : IsInternal r) :
    IsInternal (fun j => Extend.index (D := D) (r j)) :=
  h.index_internal.comp hr

namespace Boxed
variable {E : I → Obj}
variable {f : ∀ i, D i → E i}

/-- Packing functions in families. -/
theorem packed_exists (hD : IsInternal D) (hE : IsInternal E)
    (hf : Boxed (fun p : Extend D => f (Extend.index p) (hD.slot p))) :
    ∃ g : ∀ i, D i ⟶ᵢ E i, Boxed g ∧ ∀ i k, g i k = f i k := by
  obtain ⟨D,rfl⟩ := hD
  obtain ⟨E,rfl⟩ := hE
  let h := isInternal_arr D
  obtain ⟨a,ea⟩ := hf

  have ea' (i) (k : D i) : a (h.pair i k) = ibox (f i k) :=
    (congrFun ea _).symm.trans (h.apply_pair (fun i k => ibox (f i k)) i k)
  have m : ∀ i k, ∃ x : E i, a (h.pair i k) = ibox x := fun i k => ⟨_,ea' i k⟩
  obtain ⟨b,hb⟩ : ∃ b : I ⟶ᵢ Dyn, ∀ i, ∃ g : ieval D i ⟶ᵢ ieval E i,
      ibox g = b i ∧ ∀ k, a (h.pair i k) = ibox (g k) := by
    standardize with m
    choose g e using m
    exact ⟨_,fun i => ⟨g i,rfl,e i⟩⟩
  choose g box spec using hb
  exact ⟨g,⟨b,funext box⟩,fun i k => ibox_inj ((spec i k).symm.trans (ea' i k))⟩

theorem pack (hD : IsInternal D) (hE : IsInternal E)
    (hf : Boxed (fun p : Extend D => f (Extend.index p) (hD.slot p))) :
    Boxed (fun i => ipack (f i)) := by
  obtain ⟨g,hg,e⟩ := packed_exists hD hE hf
  convert hg using 1
  exact funext fun i => by rw [← funext (e i)]; exact opack_arr ..

/-- Packing functions is boxed if applying them to boxed inputs
(after internal reindexing) gives boxed outputs. Requires internal
domain and codomain families. -/
@[rich] theorem packed (hD : IsInternal D) (hE : IsInternal E)
    (hf : ∀ (J : Obj.{max u v}) (r : J → I), IsInternal r →
      ∀ k : ∀ j, D (r j), Boxed k → Boxed (fun j => f (r j) (k j))) :
    Boxed (fun i => ipack (f i)) :=
  pack hD hE (hf _ _ hD.index_internal _ hD.boxed_slot)

@[rich] theorem opacked (hD : IsInternal D) (hE : IsInternal E)
    (hf : ∀ (J : Obj.{max u v}) (r : J → I), IsInternal r →
      ∀ k : ∀ j, D (r j), Boxed k → Boxed (fun j => f (r j) (k j))) :
    Boxed (fun i => opack (f i)) :=
  packed hD hE hf

@[rich] theorem opackedOn (hD : IsInternal D) (hE : IsInternal E)
    (p : ∀ i, IPred (D i))
    (hf : ∀ (J : Obj.{max u v}) (r : J → I), IsInternal r →
      ∀ k : ∀ j, D (r j), Boxed k → Boxed (fun j => f (r j) (k j))) :
    Boxed (fun i => opackOn (p i) (f i)) := by
  obtain ⟨g,hg,e⟩ := packed_exists hD hE (hf _ _ hD.index_internal _ hD.boxed_slot)
  convert hg using 1
  exact funext fun i => by
    rw [← funext (e i),opackOn,ite_eq_left (isInternal_arr _)]
    exact opack_arr ..

@[rich] theorem eq_pred {x y : ∀ i, D i} (hx : Boxed x) (hy : Boxed y) :
    IsPredicate (fun i => x i = y i) := by
  obtain ⟨x',hx⟩ := hx
  obtain ⟨y',hy⟩ := hy
  have e : (fun i => x i = y i) = fun i => x' i = y' i :=
    funext fun i => by
      rw [← congrFun hx i, ← congrFun hy i]
      exact propext ⟨congrArg _,ibox_inj⟩
  rw [e]
  is_internal

end Boxed

namespace IsPredicate

variable {p q : I → Prop}

theorem unary (hp : IsPredicate p) (f : Prop → Prop) :
    IsPredicate (fun i => f (p i)) :=
  have := hp.petit
  have := legal_truth_unary f
  (show Petit _ by rich).predicate

theorem binary (hp : IsPredicate p) (hq : IsPredicate q) (f : Prop → Prop → Prop) :
    IsPredicate (fun i => f (p i) (q i)) :=
  have := hp.petit
  have := hq.petit
  have := legal_truth_binary f
  (show Petit _ by rich).predicate

@[rich] theorem neg (hp : IsPredicate p) : IsPredicate (fun i => ¬ p i) := hp.unary _

@[rich] theorem and (hp : IsPredicate p) (hq : IsPredicate q) :
    IsPredicate (fun i => p i ∧ q i) := hp.binary hq _

@[rich] theorem or (hp : IsPredicate p) (hq : IsPredicate q) :
    IsPredicate (fun i => p i ∨ q i) := hp.binary hq _

@[rich] theorem iff (hp : IsPredicate p) (hq : IsPredicate q) :
    IsPredicate (fun i => p i ↔ q i) := hp.binary hq _

@[rich] theorem imp (hp : IsPredicate p) (hq : IsPredicate q) :
    IsPredicate (fun i => p i → q i) := hp.binary hq (fun a b => a → b)

variable {p : ∀ i, D i → Prop}

@[rich] theorem exists_ (hD : IsInternal D)
    (h : ∀ (J : Obj.{max u v}) (r : J → I), IsInternal r →
      ∀ k : ∀ j, D (r j), Boxed k → IsPredicate (fun j => p (r j) (k j))) :
    IsPredicate (fun i => ∃ k, p i k) := by
  obtain ⟨D,rfl⟩ := hD
  let hD := isInternal_arr D
  obtain ⟨q,e⟩ := h _ _ hD.index_internal _ hD.boxed_slot
  have eq : p = fun i k => hD.pair i k ∈ q :=
    funext fun i => funext fun k =>
      (hD.apply_pair p i k).symm.trans (propext (e _))
  rw [eq]
  is_internal

@[rich] theorem forall_ (hD : IsInternal D)
    (h : ∀ (J : Obj.{max u v}) (r : J → I), IsInternal r →
      ∀ k : ∀ j, D (r j), Boxed k → IsPredicate (fun j => p (r j) (k j))) :
    IsPredicate (fun i => ∀ k, p i k) := by
  simpa using (exists_ (p := fun i k => ¬p i k) hD
    (fun _ _ hr _ hk => (h _ _ hr _ hk).neg)).neg

end IsPredicate
