module

public import OAI.NumberTheory.Langlands.Tensor.Test.Relabel
public import OAI.NumberTheory.Langlands.Tensor.Format.Map

/-!
# Permuted powers

Two pages are folded along a list of directions with synchronized
permutations on the second page only. We use sparse formats throughout.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Branching

open Finset

/-- Permutations preserve direction and permute whole bundles (we impose
exactly the properties we need, so restrictions are again decks). -/
structure Deck (ι : Type) where
  P : Type
  B : Type
  Letter : Type
  [posFin : Fintype P]
  [bundleFin : Fintype B]
  [letterFin : Fintype Letter]
  [existsLetter : Nonempty Letter]
  length : ℕ
  bundle : P → B
  slot : P → Fin length
  sep : ∀ p q, bundle p = bundle q → slot p = slot q → p = q
  index : B → ι
  perm : Letter → Equiv.Perm P
  perm_slot : ∀ l p, slot (perm l p) = slot p
  perm_bundle : ∀ l p q, bundle (perm l p) = bundle (perm l q) ↔ bundle p = bundle q
  perm_index : ∀ l p, index (bundle (perm l p)) = index (bundle p)

attribute [instance] Deck.posFin Deck.bundleFin Deck.letterFin Deck.existsLetter

/-- The folding scheme. -/
structure Fold (ι X Y : Type) where
  page : X → Bool
  atSite : ι → X → Y
  origin : Y

variable {ι X Y K α β : Type}

namespace Deck

variable (d : Deck ι) (f : Fold ι X Y)

/-- Site after folding at a position. -/
def site (p : d.P) (x : X) : Y :=
  f.atSite (d.index (d.bundle p)) x

/-- Preposition of a position, on the given page. -/
def pre (l : d.Letter) : Bool → Equiv.Perm d.P
  | false => Equiv.refl _
  | true => d.perm l

abbrev Row (α : Type) := d.Letter × (d.P → α)

/-- The twisted format. -/
def twistFormat (A : Format X α) : Format Y (d.Row α) where
  eqAt y i j := (f.origin = y → i.1 = j.1) ∧
    ∀ p x, d.site f p x = y →
      A.eqAt x (i.2 (d.pre i.1 (f.page x) p)) (j.2 (d.pre j.1 (f.page x) p))
  equiv _ :=
    ⟨fun _ => ⟨fun _ => rfl, fun _ _ _ => A.eqAt_refl ..⟩,
     fun h => ⟨fun e => (h.1 e).symm, fun p x e => Format.eqAt_symm (h.2 p x e)⟩,
     fun h k => ⟨fun e => (h.1 e).trans (k.1 e),
                 fun p x e => Format.eqAt_trans (h.2 p x e) (k.2 p x e)⟩⟩
  sep := by
    rintro ⟨l,i⟩ ⟨m,j⟩ h
    obtain rfl : l = m := (h _).1 rfl
    congr 1
    funext p
    refine A.sep fun x => ?_
    obtain ⟨p,rfl⟩ := (d.pre l (f.page x)).surjective p
    exact (h _).2 p x rfl
  finite := by
    have : (⋃ p, d.site f p '' A.support).Finite :=
      Set.finite_iUnion fun p => A.support.finite_toSet.image _
    refine (this.insert f.origin).subset ?_
    rintro y ⟨i,j,h⟩
    by_contra hy
    exact h ⟨fun e => (hy (Or.inl e.symm)).elim,
      fun p x e => A.on_support (fun hx =>
        hy (Or.inr (Set.mem_iUnion.mpr ⟨p,x,hx,e⟩))) _ _⟩

theorem twist_eqAt (A : Format X α) (y i j) :
    (d.twistFormat f A).eqAt y i j ↔
      (f.origin = y → i.1 = j.1) ∧
      ∀ p x, d.site f p x = y →
        A.eqAt x (i.2 (d.pre i.1 (f.page x) p)) (j.2 (d.pre j.1 (f.page x) p)) :=
  Iff.rfl

variable [Field K]

def entries (t : α → K) (i : d.Row α) := ∏ p, t (i.2 p)

def twist : Test X K → Test Y K :=
  Test.lift (fun A t => Test.mk (d.twistFormat f A) (d.entries t)) <| by
    intro α β _ _ A t B u g h
    refine Test.pad (fun i => (i.1,g ∘ i.2)) ⟨?_,?_,?_⟩
    · simp only [twist_eqAt, Function.comp_apply, h.fmt, implies_true]
    · simp [entries,h.coeff]
    · rintro ⟨l,a⟩ ha
      have : ∃ p, a p ∉ Set.range g := by
        by_contra! k
        choose b hb using k
        exact ha ⟨(l,b),Prod.ext rfl (funext hb)⟩
      obtain ⟨p,hp⟩ := this
      exact prod_eq_zero (mem_univ p) (h.zero _ hp)

theorem twist_mk [Finite α] (A : Format X α) (t : α → K) :
    d.twist f (Test.mk A t) = Test.mk (d.twistFormat f A) (d.entries t) :=
  Test.lift_mk ..

theorem entries_ne_zero {t : α → K} (ht : t ≠ 0) : d.entries t ≠ 0 := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp ht
  intro h
  obtain ⟨l⟩ := d.existsLetter
  exact (prod_ne_zero_iff.mpr (fun (_ : d.P) _ => ha))
    (congrFun h (l,fun _ => a))

theorem twist_ne_zero {z : Test X K} (hz : z ≠ 0) : d.twist f z ≠ 0 := by
  induction z using Test.ind with
  | _ A t =>
    rw [twist_mk, Ne,Test.mk_eq_zero]
    exact d.entries_ne_zero (mt Test.mk_eq_zero.mpr hz)

theorem twist_zero [Nonempty d.P] : d.twist f (0 : Test X K) = 0 := by
  rw [← Test.mk_zero (Format.triv (α:=Unit)),twist_mk,Test.mk_eq_zero]
  ext; simp [entries]

theorem twist_one :
    d.twist f (1 : Test X K) =
      Test.mk (.single f.origin) (fun _ : d.Letter => 1) := by
  rw [Test.one_def,twist_mk]
  exact Test.mk_equiv (Equiv.prodUnique _ _)
    (by simp [twist_eqAt,eq_comm]) (by simp [entries])

def splitEntries (b : Bool) (t : α × β → K)
    (i : (d.P → α) × d.Row β) : K :=
  ∏ p, t (i.1 p, i.2.2 (d.pre i.2.1 b p))

variable [Finite α] [Finite β]

theorem twist_split {A : Format X α} {b}
    (ha : ∀ x, f.page x ≠ b → ∀ i j, A.eqAt x i j)
    (B : Format X β) (t : α × β → K) :
    d.twist f (Test.mk (A.prod B) t) =
    Test.mk ((Format.pi fun p => A.map (d.site f p)).prod (d.twistFormat f B))
      (d.splitEntries b t) := by
  let e : d.Row (α × β) ≃ (d.P → α) × d.Row β :=
    { toFun := fun i => (fun p => (i.2 (d.pre i.1 b p)).1, i.1, fun p => (i.2 p).2)
      invFun := fun i => (i.2.1, fun p => (i.1 ((d.pre i.2.1 b).symm p), i.2.2 p))
      left_inv := by intro i; simp
      right_inv := by intro i; simp }
  rw [twist_mk]
  refine Test.mk_equiv e ?_ ?_
  · intro y i j
    simp only [Format.prod_eqAt,Format.pi_eqAt,Format.map_eqAt,twist_eqAt,e,
      Equiv.coe_fn_mk]
    constructor
    · rintro ⟨a,l,r⟩
      refine ⟨l,fun p x k => ⟨?_,r p x k⟩⟩
      by_cases hx : f.page x = b
      · rw [hx]; exact a p x k
      · exact ha x hx _ _
    · rintro ⟨l,r⟩
      refine ⟨fun p x k => ?_,l,fun p x k => (r p x k).2⟩
      by_cases hx : f.page x = b
      · rw [←hx]; exact (r p x k).1
      · exact ha x hx _ _
  · exact fun i => Equiv.prod_comp (d.pre i.1 b) (fun p => t (i.2 p))

theorem twist_mul_page {A : Format X α} {b}
    (ha : ∀ x, f.page x ≠ b → ∀ i j, A.eqAt x i j)
    (t : α → K) (z : Test X K) :
    d.twist f (Test.mk A t * z) =
    (∏ p, Test.mk (A.map (d.site f p)) t) * d.twist f z := by
  induction z using Test.ind with | _ B u =>
  rw [Test.mk_mul,twist_split _ _ ha,←Test.mk_pi,twist_mk,Test.mk_mul]
  congr 1
  funext i
  simp only [splitEntries,outer,prod_mul_distrib,tpi,entries,finprod_eq_prod_of_fintype]
  rw [Equiv.prod_comp _ (fun p => u (i.2.2 p))]

end Deck
end OAI.NumberTheory.Langlands.Tensor.Branching
