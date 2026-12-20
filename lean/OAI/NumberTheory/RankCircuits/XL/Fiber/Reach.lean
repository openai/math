module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Tactic
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Orbit

/-!
# Intersection-length lower bounds by multiplying on a patch

All we need of length is a lower-bound predicate, witnessing by a
chain of strict inclusions. We work throughout in one field, so there
is no need for quotients or moving elements into subtypes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Silk

variable {F : Type*} [Field F]

/-- Regular element y modulo x. -/
structure Stiff (R : Span F) (x y : F) : Prop where
  fst : x ∈ R
  snd : y ∈ R
  cancel : ∀ ⦃b⦄, b ∈ R → b * y ∈ R * ⌜x⌝ → b ∈ R * ⌜x⌝

/-- Length R/(x,y) is at least n. -/
def Reach (R : Span F) (x y : F) (n : ℕ) : Prop :=
  ∃ f : Fin n → F, (∀ i, f i ∈ R) ∧ ∀ i, ∃ I, Pocket R I ∧ x ∈ I ∧ y ∈ I ∧
    f i ∉ I ∧ ∀ j, j < i → f j ∈ I

variable {R m : Span F} {x y z : F} {n d : ℕ}

namespace Reach

lemma zero : Reach R x y 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

lemma swap (h : Reach R x y n) : Reach R y x n := by
  obtain ⟨f,hf,s⟩ := h
  refine ⟨f,hf,fun i => ?_⟩
  obtain ⟨I,p,hx,hy,t⟩ := s i
  exact ⟨I,p,hy,hx,t⟩

lemma move (h : Reach R x y n) (hz : z ∈ R * (⌜x⌝ + ⌜y⌝)) : Reach R x z n := by
  obtain ⟨f,hf,s⟩ := h
  refine ⟨f,hf,fun i => ?_⟩
  obtain ⟨I,p,hx,hy,t⟩ := s i
  exact ⟨I,p,hx,by silk,t⟩

lemma one (r : Local R m) (hx : x ∈ m) (hy : y ∈ m) : Reach R x y 1 :=
  ⟨fun _ => 1, fun _ => r.box.one_mem, fun i =>
   ⟨m,r.pocket,hx,hy,by silk,fun j h => by omega⟩⟩

lemma sharp (r : Local R m) (hx : x ∈ m) (hy : y ∈ m) (h : ¬Reach R x y 2) :
    m = R * (⌜x⌝ + ⌜y⌝) := by
  refine le_antisymm (fun a ha => ?_) (by silk)
  by_contra nh
  apply h
  refine ⟨Fin.cases a (fun _ => 1), ?_, ?_⟩
  · intro i
    cases i using Fin.cases
    · exact r.pocket.le ha
    · exact r.box.one_mem
  intro i
  cases i using Fin.cases
  · exact ⟨_,by silk,by silk,by silk,nh,fun j h => by omega⟩
  · refine ⟨m,r.pocket,hx,hy,?_,fun j h => ?_⟩
    · change (1 : F) ∉ m; silk
    · rw [show j = 0 by omega]; exact ha

lemma mul (a : Reach R x y n) (b : Reach R x z d)
    (r : Box R) (hy : y ∈ R) (hz : Stiff R x z) :
    Reach R x (y*z) (n+d) := by
  obtain ⟨f,hf,s⟩ := a
  obtain ⟨g,hg,t⟩ := b
  have hx := hz.fst; have hzr := hz.snd
  refine ⟨Fin.append (fun i => f i * z) g, Fin.addCases ?_ ?_, Fin.addCases ?_ ?_⟩
  · intro i; rw [Fin.append_left]; exact r.mul_mem (hf i) hzr
  · intro i; rw [Fin.append_right]; exact hg i
  · intro i
    rw [Fin.append_left]
    obtain ⟨I,p,hx',hy',hn,h⟩ := s i
    refine ⟨I * ⌜z⌝ + R * ⌜x⌝, by silk,by silk,by silk, ?_,Fin.addCases ?_ ?_⟩
    · intro e
      obtain ⟨_,h1,u,h2,eq⟩ := Span.mem_add.mp e
      obtain ⟨w,hw,rfl⟩ := mem_mul_atom.mp h1
      have : f i - w ∈ R * ⌜x⌝ := hz.cancel (by silk [hf i]) (by
        rw [sub_mul, ← eq, add_sub_cancel_left]
        exact h2)
      silk
    · intro j hj
      rw [Fin.append_left]; silk [h j hj]
    · intro j hj; change n+j.val < i.val at hj; omega
  · intro i
    rw [Fin.append_right]
    obtain ⟨I,p,hx',hz',hn,h⟩ := t i
    refine ⟨I,p,hx',by silk,hn,Fin.addCases ?_ ?_⟩
    · intro j _; rw [Fin.append_left]; silk [hf j]
    · intro j hj; rw [Fin.append_right]; exact h j (Nat.lt_of_add_lt_add_left hj)

lemma pow (h : Reach R x y n) (r : Box R) (hy : Stiff R x y) (d : ℕ) :
    Reach R x (y ^ d) (d*n) := by
  induction d with
  | zero => rw [zero_mul]; exact zero
  | succ d ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul h r (r.pow_mem hy.snd d) hy

lemma prod {α : Type*} (r : Box R) (s : Finset α)
    (f : α → F) (n : α → ℕ)
    (hf : ∀ i ∈ s, Stiff R x (f i))
    (hn : ∀ i ∈ s, Reach R x (f i) (n i)) :
    Reach R x (∏ i ∈ s, f i) (∑ i ∈ s, n i) := by
  classical
  suffices (∏ i ∈ s, f i) ∈ R ∧ Reach R x (∏ i ∈ s, f i) (∑ i ∈ s, n i) from this.2
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact ⟨r.one_mem,zero⟩
  | @insert i s hi ih =>
    obtain ⟨mem,h⟩ := ih (fun _ h => hf _ (Finset.mem_insert_of_mem h))
      (fun _ h => hn _ (Finset.mem_insert_of_mem h))
    rw [Finset.prod_insert hi, Finset.sum_insert hi, add_comm, mul_comm]
    have k := hf i (Finset.mem_insert_self ..)
    exact ⟨r.mul_mem mem k.snd, h.mul (hn _ (Finset.mem_insert_self ..)) r mem k⟩

lemma slide (h : Reach R x y n) {G : Type*} [Group G] [MulSemiringAction G F]
    (g : G) (pos : ∀ ⦃a⦄, a ∈ R → g • a ∈ R) (neg : ∀ ⦃a⦄, a ∈ R → g⁻¹ • a ∈ R) :
    Reach R (g • x) (g • y) n := by
  obtain ⟨f,hf,s⟩ := h
  refine ⟨fun i => g • f i, fun i => pos (hf i),fun i => ?_⟩
  obtain ⟨I,p,hx,hy,hn,h⟩ := s i
  refine ⟨Span.ofPred (fun a => g⁻¹ • a ∈ I) (by simp) (fun _ _ h k => by
    rw [smul_sub]; exact sub_mem h k), ?_, ?_⟩
  · refine ⟨Span.mul_le.mpr ?_, ?_⟩
    · simp only [Span.mem_ofPred, smul_mul']
      exact fun _ _ ha => p.over.mul_mem (neg ha)
    · intro a ha
      rw [Span.mem_ofPred] at ha
      simpa using pos (p.le ha)
  · simpa only [Span.mem_ofPred, inv_smul_smul] using And.intro hx (And.intro hy (And.intro hn h))

end Reach

/-- Form of Krull intersection we will use. -/
def Shut (R m : Span F) : Prop :=
  ∀ ⦃I⦄, Pocket R I → ∀ ⦃a : F⦄, (∀ n : ℕ, a ∈ I + R * m ^ n) → a ∈ I

variable {G : Type*} [Group G] [MulSemiringAction G F] {H : Subgroup G}

lemma Quiet.div (hx : Quiet H x) (hy : Quiet H y) : Quiet H (x/y) := by
  intro g hg
  change MulSemiringAction.toRingHom G F g (x/y) = _
  rw [map_div₀]
  exact congrArg₂ _ (hx hg) (hy hg)

/-- Key upper bound. The stabilizer invariant ring having its maximal
ideal generated by x and y, and x,y regular, forces every length lower
bound to give the same many linearly independent vectors over the
invariants. Thus the orbit cardinality dominates. -/
lemma Reach.bound [CharZero F] (h : Reach R x y n)
    (r : Local R m) (closed : Shut R m)
    (hx : x ∈ m) (hy : y ∈ m) (nx : x ≠ 0) (stiff : Stiff R x y)
    (stays : Stays H R)
    (fixed : Quiet H x)
    (gen : hush H m ≤ hush H R * (⌜x⌝ + ⌜y⌝))
    {t} (tab : Tab H R t) :
    n ≤ t.card := by
  obtain ⟨f,hf,step⟩ := h
  let S := hush H R
  have le : S ≤ R := fun _ ha => (mem_hush.mp ha).1
  have split {a} (ha : a ∈ S) (am : a ∈ m) : a ∈ S * (⌜x⌝ + ⌜y⌝) :=
    gen (mem_hush.mpr ⟨am,(mem_hush.mp ha).2⟩)
  let I := R * ⌜x⌝
  have pI : Pocket R I := by silk
  have approx (k : ℕ) (c : Fin n → F) (hc : ∀ i, c i ∈ S)
      (rel : ∑ i, c i * f i ∈ I) : ∀ i, c i ∈ I + R * m ^ k := by
    induction k generalizing c with
    | zero =>
      intro i; rw [pow_zero, mul_one]; silk [hc i]
    | succ k ih =>
      have cm (i : Fin n) : c i ∈ m := by
        induction i using WellFoundedGT.induction with
        | ind i ind =>
          obtain ⟨J,p,hx',hy',hn,u⟩ := step i
          have : (∑ j ∈ Finset.univ.erase i, c j * f j) ∈ J := by
            refine sum_mem fun j hj => ?_
            rcases (Finset.mem_erase.mp hj).1.lt_or_gt with h|h
            · silk [u j h, hc j]
            · silk [split (hc j) (ind j h), hf j]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at rel
          silk [hc i, (c i)⁻¹]
      have step' (i : Fin n) : ∃ d ∈ S, c i - d * y ∈ I := by
        have h := split (hc i) (cm i)
        rw [mul_add] at h
        obtain ⟨a,ha,_,hb,e⟩ := Span.mem_add.mp h
        obtain ⟨d,hd,rfl⟩ := mem_mul_atom.mp hb
        exact ⟨d,hd,by rw [← e, add_sub_cancel_right]; silk⟩
      choose d hd e using step'
      have h : (∑ i, d i * f i) ∈ I := by
        refine stiff.cancel (sum_mem fun i _ => r.box.mul_mem (le (hd i)) (hf i)) ?_
        have : ∑ i, c i * f i - (∑ i, d i * f i) * y ∈ I := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine sum_mem fun i _ => ?_
          rw [mul_right_comm (d i), ← sub_mul]
          silk [e i, hf i]
        silk
      intro i
      silk [ih d hd h i, e i]
  have exactRel (k : ℕ) (c : Fin n → F) (hc : ∀ i, c i ∈ S)
      (rel : ∑ i, c i * f i = 0) : ∀ i, c i ∈ R * m ^ k := by
    induction k generalizing c with
    | zero =>
      rw [pow_zero,mul_one]; exact fun i => le (hc i)
    | succ k ih =>
      have hd (i) : c i / x ∈ S := by
        have : c i ∈ I := closed pI fun k => approx k c hc (rel ▸ zero_mem I) i
        exact mem_hush.mpr ⟨by silk, (mem_hush.mp (hc i)).2.div fixed⟩
      have eq : ∑ i, c i / x * f i = 0 := by
        simp_rw [div_mul_eq_mul_div, div_eq_mul_inv, ← Finset.sum_mul]
        rw [rel, zero_mul]
      intro i
      silk [ih _ hd eq i]
  by_contra! bad
  obtain ⟨c,hc,⟨i,hn⟩,rel⟩ := tab.dependent stays r.box bad f hf
  exact hn (Span.mem_zero.mp (closed (by silk) fun k => by
    rw [zero_add]; exact exactRel k c hc rel i))

end OAI.NumberTheory.RankCircuits.XL.Fiber
