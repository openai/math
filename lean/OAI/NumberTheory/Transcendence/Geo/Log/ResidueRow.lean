module

public import OAI.NumberTheory.Transcendence.Geo.Log.ResidueInjective
import OAI.NumberTheory.Transcendence.Geo.Log.Contract

/-!
# A row of the residue map

For a chart on P, a stratum index t, and a Face f, we construct a
map from weight gr to shifted ordinary forms over the destination.
Its value on tag t is pullback, on other tags zero.

To test this rule respects all relations, specialize P along f,
allowing all chart labels to persist on the log side, including
ones vanishing identically on the stratum. Contract with the
canonical Euler vectors for the labels in t. This extracts the
putative ordinary form after its injection into the specialized log.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.LogResidue

open Analytic Diff Prelog Function

variable {A B : Type} [CommRing A] [Algebra ℂ A] [HolRing A] {P : Prelog A}
  [CommRing B] [Algebra ℂ B] [HolRing B] {Q : Prelog B}
  {ι : Type} [LinearOrder ι] {z : ι → P.M}

private abbrev V (P : Prelog A) := (hol P).Omega →ₗ[A] A

private def contr (v : V P) := ((hol P).contract v).toAddMonoidHom

private def extract (v : ι → V P) : List ι → ((hol P).Forms →+ (hol P).Forms)
  | [] => .id _
  | i :: l => (extract v l).comp (contr (v i))

private def Vertical (v : V P) := ∀ a : A, v ((hol P).dx a) = 0

private def Dual (z : ι → P.M) (i : ι) (v : V P) :=
  Vertical v ∧ ∀ j, v ((hol P).dlog (z j)) = if j = i then 1 else 0

private lemma exists_dual (hz : P.IsFreeChart z) (i) (h : P.α (z i) = 0) :
    ∃ v, Dual z i v := by
  exact lift_free hz 0 (fun j => if j = i then 1 else 0) (by
    intro j; rcases eq_or_ne j i with rfl|ne <;> simp_all)

private lemma lower {v : V P} (hv : Vertical v) {m x} (hx : (hol P).Weight m x) :
    (hol P).Weight (m-1) ((hol P).contract v x) := by
  induction hx with
  | zero => rw [map_zero]; exact .zero
  | one => rw [contract_one]; exact .zero
  | add _ _ h k => rw [map_add]; exact h.add k
  | of_mul _ _ h =>
    rw [contract_mul, contract_of, sign_of, zero_mul, zero_add]
    exact .of_mul _ h
  | Dx_mul _ _ h =>
    rw [contract_mul, contract_Dx, sign_Dx, hv, map_zero, zero_mul, zero_add, neg_mul]
    exact .neg (.Dx_mul _ h)
  | Dlog_mul _ hx h =>
    rw [contract_mul, contract_Dlog, sign_Dlog, neg_mul]
    exact .add (.of_mul _ hx) (.neg (.Dlog_mul _ h))

private lemma extract_low {v : ι → V P} {l} (hd : ∀ i ∈ l, Dual z i (v i))
    {m x} (hx : (hol P).Weight m x) (hm : m < l.length) :
    extract v l x = 0 := by
  induction l generalizing m x with
  | nil => exact hx.eq_zero hm
  | cons i l ih =>
    rw [List.forall_mem_cons] at hd
    rw [List.length_cons] at hm
    exact ih hd.2 (lower hd.1.1 hx) (by omega)

private lemma miss {i : ι} {v : V P} (hd : Dual z i v)
    {l : List ι} (hi : i ∉ l) {b} (hb : (hol P).Weight 0 b) :
    (hol P).contract v ((hol P).word z l * b) = 0 := by
  induction l with
  | nil => rw [word_nil, one_mul]; exact (lower hd.1 hb).eq_zero (by omega)
  | cons j l ih =>
    obtain ⟨hj, hi⟩ : i ≠ j ∧ i ∉ l := by simpa using hi
    rw [word_cons, mul_assoc, contract_mul, ih hi, mul_zero,
      contract_Dlog, hd.2, ite_eq_right (Ne.symm hj), map_zero, zero_mul, add_zero]

private lemma extract_self {v : ι → V P} {l} (hd : ∀ i ∈ l, Dual z i (v i))
    (hn : l.Nodup) {b} (hb : (hol P).Weight 0 b) :
    extract v l ((hol P).word z l * b) = b := by
  induction l with
  | nil => rw [word_nil, one_mul]; rfl
  | cons i l ih =>
    rw [List.forall_mem_cons] at hd
    rw [List.nodup_cons] at hn
    change extract v l ((hol P).contract (v i) _) = b
    rw [word_cons, mul_assoc, contract_mul, miss hd.1 hn.1 hb, mul_zero, add_zero,
      contract_Dlog, hd.1.2, ite_eq_left rfl, map_one, one_mul, ih hd.2 hn.2]

omit [LinearOrder ι] in
private lemma extract_zero {v : ι → V P} {l} {i} (hi : i ∈ l) {x}
    (hx : (hol P).contract (v i) x = 0) : extract v l x = 0 := by
  induction l generalizing x with
  | nil => cases hi
  | cons j l ih =>
    change extract v l ((hol P).contract (v j) x) = 0
    rcases List.mem_cons.mp hi with rfl|hi
    · rw [hx, map_zero]
    · exact ih hi (by rw [contract_swap, hx, map_zero, neg_zero])

variable {m : ℤ}

private lemma extract_factor {v : ι → V P} {t : Index ι m}
    (hd : ∀ i ∈ lst t, Dual z i (v i)) (r : Index ι m)
    {b} (hb : (hol P).Weight 0 b) :
    extract v (lst t) (factor z r * b) = if r = t then b else 0 := by
  split
  case isTrue e =>
    subst r
    exact extract_self hd (by simp [lst]) hb
  case isFalse e =>
    have ns : ¬ t.val ⊆ r.val := fun h => e (Subtype.ext
      (Finset.eq_of_subset_of_card_le h (by have := r.property; have := t.property; omega)).symm)
    obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp ns
    have hl : i ∈ lst t := by simpa [lst]
    exact extract_zero hl (miss (hd i hl) (by simpa [lst]) hb)

variable (hp : P.IsLog) {f : HolRing.Hom A B} {t : Index ι m}

private lemma detector (hz : P.IsFreeChart z) (hf : Face z t f)
    (hq : Q.IsLog) (φ : P.Hom Q f.toRingHom) (st : φ.IsStrict) (i) :
    ∃ u : (gr P m).E i →+ (hol Q).Forms,
      ∀ (r : Index ι m) x, u ((tag hp z r).f i x) =
        if r = t then (incl hq).f (((pullShift f m).f i x).val) else 0 := by
  let y := φ.map ∘ z
  have hy : Q.IsFreeChart y := hz.map st
  have ex (j) : ∃ w, j ∈ lst t → Dual y j w := by
    by_cases hj : j ∈ lst t
    · have e : Q.α (y j) = 0 := (φ.comm _).trans (hf.vanishes (by simpa [lst] using hj))
      obtain ⟨w, hw⟩ := exists_dual hy j e
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose v hv using ex
  have g := allows_hol f φ
  let take : (weight P m).cx.E i →+ (hol Q).Forms := {
    toFun x := extract v (lst t) (g.map.f x.val.val)
    map_zero' := by change extract v _ (g.map.f 0) = 0; rw [map_zero, map_zero]
    map_add' x z := by
      change extract v _ (g.map.f (x.val.val + z.val.val)) = _
      rw [map_add, map_add]
  }
  have low (x : (weight P m).cx.E i) (h : (hol P).Weight (m-1) x.val.val) : take x = 0 :=
    extract_low hv (h.map g) (by rw [length_lst]; omega)
  refine ⟨QuotientAddGroup.lift _ take (fun x hx => low x hx), fun r x => ?_⟩
  change extract v (lst t) (g.map.f (factor z r * (incl hp).f x.val)) = _
  have word (l) : g.map.f ((hol P).word z l) = (hol Q).word y l := by
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [word_cons, word_cons, map_mul, g.map_Dlog, ih]
      rfl
  rw [map_mul, word, map_incl hp hq f φ]
  exact extract_factor hv r (incl_weight hq _)

private lemma exists_detection [Finite ι] (hz : P.IsFreeChart z) (hf : Face z t f) (i) :
    ∃ u : (gr P m).E i →+ (ordShift B m).E i,
      ∀ r x, u ((tag hp z r).f i x) = if r = t then (pullShift f m).f i x else 0 := by
  obtain ⟨Q, hq, φ, st⟩ : ∃ Q : Prelog B, Q.IsLog ∧ ∃ φ : P.Hom Q f.toRingHom, φ.IsStrict :=
    ⟨_, assoc_isLog (P.push f.toRingHom), _,
      (toAssoc_strict _).comp (pushHom_strict _ _)⟩
  obtain ⟨d, hd⟩ := detector hp hz hf hq φ st i
  have := hf.domain
  have := hf.free
  let emb : (ordShift B m).E i →+ (hol Q).Forms := {
    toFun x := (incl hq).f x.val
    map_zero' := map_zero (incl hq).f
    map_add' _ _ := map_add (incl hq).f _ _
  }
  have inj : Injective emb := fun _ _ e => GA.Piece.ext (injective_incl hq (hz.map st) e)
  have val (r : Index ι m) (x : (ordShift A m).E i) :
      emb (if r = t then (pullShift f m).f i x else 0) = d ((tag hp z r).f i x) := by
    rw [hd]
    split
    · rfl
    · exact map_zero emb
  have inrg : ∀ x, ∃ y, emb y = d x := by
    refine tag_induction hp z hz _ ⟨0, by simp⟩ ?_ (fun r x => ⟨_, val r x⟩)
    rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a+b, by rw [map_add, ha, hb, map_add]⟩
  choose u hu using inrg
  exact ⟨⟨⟨u, inj (by simp [hu])⟩, fun _ _ => inj (by simp [hu])⟩,
    fun r x => inj ((hu _).trans (val r x).symm)⟩

@[expose] public def Row (z : ι → P.M) (t : Index ι m) (f : HolRing.Hom A B)
    (u : gr P m ⟶ₖ ordShift B m) : Prop :=
  ∀ {i} r x, u.f i ((tag hp z r).f i x) = if r = t then (pullShift f m).f i x else 0

public lemma exists_row [Finite ι] (hz : P.IsFreeChart z) (hf : Face z t f) :
    ∃ u, Row hp z t f u := by
  choose u hu using exists_detection hp hz hf
  refine ⟨⟨u, ?_⟩, fun {_} => hu _⟩
  intro i j e
  refine tag_induction hp z hz _ (by simp) ?_ ?_
  · intro x y h k; rw [map_add, map_add, h, k, map_add, map_add]
  · intro r x
    rw [hu, (tag hp z r).comm, hu]
    split
    · exact (pullShift f m).comm e x
    · exact map_zero _

/-- Combining individually constructed residue projections is merely
a block diagonal calculation. -/
public lemma block_bijective [Finite ι] (hz : P.IsFreeChart z)
    {i : ℤ} {J : Type*} {M : J → Type*} [∀ j, AddCommGroup (M j)]
    (key : J → Index ι m) (inj : Injective key)
    (u : ∀ j, (gr P m).E i →+ M j)
    (diag : ∀ j,
      (∀ r, r ≠ key j → ∀ x, u j ((tag hp z r).f i x) = 0) ∧
      Surjective (u j ∘ (tag hp z (key j)).f i) ∧
      (∀ x, u j ((tag hp z (key j)).f i x) = 0 → (tag hp z (key j)).f i x = 0))
    (dead : ∀ r ∉ Set.range key, ∃ a ∈ r.val, IsUnit (P.α (z a))) :
    Bijective (fun x j => u j x) := by
  classical
  cases nonempty_fintype ι
  have := Finite.of_injective key inj
  cases nonempty_fintype J
  let b (j : J) := (tag hp z (key j)).f i
  have eq (a : J → (ordShift A m).E i) (j) : u j (∑ k, b k (a k)) = u j (b j (a j)) := by
    rw [map_sum]
    exact Fintype.sum_eq_single j (fun k ne => (diag j).1 _ (inj.ne ne) _)
  have span : ∀ x, ∃ a : J → (ordShift A m).E i, ∑ k, b k (a k) = x := by
    refine tag_induction hp z hz _ ⟨fun _ => 0, by simp⟩ ?_ ?_
    · rintro _ _ ⟨a, rfl⟩ ⟨c, rfl⟩
      exact ⟨fun k => a k + c k, by simp [Finset.sum_add_distrib]⟩
    · intro r x
      by_cases h : r ∈ Set.range key
      · obtain ⟨j, rfl⟩ := h
        exact ⟨fun k => if j = k then x else 0, by simp [apply_ite, b]⟩
      · rw [tag_dead hp z r (dead r h)]
        exact ⟨fun _ => 0, by simp⟩
  constructor
  · intro x y e
    apply sub_eq_zero.mp
    obtain ⟨a, ha⟩ := span (x-y)
    rw [← ha]
    exact Finset.sum_eq_zero fun j _ => (diag j).2.2 _ (by
      rw [← show b j = (tag hp z (key j)).f i from rfl, ← eq, ha, map_sub]
      exact sub_eq_zero.mpr (congrFun e j))
  · intro x
    choose a ha using fun j => (diag j).2.1 (x j)
    exact ⟨_, funext fun j => (eq a j).trans (ha j)⟩

variable {hp} {u : gr P m ⟶ₖ ordShift B m}

public lemma Row.diagonal (h : Row hp z t f u) (hf : Face z t f) (i) :
    (∀ r, r ≠ t → ∀ x, u.f i ((tag hp z r).f i x) = 0) ∧
      Surjective (u.f i ∘ (tag hp z t).f i) ∧
      (∀ x, u.f i ((tag hp z t).f i x) = 0 → (tag hp z t).f i x = 0) := by
  have eq (x) : u.f i ((tag hp z t).f i x) = (pullShift f m).f i x := (h t x).trans (ite_eq_left rfl)
  refine ⟨fun r ne x => (h r x).trans (ite_eq_right ne), ?_,
    fun x hx => hf.tag_kernel hp x ((eq x).symm.trans hx)⟩
  rw [show u.f i ∘ (tag hp z t).f i = (pullShift f m).f i from funext eq]
  exact hf.pull_surjective _

private def scalar (A : Type) [CommRing A] [Algebra ℂ A] [HolRing A]
    (m) (c : ℂ) : (ordShift A m).E m :=
  Cx.shift.mk (add_neg_cancel m) ((ord A).base (algebraMap ℂ _ c))

private lemma scalar_val (c) : (scalar A m c).val = (ord A).of (algebraMap ℂ _ c) := by
  suffices ∀ j (e : m + -m = j) (x : (ord A).cdga.Piece j),
      (Cx.shift.mk (X := (ord A).cdga.cx) e x).val = x.val from this 0 (add_neg_cancel m) _
  rintro _ rfl x; rfl

public lemma Row.normalized (h : Row hp z t f u)
    (r : Index ι m) (z' : ι → P.M) (ht : tag hp z r = tag hp z' r)
    (c : ℂ) (x : (weight P m).cx.E m)
    (hx : x.val.val = (hol P).of (algebraMap ℂ _ c) * factor z' r) :
    u.f m ((π P m).f m x) = Cx.shift.mk (add_neg_cancel m) ((ord B).base
      (algebraMap ℂ _ (if r.val = t.val then c else 0))) := by
  have xx : x = (mark hp z' r).f m (scalar A m c) := by
    refine Subtype.ext (GA.Piece.ext ?_)
    change x.val.val = factor z' r * (incl hp).f (scalar A m c).val
    rw [hx, scalar_val, incl_of, of_comm]
  rw [xx]
  change u.f m ((tag hp z' r).f m (scalar A m c)) =
    scalar B m (if r.val = t.val then c else 0)
  rw [← ht, h]
  simp only [← Subtype.ext_iff]
  split
  · refine GA.Piece.ext ?_
    change (opull f).f (scalar A m c).val = _
    rw [scalar_val, scalar_val, opull_of]
    exact congrArg _ (f.commutes c)
  · simp [scalar]

end OAI.NumberTheory.Transcendence.LogResidue
