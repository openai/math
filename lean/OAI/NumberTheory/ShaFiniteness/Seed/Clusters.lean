module

public import OAI.NumberTheory.ShaFiniteness.Seed.Distance
import OAI.NumberTheory.ShaFiniteness.Pad.Grid

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.ShaFiniteness
namespace Seed

open Classical

variable {ι : Type*} {E : Geo} {p : Nat.Primes} {e : Pad p}
  {K : Amb} {A : ι → Pt} {k : ℕ} {Z : Finset Pt}

/-- `Z` has clusters of size k at each of the marks and other points isolated.
For each root R, we record a packet B of at most k possible neighbors.
-/
structure Clusters (E : Geo) (e : Pad p) (K : Amb)
    (A : ι → Pt) (k : ℕ) (Z : Finset Pt) : Prop where
  defined : ∀ R ∈ Z, R ∈ Defined E K
  sep : ∀ R ∈ Z, ∀ S ∈ Z, R ≠ S → rad p ≤ dst E e R S
  marks : ∀ i, ∃ B ⊆ Z, B.card = k ∧ ∀ R ∈ B, dst E e R (A i) ≤ rad p
  packets : ∀ R ∈ Z, ∃ B ⊆ Z.erase R, B.card ≤ k ∧
    (∀ S ∈ Z.erase R, S ∉ B → dst E e R S = 1) ∧
    (B.Nonempty → ∃ i, dst E e R (A i) ≤ rad p)

private lemma Clusters.insert (h : Clusters E e K A k Z)
    {P : Pt} (hp : P ∈ Defined E K) (hf : ∀ R ∈ Z, dst E e P R = 1) :
    P ∉ Z ∧ Clusters E e K A k (insert P Z) := by
  refine ⟨fun hz => by simpa using hf P hz, ?_, ?_, ?_, ?_⟩
  · rw [Finset.forall_mem_insert]; exact ⟨hp,h.defined⟩
  · intro R hR0 S hS hne
    rcases Finset.mem_insert.mp hR0 with rfl|hR <;>
      rcases Finset.mem_insert.mp hS with rfl|hS
    · exact (hne rfl).elim
    · rw [hf S hS]; exact (rad_lt p).le
    · rw [dst_symm, hf R hR]; exact (rad_lt p).le
    · exact h.sep R hR S hS hne
  · intro i
    obtain ⟨B, hb, hb'⟩ := h.marks i
    exact ⟨B, hb.trans (Finset.subset_insert ..), hb'⟩
  · intro R hR0
    rcases Finset.mem_insert.mp hR0 with rfl|hR
    · refine ⟨∅,Finset.empty_subset _,by simp,?_,by simp⟩
      intro S hS _
      obtain ⟨hne, hS⟩ := Finset.mem_erase.mp hS
      exact hf S ((Finset.mem_insert.mp hS).resolve_left hne)
    obtain ⟨B, hB, hcard, hfar, hmark⟩ := h.packets R hR
    refine ⟨B,hB.trans (Finset.erase_subset_erase _ (Finset.subset_insert ..)),hcard,?_,hmark⟩
    intro S hS hb
    obtain ⟨hne,hS⟩ := Finset.mem_erase.mp hS
    rcases Finset.mem_insert.mp hS with rfl|hS
    · rw [dst_symm,hf R hR]
    exact hfar S (Finset.mem_erase.mpr ⟨hne,hS⟩) hb

private lemma initial_clusters [Fintype ι]
    (hK : padQ e ≤ K) (hA : ∀ i, A i ∈ Defined E K)
    (ha : Pairwise (fun i j => dst E e (A i) (A j) = 1))
    (hk : k ≤ p.val) :
    ∃ Z, Clusters E e K A k Z ∧ Z.card = Fintype.card ι * k := by
  choose x hd hx hsep using fun i => samples e hK (hA i) hk
  have hfar (i a j b) (hij : i ≠ j) : dst E e (x i a) (x j b) = 1 := by
    apply dst_far_one ((hx i a).trans_lt (rad_lt p))
    rw [dst_symm]
    exact dst_far_one ((hx j b).trans_lt (rad_lt p)) (ha hij.symm)
  let y : ι × Fin k → Pt := fun ia => x ia.1 ia.2
  let Z := Finset.univ.image y
  have hy : Pairwise (fun a b => rad p ≤ dst E e (y a) (y b)) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ hne
    by_cases hij : i = j
    · subst j
      exact (@hsep i a b (by rintro rfl; contradiction)).ge
    exact (rad_lt p).le.trans_eq (hfar i a j b hij).symm
  have yi : Function.Injective y := by
    intro a b h
    by_contra hne
    have t : rad p ≤ dst E e (y a) (y b) := hy hne
    rw [h,dst_self] at t
    exact (rad_pos p).not_ge t
  let B i := Finset.univ.image (x i)
  have hB (i) : B i ⊆ Z := by
    intro R hR
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hR
    exact Finset.mem_image.mpr ⟨(i,a),Finset.mem_univ _,rfl⟩
  have hc (i) : (B i).card = k := by
    have xi : Function.Injective (x i) := fun a b h =>
      congrArg Prod.snd (yi (a₁ := (i,a)) (a₂ := (i,b)) h)
    simp [B, Finset.card_image_of_injective _ xi]
  refine ⟨Z, ⟨?_,?_,?_,?_⟩, by simp [Z, Finset.card_image_of_injective _ yi]⟩
  · intro R hR
    obtain ⟨⟨i,a⟩,_,rfl⟩ := Finset.mem_image.mp hR
    exact hd i a
  · intro R hR S hS hne
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hS
    exact hy (fun he => hne (congrArg y he))
  · intro i
    refine ⟨B i, hB i, hc i, fun R hR => ?_⟩
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hR
    exact hx i a
  · intro R hR
    obtain ⟨⟨i,a⟩,_,rfl⟩ := Finset.mem_image.mp hR
    refine ⟨_, Finset.erase_subset_erase _ (hB i),
      (Finset.card_erase_le ..).trans_eq (hc i), ?_, fun _ => ⟨i,hx i a⟩⟩
    intro S hS hb
    obtain ⟨hne,hS⟩ := Finset.mem_erase.mp hS
    obtain ⟨⟨j,b⟩,_,rfl⟩ := Finset.mem_image.mp hS
    apply hfar i a j b
    rintro rfl
    exact hb (Finset.mem_erase.mpr ⟨hne,Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩⟩)

/-- The final pair. -/
private lemma final_pair (hp : E.Good p)
    {d : ℕ} (hd : (World.fin e).v (d : ℂ) = 1)
    (hg : grid d ≤ Defined E K) (hZ : Clusters E e K A k Z)
    (hsize : Z.card + Z.card + 4 < d^2) :
    ∃ Z', Clusters E e K A k Z' ∧ Z'.card = Z.card + 2 ∧ (∑ R ∈ Z', R) = 0 := by
  let S := -(∑ R ∈ Z, R)
  let b := DivisibleBy.div S (2 : ℕ)
  have hb : (2 : ℕ) • b = S := DivisibleBy.div_cancel _ (by decide)
  let F : (Z ⊕ Z) ⊕ Grid 2 → Pt
    | .inl (.inl R) => R
    | .inl (.inr R) => S - R
    | .inr T => b + T
  obtain ⟨P,hP,h⟩ := grid_far hp hd F (by simpa [Grid.card])
  let Q := S - P
  have hf (R) (hR : R ∈ Z) : dst E e P R = 1 := h (.inl (.inl ⟨R,hR⟩))
  have hQP : dst E e Q P = 1 := by
    rw [dst_symm]
    apply (dst_one ..).eq_of_not_lt
    intro hn
    rw [dst, show P - Q = (2:ℕ) • (P-b) by dsimp [Q]; rw [smul_sub,hb,two_smul]; abel] at hn
    obtain ⟨T,hT,hnear⟩ := near_grid hp hn
    rw [sub_sub] at hnear
    exact hnear.ne (h (.inr ⟨T,hT⟩))
  have hf' (R) (hR : R ∈ insert P Z) : dst E e Q R = 1 := by
    rcases Finset.mem_insert.mp hR with hRP|hR
    · exact hRP ▸ hQP
    rw [dst_symm,dst,show R - Q = P - (S - R) by dsimp [Q]; abel]
    exact h (.inl (.inr ⟨R,hR⟩))
  have hQ : Q ∈ Defined E K :=
    (Defined E K).sub_mem ((Defined E K).neg_mem ((Defined E K).sum_mem hZ.defined)) (hg hP)
  obtain ⟨np, hZ'⟩ := hZ.insert (hg hP) hf
  obtain ⟨nq, hZ''⟩ := hZ'.insert hQ hf'
  refine ⟨_, hZ'', ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem nq, Finset.card_insert_of_notMem np]
  · rw [Finset.sum_insert nq, Finset.sum_insert np]
    dsimp [Q,S]
    abel

lemma exists_clusters [Fintype ι] (hp : E.Good p)
    (hK : padQ e ≤ K) (hA : ∀ i, A i ∈ Defined E K)
    (ha : Pairwise (fun i j => dst E e (A i) (A j) = 1))
    (hk : k ≤ p.val) {J d : ℕ} (hd : (World.fin e).v (d : ℂ) = 1)
    (hg : grid d ≤ Defined E K) (hsize : 2 * J < d^2)
    (hJ : Fintype.card ι * k + 2 ≤ J) :
    ∃ Z, Clusters E e K A k Z ∧ Z.card = J ∧ (∑ R ∈ Z, R) = 0 := by
  have hex (n : ℕ) (hn : Fintype.card ι * k ≤ n) (hn' : n ≤ J) :
      ∃ Z, Clusters E e K A k Z ∧ Z.card = n := by
    induction n, hn using Nat.le_induction with
    | base => exact initial_clusters hK hA ha hk
    | succ n hn ih =>
      obtain ⟨Z,hZ,hc⟩ := ih (by omega)
      obtain ⟨P,hP,hf⟩ := grid_far hp hd (fun R : Z => (R:Pt)) (by
        rw [Fintype.card_coe]
        omega)
      obtain ⟨np, hZ'⟩ := hZ.insert (hg hP) (fun R hR => hf ⟨R,hR⟩)
      exact ⟨_,hZ',by rw [Finset.card_insert_of_notMem np,hc]⟩
  obtain ⟨Z,hZ,hc⟩ := hex (J-2) (by omega) (by omega)
  obtain ⟨Z',hZ',hc',hs⟩ := final_pair hp hd hg hZ (by omega)
  exact ⟨Z',hZ',by omega,hs⟩

/-- Decisive test point for perturbation. -/
lemma Clusters.test (h : Clusters E e K A k Z) {R : Pt} (hR : R ∈ Z) :
    ∃ Q : Pt, dst E e Q R = rad p ^ 2 ∧
      (rad p ^ 2 ≤ ∏ S ∈ Z, dst E e Q S ∨
        (∃ i, dst E e R (A i) ≤ rad p) ∧
        rad p ^ 2 * rad p ^ k ≤ ∏ S ∈ Z, dst E e Q S) := by
  obtain ⟨b, -, hb⟩ := exists_depth E e 2 (by decide)
  let Q := b + R
  have hr : dst E e Q R = rad p ^ 2 := by simpa [dst,Q,rad] using hb
  refine ⟨Q, hr, ?_⟩
  obtain ⟨B,hB,hk,hfar,hmark⟩ := h.packets R hR
  have hs (S) (hS : S ∈ Z.erase R) : rad p ≤ dst E e R S :=
    h.sep _ hR _ (Finset.mem_of_mem_erase hS) (Finset.ne_of_mem_erase hS).symm
  rw [← Finset.mul_prod_erase _ _ hR, hr,
    Finset.prod_congr rfl (g := dst E e R)
      (fun S hS => dst_far (hr.trans_lt ((rad_sq p).trans_le (hs S hS)))),
    ← Finset.prod_subset hB hfar]
  rcases B.eq_empty_or_nonempty with rfl|hne
  · simp
  · right
    refine ⟨hmark hne, mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)⟩
    refine (pow_le_pow_of_le_one (rad_pos p).le (rad_lt p).le hk).trans ?_
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => (rad_pos p).le) (fun S hS => hs S (hB hS))

end Seed
end OAI.NumberTheory.ShaFiniteness
