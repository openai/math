module

public import OAI.NumberTheory.Langlands.LatticeModifications.SlopeCalc
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Langlands.Witt.Laurent.Fil

/-! # Graded lifting with variable depths -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [ZeroCast R p] [PerfectRing R p]
    {I : Type} {d e : I → ℤ} {x y : I → Laurent p R} {l m : ℤ}

/-- Entrywise filtration with depth shifts. -/
@[expose] def Depth (d : I → ℤ) (l : ℤ) (x : I → Laurent p R) : Prop :=
  ∀ i, (x i).Fil (d i + l)

@[expose] def row (d : I → ℤ) (l : ℤ) (x : I → Laurent p R) (i : I) : R :=
  (x i).digit (d i + l)

lemma Depth.weaken (h : Depth d m x) (le : l ≤ m) : Depth d l x :=
  fun i => (h i).weaken (by omega)

lemma Depth.zero : Depth d l (0 : I → Laurent p R) := fun _ => Laurent.zero_fil _

lemma Depth.add (hx : Depth d l x) (hy : Depth d l y) : Depth d l (x+y) :=
  fun i => (hx i).add (hy i)

lemma Depth.sub (hx : Depth d l x) (hy : Depth d l y) : Depth d l (x-y) :=
  fun i => (hx i).sub (hy i)

lemma depth_succ : Depth d (l+1) x ↔ Depth d l x ∧ row d l x = 0 := by
  simp only [Depth, ← add_assoc, Laurent.fil_succ_iff, forall_and, funext_iff, row, Pi.zero_apply]

lemma deepen_sub (hx : Depth d l x) (hy : Depth d l y)
    (e : row d l x = row d l y) : Depth d (l+1) (x-y) :=
  depth_succ.mpr ⟨hx.sub hy, funext fun i =>
    ((hx i).digit_sub (hy i)).trans (sub_eq_zero.mpr (congrFun e i))⟩

variable (p) in
lemma row_exists (d : I → ℤ) (l : ℤ) (a : I → R) :
    ∃ x : I → Laurent p R, Depth d l x ∧ row d l x = a := by
  choose x hx using fun i => Laurent.exists_digit (p := p)
    (fun j => if j = d i + l then a i else 0)
    ⟨d i + l, fun _ h => ite_eq_right h.ne⟩
  exact ⟨x, fun i j h => by rw [hx, ite_eq_right h.ne], funext fun i => by simp [row,hx]⟩

lemma depth_limit (u : ℕ → I → Laurent p R)
    (h : ∀ n : ℕ, Depth d (l+n) (u (n+1) - u n)) :
    ∃ x, ∀ n : ℕ, Depth d (l+n) (x - u n) := by
  have ex i : ∃ x, ∀ n : ℕ, (x - u n i).Fil (d i + (l+n)) := by
    have step (n : ℕ) j (hj : j < d i + (l+n : ℤ)) (m : ℕ) (hm : n ≤ m) :
        (u m i).digit j = (u n i).digit j := by
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ m hm ih =>
        exact (Laurent.fil_sub_iff.mp (h m i) j (by omega)).trans ih
    let N (j : ℤ) := (j+1-d i-l).toNat
    let v (j : ℤ) := (u (N j) i).digit j
    have hv (n : ℕ) j (hj : j < d i + (l+n)) : v j = (u n i).digit j :=
      (step (N j) j (by unfold N; omega) n (by unfold N; omega)).symm
    obtain ⟨b,hb⟩ := (u 0 i).eventually_digit_zero
    obtain ⟨x,hx⟩ := Laurent.exists_digit (p := p) v
      ⟨min b (d i + l), fun j hj => (hv 0 j (by omega)).trans (hb j (by omega))⟩
    exact ⟨x, fun n => Laurent.fil_sub_iff.mpr fun j hj => (hx j).trans (hv n j hj)⟩
  choose x hx using ex
  exact ⟨x,fun n i => hx i n⟩

/-- Conditions on the graded map. -/
structure Graded (L : (I → Laurent p R) →+ (I → Laurent p R)) (d e : I → ℤ)
    (G : (I → R) → (I → R)) : Prop where
  map {l : _} {x : _} : Depth d l x → Depth e l (L x)
  row_map {l : _} {x : _} : Depth d l x → row e l (L x) = G (row d l x)
  fiber (a : I → R) : {b | G b = a}.Nonempty ∧ {b | G b = a}.Finite

namespace Graded

variable {G : (I → R) → (I → R)} {L : (I → Laurent p R) →+ (I → Laurent p R)}
    (g : Graded L d e G)
include g

lemma solve (hy : Depth e l y) : ∃ x, Depth d l x ∧ L x = y := by
  let S (n : ℕ) := {x // Depth e (l+n) (y-L x)}
  have step n (x : S n) : ∃ z : S (n+1), Depth d (l+n) (z.val - x.val) := by
    obtain ⟨a,ha⟩ := (g.fiber (row e (l+n) (y-L x.val))).1
    obtain ⟨v,hv,rfl⟩ := row_exists p d (l+n) a
    refine ⟨⟨v+x.val, ?_⟩, by simpa⟩
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, map_add, sub_add_eq_sub_sub_swap]
    exact deepen_sub x.property (g.map hv) ((g.row_map hv).trans ha).symm
  choose f hf using step
  let s : S 0 := ⟨0, by simpa⟩
  let u (n : ℕ) : S n := Nat.rec s f n
  obtain ⟨x,hx⟩ := depth_limit (fun n => (u n).val) (fun n => hf n (u n))
  refine ⟨x, ?_, ?_⟩
  · have : Depth d (l+(0:ℕ)) (x-0) := hx 0
    simpa using this
  have v (n : ℕ) : Depth e (l+n) (y-L x) := by
    have h := (u n).property.sub (g.map (hx n))
    simpa using h
  symm; apply sub_eq_zero.mp
  funext i
  exact Laurent.eq_zero_of_fil fun a => (v (a-e i-l).toNat i).weaken (by omega)

/-- Finitely many possibilities modulo depth `m` for `x` of depth `l`
if `L x` vanishes modulo depth `m`. -/
lemma cover (l m : ℤ) :
    ∃ S : Set (I → Laurent p R), S.Finite ∧
      ∀ x, Depth d l x → Depth e m (L x) → ∃ z ∈ S, Depth d m (x-z) := by
  by_cases h : m ≤ l
  · exact ⟨{0}, Set.finite_singleton _, fun _ hx _ => ⟨0, rfl, by simpa using hx.weaken h⟩⟩
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, m = l+n := ⟨(m-l).toNat, by omega⟩
  clear h
  induction n with
  | zero =>
    exact ⟨{0}, Set.finite_singleton _, fun _ hx _ => ⟨0, rfl, by simpa⟩⟩
  | succ n ih =>
    obtain ⟨S,hs,cover⟩ := ih
    choose v hv hr using row_exists (R := R) p d (l+n)
    let F z := {a | G a = row e (l+n) (-L z)}
    refine ⟨⋃ z ∈ S, (fun a => z + v a) '' F z,
      hs.biUnion (fun _ _ => (g.fiber _).2.image _), fun x hx hl => ?_⟩
    rw [Nat.cast_succ, ← add_assoc] at hl ⊢
    obtain ⟨z,hz,hx⟩ := cover x hx (depth_succ.mp hl).1
    have hb : row d (l+n) (x-z) ∈ F z := by
      change G _ = _
      rw [← g.row_map hx]
      funext i
      have hp : Depth e (l+n+1) (L (x-z) - -L z) := by simpa using hl
      exact Laurent.fil_sub_iff.mp (hp i) _ (by omega)
    refine ⟨_, Set.mem_iUnion₂.mpr ⟨z,hz,_,hb,rfl⟩, ?_⟩
    rw [sub_add_eq_sub_sub]
    exact deepen_sub hx (hv _) (hr _).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Graded

end
end

/-! # Residue system in the Lang equation -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Weighted

variable {I : Type} (M : Weighted I) (d : I → ℤ)
variable (p : ℕ) {k : Type} [Field k]

/-- Graded map from depths d to target depths. -/
@[expose] def residue (x : I → k) (i : I) : k :=
  (if M.target d i = d i then x i else 0) -
  if M.target d i = M.weight i + d (M.perm i) then x (M.perm i)^p else 0

variable [Fact p.Prime] [CharP k p]

lemma residue_sub (x y : I → k) :
    M.residue d p (x - y) = M.residue d p x - M.residue d p y := by
  funext i
  simp only [Pi.sub_apply, residue, sub_pow_char]
  split_ifs <;> abel

variable [IsAlgClosed k]

open Polynomial

private lemma last (i : I) (c y : k) (m : ℕ) :
    let S := {x : k |
      (if M.target d i = d i then x else 0) -
      (if M.target d i = M.weight i + d (M.perm i)
        then (x^(p^m) + c)^p else 0) = y}
    S.Nonempty ∧ S.Finite := by
  -- The scalar equation is a nonconstant polynomial.
  dsimp
  by_cases h : M.target d i = M.weight i + d (M.perm i)

  · let q := p^m*p
    let A : Polynomial k := if M.target d i = d i then X else 0
    let P := A - (X^q + C (c^p)) - C y
    have hq : 1 < q := by
      dsimp [q]; rw [← pow_succ]
      exact one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.succ_ne_zero _)
    have cA : A.coeff q = 0 := by
      unfold A; split <;> simp [coeff_X, hq.ne]
    have cp : P.coeff q ≠ 0 := by
      have : q ≠ 0 := by omega
      simp [P,cA,coeff_C,this, -map_pow]
    have hp : 0 < P.degree := (show (0 : WithBot ℕ) < q from by exact_mod_cast (by omega : 0 < q)).trans_le
      (le_degree_of_ne_zero cp)
    have e (x : k) :
        ((if M.target d i = d i then x else 0) -
        (if M.target d i = M.weight i + d (M.perm i)
          then (x^(p^m) + c)^p else 0) = y) ↔ P.IsRoot x := by
      rw [ite_eq_left h, add_pow_char, ← pow_mul]
      simp only [P,IsRoot.def,eval_sub,eval_add,eval_pow,eval_X,eval_C, sub_eq_zero]
      unfold A q; split <;> simp
    classical
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root P hp.ne'
    refine ⟨⟨x,(e x).mpr hx⟩, (P.roots.toFinset.finite_toSet.subset ?_)⟩
    intro z hz
    exact Multiset.mem_toFinset.mpr ((mem_roots (ne_zero_of_degree_gt hp)).mpr ((e z).mp hz))
  · have h' : M.target d i = d i := (min_choice ..).resolve_right h
    simp [ite_eq_right h, ite_eq_left h']

private def offset (y : I → k) : ℕ → I → k
  | 0, _ => 0
  | n+1, i => (offset y n (M.perm i))^p + y i

variable [Fintype I]

lemma residue_fiber (h : M.Collected d) (y : I → k) :
    {x | M.residue d p x = y}.Nonempty ∧ {x | M.residue d p x = y}.Finite := by
  obtain ⟨r,hr⟩ := h.roots
  let root i := r.pos i = 0
  let c i := M.offset p y (r.pos i) i
  let val (z : k) i := z^(p^(r.pos i)) + c i
  have rp i : r.root (M.perm i) = r.root i := by
    simpa using (r.root_step (M.perm i)).symm
  have step i (hi : ¬ root i) : r.pos i = r.pos (M.perm i) + 1 := by
    unfold root at hi
    simpa [hi] using r.step (M.perm i)
  have base i (hi : root i) (z : k) : val z i = z := by
    unfold root at hi
    simp [val,c,hi,offset]
  have recur i (hi : ¬ root i) (z : k) :
      val z i = (val z (M.perm i))^p + y i := by
    dsimp only [val,c]
    rw [step i hi, offset, pow_succ, pow_mul, add_pow_char, add_assoc]
  have eqn (x : I → k) i (hi : ¬ root i) :
      M.residue d p x i = y i ↔ x i = (x (M.perm i))^p + y i := by
    simp only [residue,target,hr i hi,min_self,ite_true,sub_eq_iff_eq_add]
    rw [add_comm]
  let S i := {z : k |
      (if M.target d i = d i then z else 0) -
      (if M.target d i = M.weight i + d (M.perm i)
        then (val z (M.perm i))^p else 0) = y i}
  have s i : (S i).Nonempty ∧ (S i).Finite :=
    M.last d p i (c _) (y i) (r.pos _)
  constructor
  · choose z hz using fun i => (s i).1
    refine ⟨fun i => val (z (r.root i)) i, funext fun i => ?_⟩
    by_cases hi : root i
    · dsimp only [residue]
      rw [base i hi, rp, (r.pos_eq_zero i).mp hi]
      exact hz i
    · apply (eqn _ i hi).mpr
      rw [rp]
      exact recur i hi _
  · have fin i : ((fun z => val z i) '' S (r.root i)).Finite := (s _).2.image _
    refine (Set.Finite.pi' fin).subset ?_
    rintro x (hx : M.residue d p x = y) i
    have xv j : x j = val (x (r.root j)) j := by
      induction hj : r.pos j generalizing j with
      | zero =>
        rw [base j hj, (r.pos_eq_zero j).mp hj]
      | succ n ih =>
        have hn : ¬ root j := by simp [root,hj]
        rw [(eqn x j hn).mp (congrFun hx j), recur j hn,
          ih (M.perm j) (by have := step j hn; omega), rp]
    refine ⟨_, ?_, (xv i).symm⟩
    have v := xv (M.perm (r.root i))
    rw [rp,r.root_root] at v
    have e := congrFun hx (r.root i)
    unfold residue at e
    rw [v] at e; exact e

end OAI.NumberTheory.Langlands.LatticeModifications.Weighted
