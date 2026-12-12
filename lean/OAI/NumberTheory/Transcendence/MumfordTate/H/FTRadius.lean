module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.FTLink

/-!
# Finite colours in residue tubes

One coordinate at a time we move inside the tube, leaving the boundary
deleted. Within a finite Kummer class, two points of the punctured ball
give equivariant ends of a link.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.FT

open Arith.Local IsLocalRing PowerSeries PowerSeries.Tate

variable (K : Type) [NormedField K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
structure Fro (ℓ : ℕ) where
  σ : K →+* K
  norm (x) : ‖σ x‖ = ‖x‖
  nl : ‖(ℓ : K)‖ = 1
  q : ℕ
  gt : 1 < q
  mod (x : K) : ‖x‖ ≤ 1 → ‖σ x ^ q - x‖ < 1
  torsion (x : K) (n : ℕ) : x ^ ℓ^n = 1 → σ x ^ q = x

variable {K} {ℓ : ℕ}

abbrev inc : integers K →+* K := algebraMap _ _

namespace Fro

variable (F : Fro K ℓ)

def σO : integers K →+* integers K :=
  (F.σ.comp inc).codRestrict _ fun x => (F.norm (inc x)).le.trans x.property

instance : IsLocalHom F.σO where
  map_nonunit x := by
    rw [isUnit_iff_norm, isUnit_iff_norm]
    exact fun h => (F.norm (inc x)).symm.trans h

def σk : res K →+* res K := ResidueField.map F.σO

lemma σk_comp : F.σk.comp (residue _) = (residue _).comp F.σO := rfl

omit [IsUltrametricDist K] in
lemma finite_pow (k : Type) [Field k] : {x : k | x^F.q=x}.Finite := by
  have ne : (Polynomial.X : Polynomial k)^F.q - Polynomial.X ≠ 0 := by
    rw [sub_ne_zero]
    intro e
    apply_fun Polynomial.natDegree at e
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at e
    exact F.gt.ne' e
  simpa [Polynomial.IsRoot, sub_eq_zero] using Polynomial.finite_setOfPred_isRoot ne

lemma finite_σk : {x | F.σk x = x}.Finite := by
  refine (F.finite_pow _).subset ?_
  intro x hx
  change F.σk x = x at hx
  change x^F.q = x
  nth_rw 1 [← hx]
  obtain ⟨x,rfl⟩ := residue_surjective x
  change (residue _ (F.σO x))^F.q = _
  rw [← map_pow, residue_eq_iff_norm]
  exact F.mod x x.property

section

omit [IsUltrametricDist K]

variable [IsAlgClosed K]

def radical (x : K) := (IsAlgClosed.exists_pow_nat_eq x (Nat.sub_pos_of_lt F.gt)).choose

lemma rad_pow (x : K) : F.radical x ^ (F.q-1) = x :=
  (IsAlgClosed.exists_pow_nat_eq x (Nat.sub_pos_of_lt F.gt)).choose_spec

def colour (x : K) : K := F.σ (F.radical x) / F.radical x

lemma radical_zero {x : K} : F.radical x = 0 ↔ x = 0 := by
  simpa [F.rad_pow] using
    (pow_eq_zero_iff (Nat.sub_pos_of_lt F.gt).ne' (a := F.radical x)).symm

lemma colour_zero {x : K} : F.colour x = 0 ↔ x = 0 := by
  simp [colour, div_eq_zero_iff, radical_zero]

lemma colour_pow {x : K} (h : F.σ x = x) : F.colour x ^ F.q = F.colour x := by
  by_cases ne : x = 0
  · rw [F.colour_zero.mpr ne, zero_pow (Nat.ne_zero_of_lt F.gt)]
  unfold colour
  rw [← Nat.sub_add_cancel F.gt.le, pow_succ, div_pow, ← map_pow, rad_pow, h, div_self ne, one_mul]

variable [NeZero ℓ]

lemma roots_of_fixed {d : K} (fixed : F.σ d = d) (ne : d ≠ 0) :
    Roots F.σ ℓ (d^(F.q-1)) := by
  choose g hg using fun x : K => IsAlgClosed.exists_pow_nat_eq x (NeZero.pos ℓ)
  let r (i : ℕ) := g^[i] d
  have hr (i) : r (i+1) ^ ℓ = r i := by
    unfold r
    rw [Function.iterate_succ_apply', hg]
  refine ⟨fun i => F.σ (r i) ^ F.q / r i, ?_, fun i => ⟨?_,?_⟩⟩
  · beta_reduce
    rw [show r 0 = d from rfl, fixed, div_eq_iff ne, ← pow_succ, Nat.sub_add_cancel F.gt.le]
  · rw [div_pow, pow_right_comm, ← map_pow, hr]
  · have e : r i ^ ℓ^i = d := by
      induction i with
      | zero => rw [pow_zero,pow_one]; rfl
      | succ i ih => rwa [pow_succ', pow_mul, hr]
    have hf := F.torsion (F.σ (r i) / r i) i (by rw [div_pow, ← map_pow, e, fixed, div_self ne])
    have nz : r i ≠ 0 := by
      intro z
      exact ne (by rw [← e,z,zero_pow (NeZero.ne _)])
    have ns : F.σ (r i) ≠ 0 := (map_ne_zero F.σ).mpr nz
    rw [map_div₀, div_pow, div_eq_div_iff (pow_ne_zero _ ns) nz] at hf
    rw [map_div₀, map_pow, div_eq_div_iff ns nz, hf, mul_comm]

lemma roots_div {x y : K} (nx : x ≠ 0) (ny : y ≠ 0) (eq : F.colour x = F.colour y) :
    Roots F.σ ℓ (y/x) := by
  have nz := F.radical_zero.not.mpr nx
  have nw := F.radical_zero.not.mpr ny
  rw [colour,colour, div_eq_div_iff nz nw] at eq
  simpa [div_pow, rad_pow] using
    F.roots_of_fixed (d := F.radical y / F.radical x)
      (by rw [map_div₀, div_eq_div_iff ((map_ne_zero F.σ).mpr nz) nz, ← eq,mul_comm]) (div_ne_zero nw nz)

end

end Fro

namespace Tube

local notation "R" => localRing K
local notation "C₀" => algebraMap K (Tate K 1)

def const : integers K →+* R :=
  ((C₀).comp inc).codRestrict _ fun x => const_mem x.property

def out : R →+* Disc K := Disc.ι.comp (localRing K).subtype

def into : K →+* Disc K := Disc.ι.comp C₀

lemma out_const : out.comp const = into.comp (inc (K := K)) := rfl

variable (F : Fro K ℓ)

def τ : R →+* R :=
  ((twist F.norm).comp (localRing K).subtype).codRestrict _ fun x => twist_local F.norm x.property

lemma out_τ : out.comp (τ F) = (Disc.twist F.norm).comp out :=
  RingHom.ext fun x => (Disc.twist_ι F.norm x.val).symm

lemma τ_const : (τ F).comp const = const.comp F.σO :=
  RingHom.ext fun x => Subtype.ext (twist_const F.norm (inc x))

variable [CompleteSpace K]

instance : IsLocalHom (τ F) where
  map_nonunit x := by
    contrapose!
    rw [local_nonunit, local_nonunit]
    exact fun h => (norm_twist F.norm x.val).trans_lt h

def ev {a : K} (n : ‖a‖ ≤ 1) : R →+* integers K :=
  ((eval (K := K) n).toRingHom.comp (localRing K).subtype).codRestrict _
    fun x => (norm_eval_le n x.val).trans (local_bound x)

instance {a : K} (n : ‖a‖ ≤ 1) : IsLocalHom (ev n) where
  map_nonunit x := by
    contrapose!
    rw [local_nonunit, ← mem_nonunits_iff, ← mem_maximalIdeal, mem_maximalIdeal_iff_norm]
    exact fun h => (norm_eval_le n x.val).trans_lt h

lemma ev_const {a : K} (n : ‖a‖ ≤ 1) : (ev n).comp const = RingHom.id _ :=
  RingHom.ext fun x => Subtype.ext ((eval n).commutes (inc x))

lemma eval_out {a : K} (n : ‖a‖ ≤ 1) (h : a ≠ 0) :
    (Disc.eval n h).comp out = inc.comp (ev n) :=
  RingHom.ext fun x => Disc.eval_ι n h x.val

def red : R →+* res K := (residue _).comp (ev (a := 1) (by simp))

instance : IsLocalHom (red (K := K)) := by unfold red; infer_instance

lemma red_const : red.comp const = residue (integers K) := by
  rw [red, RingHom.comp_assoc, ev_const, RingHom.comp_id]

lemma surj : Function.Surjective (red (K := K)) :=
  fun x => by
    obtain ⟨y,rfl⟩ := residue_surjective x
    exact ⟨_, DFunLike.congr_fun red_const y⟩

lemma red_ext (g h : R →+* res K) [IsLocalHom g] [IsLocalHom h]
    (e : g.comp const = h.comp const) : g = h := by
  apply RingHom.ext
  intro x
  obtain ⟨a,ha,hx⟩ := x.property.2
  let b : integers K := ⟨a,ha⟩
  have nm : ¬ IsUnit (x - const b) := (local_nonunit _).mpr hx
  have eq (f : R →+* res K) [IsLocalHom f] : f x = f (const b) := by
    rw [← sub_eq_zero, ← map_sub]
    exact not_not.mp fun ne => nm (IsUnit.of_map f _ (isUnit_iff_ne_zero.mpr ne))
  rw [eq g,eq h]
  exact DFunLike.congr_fun e b

lemma red_ev {a : K} (n : ‖a‖ ≤ 1) : (residue _).comp (ev n) = red := by
  apply red_ext
  rw [RingHom.comp_assoc, ev_const, red_const, RingHom.comp_id]

lemma red_τ : red.comp (τ F) = F.σk.comp red := by
  apply red_ext
  rw [RingHom.comp_assoc, τ_const, ← RingHom.comp_assoc, red_const,
    RingHom.comp_assoc, red_const, F.σk_comp]

/-- Allowable coordinate, reducing to r, avoiding zero if a boundary coordinate. -/
structure Good (r : res K) (boundary : Prop) (x : integers K) : Prop where
  fix : F.σO x = x
  res : residue _ x = r
  avoids : boundary → inc x ≠ 0

structure Line (r : res K) (boundary : Prop) (x : R) : Prop where
  fix : τ F x = x
  res : red x = r
  avoids : boundary → IsUnit (out x)

variable {F} {r : res K} {P : Prop} {x y c : integers K}

lemma constant (hx : Good F r P x) : Line F r P (const x) where
  fix := (DFunLike.congr_fun (τ_const F) x).trans (congrArg const hx.fix)
  res := (DFunLike.congr_fun red_const x).trans hx.res
  avoids h := (isUnit_iff_ne_zero.mpr (hx.avoids h)).map into

variable [IsAlgClosed K] [NeZero ℓ]

lemma straight (hx : Good F r P x)
    (hc : Good F r False c) (hc' : P → c = 0) (ne : x ≠ y)
    (eq : F.colour (inc (x-c)) = F.colour (inc (y-c))) (le : ‖y-c‖ ≤ ‖x-c‖) :
    ∃ (a : K) (n : ‖a‖ ≤ 1), a ≠ 0 ∧ Roots F.σ ℓ a ∧
      ∃ t, Line F r P t ∧ ev (a := 1) (by simp) t = x ∧ ev n t = y := by
  let u := x-c
  let v := y-c
  have iff : inc u = 0 ↔ inc v = 0 := by rw [← F.colour_zero, ← F.colour_zero (x := inc v), eq]
  have nx : inc u ≠ 0 := fun z => ne (sub_left_injective (show u = v from
    Subtype.ext (z.trans (iff.mp z).symm)))
  have ny := iff.not.mp nx
  have n : ‖inc v / inc u‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr nx)]
    exact le
  let z : R := ⟨C₀ (inc u) * var, small_mem (by
    rw [norm_mul, norm_algebraMap', norm_var, mul_one]
    exact residue_eq_iff_norm.mp (hx.res.trans hc.res.symm))⟩
  let t := z + const c
  have ev_t {a : K} (b : ‖a‖ ≤ 1) : inc (ev b t) = inc u * a + inc c := by
    change eval b (C₀ (inc u) * var + C₀ (inc c)) = _
    simp
  have one : ‖(1 : K)‖ ≤ 1 := by simp
  have left : ev one t = x := Subtype.ext ((ev_t one).trans (by simp [u]))
  have right : ev n t = y := Subtype.ext ((ev_t n).trans (by
    rw [mul_div_cancel₀ _ nx]; simp [v]))
  refine ⟨_, n, div_ne_zero ny nx, F.roots_div nx ny eq, t, ⟨?_,?_,?_⟩, left, right⟩
  · have fu : F.σ (inc u) = inc u := congrArg inc (show F.σO u = u by simp [u,hx.fix,hc.fix])
    have fixed : τ F z = z := Subtype.ext (show twist F.norm (C₀ (inc u) * var) = _ by
      rw [map_mul, twist_const, twist_var, fu])
    rw [show t = z + const c from rfl, map_add, fixed, (constant hc).fix]
  · rw [← red_ev one, RingHom.comp_apply, left, hx.res]
  · intro h
    have : t = z := by simp only [t, hc' h, map_zero, add_zero]
    rw [this]
    change IsUnit (Disc.ι (C₀ (inc u) * var))
    rw [map_mul]
    exact ((isUnit_iff_ne_zero.mpr nx).map into).mul Disc.unit

lemma finite_product {I α β : Type} [Finite I] [Finite β]
    {X : I → Type} (shade : ∀ i, X i → β) (mark : (∀ i, X i) → α)
    (h : ∀ (x y : ∀ i, X i) (i), (∀ j, j ≠ i → x j = y j) → x i ≠ y i →
      shade i (x i) = shade i (y i) → mark x = mark y) :
    (Set.range mark).Finite := by
  classical
  let _ := Fintype.ofFinite I
  have eq (s : Finset I) (x y) (hs : ∀ i ∉ s, x i = y i)
      (e : ∀ i, shade i (x i) = shade i (y i)) : mark x = mark y := by
    induction s using Finset.induction_on generalizing x with
    | empty => exact congrArg mark (funext (fun i => hs i (by simp)))
    | @insert i s _ ih =>
      let z := Function.update x i (y i)
      have ht : z i = y i := Function.update_self ..
      have off (j) (ne : j ≠ i) : x j = z j := (Function.update_of_ne ne ..).symm
      refine Eq.trans (b := mark z) ?_ (ih z (fun j hj => ?_) (fun j => ?_))
      · by_cases p : x i = z i
        · refine congrArg mark (funext fun j => ?_)
          rcases eq_or_ne j i with rfl|ne
          · exact p
          · exact off j ne
        exact h x z i off p (by rw [ht,e])
      · rcases eq_or_ne j i with rfl|ne
        · exact ht
        rw [← off j ne]
        exact hs j (by simp [ne,hj])
      · rcases eq_or_ne j i with rfl|ne
        · rw [ht]
        rw [← off j ne,e]
  choose g hg using fun m : Set.range mark => m.property
  refine Set.finite_coe_iff.mp (Finite.of_injective (fun m i => shade i (g m i)) ?_)
  intro a b e
  exact Subtype.ext ((hg a).symm.trans ((eq Finset.univ _ _ (by simp) (congrFun e)).trans (hg b)))

variable (F) {I : Type}

abbrev Tuple (r : I → res K) (b : I → Prop) :=
  ∀ i, {x // Good F (r i) (b i) x}

variable {F} [Finite I]

lemma finite {r : I → res K} {b : I → Prop} (zero : ∀ i, b i → r i = 0)
    {α : Type} (mark : Tuple F r b → α)
    (move : ∀ (x y : Tuple F r b) (a : K) (n : ‖a‖ ≤ 1), a ≠ 0 → Roots F.σ ℓ a →
      ∀ t : I → R, (∀ i, Line F (r i) (b i) (t i) ∧
        ev (a := 1) (by simp) (t i) = (x i).val ∧ ev n (t i) = (y i).val) →
        mark x = mark y) : (Set.range mark).Finite := by
  classical
  rcases isEmpty_or_nonempty (Tuple F r b) with _ | ⟨⟨u⟩⟩
  · exact Set.finite_range _
  choose c hc hc' using (show ∀ i, ∃ z, Good F (r i) False z ∧ (b i → z = 0) from by
    intro i
    by_cases h : b i
    · exact ⟨0, ⟨map_zero _, by rw [map_zero,zero i h], False.elim⟩, fun _ => rfl⟩
    · exact ⟨(u i).val, ⟨(u i).property.fix, (u i).property.res, False.elim⟩,
        fun e => (h e).elim⟩)
  let shade (i) (x : {x // Good F (r i) (b i) x}) : {z : K // z^F.q = z} :=
    ⟨F.colour (inc (x.val - c i)), F.colour_pow (congrArg inc
      (show F.σO (x.val-c i) = _ by rw [map_sub,x.property.fix,(hc i).fix]))⟩
  have : Finite {z : K // z^F.q = z} := (F.finite_pow K).to_subtype
  refine finite_product shade mark ?_
  intro x y i
  have go (x y : Tuple F r b) (same : ∀ j, j ≠ i → x j = y j) (ne : x i ≠ y i)
      (eq : shade i (x i) = shade i (y i))
      (le : ‖(y i).val-c i‖ ≤ ‖(x i).val-c i‖) : mark x = mark y := by
    obtain ⟨a,n,nz,roots,t,line,lft,rgt⟩ :=
      straight (x i).property (hc i) (hc' i) (fun e => ne (Subtype.ext e))
        (congrArg Subtype.val eq) le
    refine move x y a n nz roots
      (Function.update (fun j => const (x j).val) i t) (fun j => ?_)
    rcases eq_or_ne j i with rfl|h
    · rw [Function.update_self]
      exact ⟨line,lft,rgt⟩
    rw [Function.update_of_ne h, ← same j h]
    exact ⟨constant (x j).property,
      DFunLike.congr_fun (ev_const _) _, DFunLike.congr_fun (ev_const _) _⟩
  intro same ne eq
  exact (le_total ..).elim (go x y same ne eq)
    fun h => (go y x (fun j p => (same j p).symm) ne.symm eq.symm h).symm

end Tube

end OAI.NumberTheory.Transcendence.MumfordTate.H.FT
