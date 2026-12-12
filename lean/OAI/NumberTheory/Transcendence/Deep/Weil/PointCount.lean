module

public import OAI.NumberTheory.Transcendence.Deep.Weil.Coordinate
public import OAI.NumberTheory.Transcendence.Deep.Weil.PencilSpec
import Mathlib.FieldTheory.Separable

/-!
# Point counts

Finiteness for coordinate Frobenius. Explicit counts on projective space
and on a split quadric.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep.Weil

variable {S : Setting} {n : ℕ} {ι : Type}

def fixedField (S : Setting) (n : ℕ) : Subfield S.k :=
  (iterateFrobenius S.k S.p n).eqLocusField (.id S.k)

lemma fixedField_fixed (x : fixedField S n) : iterateFrobenius S.k S.p n x = x := x.property

open Polynomial in
lemma card_field (S : Setting) (hn : 0 < n) :
    Nat.card (fixedField S n) = S.p^n := by
  let f : Polynomial S.k := X^(S.p^n) - X
  have deg : f.natDegree = S.p^n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow,natDegree_X]
    exact S.one_lt hn
  have sep : f.Separable := by
    rw [separable_def,derivative_sub,derivative_X_pow,derivative_X]
    simp [CharP.cast_eq_zero, hn.ne']
    exact ⟨0,-1, by simp⟩
  have eq : (fixedField S n : Set S.k) = f.rootSet S.k := by
    ext x
    rw [mem_rootSet_of_ne sep.ne_zero]
    change iterateFrobenius S.k S.p n x = x ↔ _
    simp [f,iterateFrobenius_def, sub_eq_zero]
  change Nat.card (fixedField S n : Set S.k) = _
  rw [eq,Nat.card_eq_fintype_card, card_rootSet_eq_natDegree sep (IsAlgClosed.splits _),deg]

lemma finite_field (S : Setting) (hn : 0 < n) : Finite (fixedField S n) :=
  Nat.finite_of_card_ne_zero (by rw [card_field S hn]; exact (zero_lt_one.trans (S.one_lt hn)).ne')

namespace Cone

open PSpace

variable {X : SchFT S.O} {f : SpecEnd X}
  {a : (special X).X ⟶ PSpace ι}

local notation "K" => fixedField S n

def overVec (v : ι → K) : ι → S.k := fun i => v i

lemma norm_rep (h : Coord n f a) (x : Fixed f) :
    ∃ i, ∃ v : ι → K, v i = 1 ∧ Rep (coordPt X a x.val) (overVec v) := by
  obtain ⟨i,hi⟩ := exists_inChart (coordPt X a x.val)
  refine ⟨i,fun j => ⟨normVec i (coordPt X a x.val) j, ?_⟩,
    Subtype.ext hi.normVec_self, hi.rep⟩
  change iterateFrobenius S.k S.p n _ = _
  rw [← hi.normVec_map, ← h.action,x.property]
  rfl

lemma finite [Finite ι] (hn : 0 < n) (ha : Embeds (special X) a) (h : Coord n f a) :
    Finite (Fixed f) := by
  have := finite_field S hn
  choose i v _ hv using norm_rep h
  exact Finite.of_injective v (fun x y e => Subtype.ext (ha.inj
    ((hv x).unique (e.symm ▸ hv y))))

lemma fixed_of_rep (ha : Embeds (special X) a) (h : Coord n f a)
    (x : Pts X) (v : ι → K) (hv : Rep (coordPt X a x) (overVec v)) :
    act f x = x := by
  apply ha.inj
  rw [h.action]
  exact (hv.map _).unique (by
    rw [show iterateFrobenius S.k S.p n ∘ overVec v = overVec v from funext fun i =>
      fixedField_fixed (v i)]
    exact hv)

lemma card_ne {A : Type} [Finite A] (a : A) :
    Nat.card {x // x ≠ a} + 1 = Nat.card A := by
  classical
  let := Fintype.ofFinite A
  simpa only [Nat.card_eq_fintype_card, Fintype.card_option] using
    Nat.card_congr (Equiv.optionSubtypeNe a)

lemma count_cone [Finite ι] (hn : 0 < n) (ha : Embeds (special X) a)
    (h : Coord n f a)
    (good : (ι → K) → Prop) (h₀ : good 0)
    (hg : ∀ v y, Rep y (overVec v) → (y ∈ Set.range (coordPt X a) ↔ good v)) :
    (S.p^n - 1) * count f + 1 = Nat.card (Subtype good) := by
  have := finite_field S hn
  choose i v hv hr using norm_rep h
  let z : Subtype good := ⟨0,h₀⟩
  let map (p : {c : K // c ≠ 0} × Fixed f) := p.1.val • v p.2
  have value p : map p (i p.2) = p.1.val := by simp [map,hv]
  have rep p : Rep (coordPt X a p.2.val) (overVec (map p)) :=
    (hr p.2).unit_smul (Units.mk0 (p.1.val : S.k) (fun hc => p.1.property (Subtype.ext hc)))
  let lift p : {w // w ≠ z} :=
    ⟨⟨map p,(hg _ _ (rep p)).mp ⟨_,rfl⟩⟩,fun he => p.1.property
      ((value p).symm.trans (congrArg (fun w : Subtype good => w.val (i p.2)) he))⟩
  have card : S.p^n - 1 = Nat.card {c : K // c ≠ 0} :=
    by rw [← card_field S hn]; have := card_ne (0 : K); omega
  rw [card,count, ← Nat.card_prod, ← card_ne z]
  refine congrArg (·+1) (Nat.card_congr (Equiv.ofBijective lift ⟨?_,?_⟩))
  · intro p q he
    have e : map p = map q := congrArg (fun w => w.val.val) he
    have ex : p.2 = q.2 := Subtype.ext (ha.inj ((rep p).unique (by rw [e];exact rep q)))
    exact Prod.ext (Subtype.ext (by rw [← value, ← value, e, ex])) ex
  · rintro ⟨⟨w,hw⟩,hne⟩
    have hnz : w ≠ 0 := fun he => hne (Subtype.ext he)
    have hu : Unimod (overVec w) := by
      rw [unimod_iff]
      by_contra! hh
      exact hnz (funext fun j => Subtype.ext (not_not.mp (fun hz =>
        hh j (isUnit_iff_ne_zero.mpr hz))))
    obtain ⟨y,hy⟩ := hu.exists_pt
    obtain ⟨x,rfl⟩ := (hg w y hy).mpr hw
    let b : Fixed f := ⟨x, fixed_of_rep ha h x w hy⟩
    have e : w (i b) • v b = w := by
      funext j
      have he : w (i b) * v b j = w j * v b (i b) :=
        Subtype.ext (hy.cross (hr b) (i b) j)
      rw [hv,mul_one] at he
      exact he
    have nz : w (i b) ≠ 0 := fun h0 => hnz (by rw [h0,zero_smul] at e; exact e.symm)
    exact ⟨(⟨_,nz⟩,b), Subtype.ext (Subtype.ext e)⟩

end Cone

variable {X : SchFT S.O} {f : SpecEnd X}

lemma Coordinate.traceable (h : Coordinate n f) (hn : 0 < n) :
    IsTraceable f := by
  obtain ⟨_,_,_,ha,h⟩ := h
  exact ⟨h.jet ha hn, Cone.finite hn ha h⟩

lemma countP (S : Setting) (ι : Type) [Finite ι] (hn : 0 < n) :
    (S.p^n - 1) * count (PEnd S ι n) + 1 = (S.p^n)^Nat.card ι := by
  rw [Cone.count_cone hn space_embeds coordP (fun _ => True) trivial]
  · rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial)),
      Nat.card_fun, card_field S hn]
  · intro _ y _
    exact iff_true_intro ⟨PSpace.relPtLift _ y, by rw [pt_space,PSpace.relPt_lift]⟩

lemma count_line (S : Setting) (hn : 0 < n) :
    count (PEnd S (Fin 2) n) = 1 + S.p^n := by
  have e := countP S (Fin 2) hn
  rw [Nat.card_fin] at e
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (S.one_lt hn).le
  apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt (S.one_lt hn))
  rw [← add_left_inj 1,e,hk,Nat.add_sub_cancel_left]
  ring

namespace Quad

variable {d : ℕ}

section

variable {K : Type} [Field K]

def good (v : Pencil.Coord d → K) : Prop :=
  ∑ j, v (false,j) * v (true,j) = 0

private def fibers :
    {v : Pencil.Coord d → K // good v} ≃ Σ x : Fin d → K, {y // dotProduct x y = 0} where
  toFun v := ⟨fun i => v.val (false,i), ⟨fun i => v.val (true,i), v.property⟩⟩
  invFun p := ⟨fun | (false,i) => p.1 i | (true,i) => p.2.val i, p.2.property⟩
  left_inv _ := Subtype.ext (funext fun | (false,_) => rfl | (true,_) => rfl)
  right_inv _ := rfl

private lemma dot_card (x : Fin d → K) (hx : x ≠ 0) :
    Nat.card K * Nat.card {y // dotProduct x y = 0} = (Nat.card K)^d := by
  let f := dotProductBilin K K x
  have hf : f ≠ 0 := by
    intro h
    apply hx
    funext i
    have e : dotProduct x (Pi.single i 1) = 0 :=
      DFunLike.congr_fun h (Pi.single i 1)
    rwa [dotProduct_single,mul_one] at e
  have h := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker f)
  rw [Nat.card_fun,Nat.card_fin,Nat.card_congr (f.quotKerEquivOfSurjective
    (LinearMap.surjective_of_ne_zero hf)).toEquiv, mul_comm] at h
  exact h.symm

lemma card_cone (K : Type) [Field K] [Finite K] (d : ℕ) :
    Nat.card K * Nat.card {v : Pencil.Coord d → K // good v} =
      (Nat.card K)^(2*d) + (Nat.card K-1) * (Nat.card K)^d := by
  classical
  let := Fintype.ofFinite K
  let q := Nat.card K
  have eq (x : Fin d → K) :
      q * Nat.card {y // dotProduct x y = 0} =
        q^d + if x = 0 then (q-1) * q^d else 0 := by
    split
    · subst x
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv zero_dotProduct), Nat.card_fun,Nat.card_fin]
      change q * q^d = _
      rw [← one_add_mul, Nat.add_sub_of_le (show 1 ≤ q from Nat.card_pos)]
    · exact (dot_card x ‹_›).trans (add_zero _).symm
  rw [Nat.card_congr fibers,Nat.card_sigma, Finset.mul_sum,
    Finset.sum_congr rfl (fun x _ => eq x), Finset.sum_add_distrib,
    Finset.sum_const,nsmul_eq_mul,Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
    Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fin,
    two_mul,pow_add,Nat.cast_id]

end

open PSpace

private lemma good_iff (v : Pencil.Coord d → fixedField S n) :
    good (Cone.overVec v) ↔ good v := by
  have inj := (fixedField S n).subtype.injective
  rw [good,good, ← map_eq_zero_iff _ inj, map_sum]
  simp_rw [map_mul]
  rfl

variable (j : X ⟶ Pencil.Space S.O d)

private lemma proj_eq (x : Pts X) :
    coordPt X ((red j).hom ≫ spaceCoord S _) x = relPt (j.pt x) := by
  rw [← pt_space, coordPt,coordPt,up_red,Scheme.pt.pt_comp]
  rfl

private lemma image_iff (e : Pencil.QuadEquation j)
    (v : Pencil.Coord d → fixedField S n)
    (y : (PSpace (Pencil.Coord d)).pt S.k) (hy : Rep y (Cone.overVec v)) :
    y ∈ Set.range (coordPt X ((red j).hom ≫ spaceCoord S _)) ↔ good v := by
  obtain ⟨y,rfl⟩ := (relPtEquiv _ (Sp.pt S.σ)).surjective y
  rw [← good_iff, good, ← e _ _ y _ hy,
    Set.mem_range,Set.mem_range]
  refine exists_congr fun x => ?_
  rw [proj_eq]
  exact relPt_injective.eq_iff

lemma card_index (d : ℕ) : Nat.card (Pencil.Coord d) = 2*d := by simp [Pencil.Coord]

/-- The split quadric count, compared to ambient projective space. -/
lemma count_eq [IsClosedImmersion j.hom] (hn : 0 < n)
    (e : Pencil.QuadEquation j)
    (hc : f ≫ red j = red j ≫ PEnd S _ n) :
    S.p^n * count f + 1 = count (PEnd S (Pencil.Coord d) n) + (S.p^n)^d := by
  have := finite_field S hn
  have H := card_cone (fixedField S n) d
  rw [← Cone.count_cone hn (space_embeds.pre (red j)) (coordP.pre _ hc)
    good (by simp [good]) (image_iff j e), card_field S hn] at H
  have G := countP S (Pencil.Coord d) hn
  rw [card_index] at G
  rw [← G, mul_add, mul_one, mul_left_comm] at H
  apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt (S.one_lt hn))
  rw [mul_add,mul_add,mul_one, ← add_left_inj 1,add_assoc,
    Nat.sub_add_cancel (S.one_lt hn).le,H, add_right_comm]

end Quad

end OAI.NumberTheory.Transcendence.Deep.Weil
