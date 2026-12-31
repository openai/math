module

public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Regalia
public import OAI.NumberTheory.Langlands.AG.Grass
public import OAI.NumberTheory.Langlands.AG.Chern

import OAI.NumberTheory.Langlands.AG.Grass.Pullback

/-!
# Blowup polynomial restricts to the Chern polynomial
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Linen
open MvPolynomial Finset

variable {ι : Type} {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    {B : Regalia ι} {r : ℕ}

def dyad (B : Regalia ι) (r : ℕ) (y : ι → R) : MvPolynomial Bool R :=
  (C ((-1)^r)) * B.normal (fun i => C (y i) * X true) (X false)
def thread (B : Regalia ι) (r : ℕ) (y : ι → R) (i : ℕ) : R :=
  let p := dyad B r y
  ∑ v ∈ p.support, if i = v true then p.coeff v else 0

lemma thread_eq (h : B.Homog r) (y : ι → R) (f : R →+* S) (t d : S) :
    (-1)^r * B.normal (fun i => f (y i) * t) d =
    ∑ i ∈ range (r+1), f (thread B r y i) * (t^i * d^(r-i)) := by
  let p := dyad B r y
  have hom : p.IsHomogeneous r :=
    (h.homogeneous_normal _ (fun _ => isHomogeneous_C_mul_X ..) _ (isHomogeneous_X ..)).C_mul _
  have : (eval₂Hom f (fun b => cond b t d)) p =
      (-1)^r * B.normal (fun i => f (y i) * t) d := by
    unfold p dyad
    rw [map_mul,B.map_normal]
    simp [Function.comp_def]
  rw [← this]
  conv_lhs => rw [p.as_sum]
  simp only [thread, map_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun v hv => ?_
  have hdeg : v true + v false = r := by
    rw [hom.degree_eq_sum_deg_support hv]
    change _ = v.sum (fun _ n => n)
    rw [Finsupp.sum_fintype, Fintype.sum_bool]
    simp
  rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_bool,
    sum_eq_single_of_mem (v true) (mem_range.mpr (by omega))]
  · rw [ite_eq_left rfl, show r - v true = v false by omega]
    rfl
  · intro j _ ne
    simp [ne]

lemma thread_zero (h : B.Homog r) (m : B.Monic r) (y : ι → R) : thread B r y 0 = 1 := by
  have e := thread_eq h y (RingHom.id R) 0 1
  rw [sum_eq_single_of_mem 0 (by simp), show (fun i => (RingHom.id R) (y i) * 0) = 0
    from funext fun _ => mul_zero _, m.normal_empty, ← mul_pow] at e
  · simpa using e.symm
  · intro j _ ne
    simp [zero_pow ne]

end OAI.NumberTheory.Langlands.LatticeModifications.Linen

namespace OAI.NumberTheory.Langlands.LatticeModifications.Linen
open AG Space _root_.CategoryTheory Limits Finset

variable {r : ℕ}
section

variable {C : Type 1} [Category.{1} C] [HasPullbacks C] [BM C] [Biv C]
  {X Y : C} {f : Y ⟶ X} {o : Op f} {ξ : A Y}

lemma unbundle (h : o.ProjLaw ξ r) {a b : ℕ → A X}
    (e : ∑ i ∈ range r, ξ^i * A.pull f (a i) = ∑ i ∈ range r, ξ^i * A.pull f (b i))
    {i} (hi : i < r) : a i = b i := by
  refine A.ext fun T _ u x => ?_
  obtain ⟨U,v,p,s⟩ := obtain_pb f u
  have := h.proper.rep s
  have eq (c : ℕ → A X) :
      A.cap v (∑ j ∈ range r, ξ^j * A.pull f (c j)) (o.act s x) =
      ∑ j ∈ range r, o.projPut ξ s j (A.cap u (c j) x) := by
    rw [map_sum, LinearMap.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, Op.projPut, LinearMap.comp_apply, A.act_cap, ← s.w, ← A.cap_pull]
    rfl
  refine (h.basis s).injective (a := fun j => A.cap u (a j) x) (b := fun j => A.cap u (b j) x) ?_ i hi
  rw [← eq, ← eq,e]

lemma unroll (h : o.ProjLaw ξ r) {a b : ℕ → A X} (z : a 0 = b 0)
    (e : ∑ i ∈ range (r+1), A.pull f (a i) * (-ξ)^(r-i) =
      ∑ i ∈ range (r+1), A.pull f (b i) * (-ξ)^(r-i))
    {i} (hi : i ≤ r) : a i = b i := by
  let alt (a : ℕ → A X) i := (-1)^i * a (r-i)
  have eq (a : ℕ → A X) :
      ∑ i ∈ range (r+1), A.pull f (a i) * (-ξ)^(r-i) =
      ∑ i ∈ range (r+1), ξ^i * A.pull f (alt a i) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl (fun j hj => ?_)
    have := mem_range.mp hj
    rw [show r+1-1=r by omega, show r-(r-j)=j by omega]
    dsimp only [alt]
    rw [map_mul, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow, mul_neg_one,
      mul_comm]
  rw [eq, eq, sum_range_succ, sum_range_succ, show alt a r = alt b r by simp [alt,z],
     add_left_inj] at e
  by_cases hi0 : i = 0
  · exact hi0.symm ▸ z
  have g := unbundle h e (i := r-i) (by omega)
  dsimp only [alt] at g
  rw [show r-(r-i)=i by omega] at g
  exact ((isUnit_one.neg.pow _).mul_right_inj).mp g

end

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [ProjChowAPI k] [ChernAPI k] {X C : Space k}
  {ι : Type} {B : Regalia ι}

/-- A blowup principle, or simply a projectivization principle.
If a monic Regalia polynomial witnesses a relation on Proj(Q), its coefficients
on any restriction where Q has expected rank necessarily give signed Chern classes. -/
lemma projectivize {y : ι → A X} (hm : B.Monic r) (h : B.Homog r)
    (i : C ⟶ X) {Q : QC X}
    (hb : B.normal (A.pull (Grass.π Q 1) ∘ y) (-hyperplane Q) = 0)
    (rank : ((QC.pull i).obj Q).HasRank r)
    {j : ℕ} (hj : j ≤ r) :
    thread B r (A.pull i ∘ y) j = chern ((QC.pull i).obj Q) j := by
  refine unroll (projLaw rank) ((thread_zero h hm _).trans (chern_zero rank.isBundle).symm) ?_ hj
  rw [proj_relation rank]
  let E := (QC.pull i).obj Q
  have van : B.normal (A.pull (Grass.π E 1) ∘ A.pull i ∘ y) (-hyperplane E) = 0 := by
    let f := Grass.pullback i Q 1
    have := congrArg (A.pull f).toRingHom hb
    rw [B.map_normal,map_zero,map_neg] at this
    have key : (A.pull f).toRingHom (hyperplane Q) = hyperplane E :=
      (chern_pull (Grass.hasRank_Q ..).isBundle f 1).symm
    rw [key] at this
    refine (congrArg (B.normal · _) ?_).trans this
    exact funext fun a => (A.pull_comp (Grass.π E 1) i (y a)).symm.trans (A.pull_comp f (Grass.π Q 1) (y a))
  have eq := thread_eq h (A.pull i ∘ y) (A.pull (Grass.π E 1)).toRingHom 1 (-hyperplane E)
  simp only [mul_one, one_pow, one_mul] at eq
  exact eq.symm.trans ((congrArg ((-1)^r * ·) van).trans (mul_zero _))

lemma projectivize_eval {y : ι → A X} (hm : B.Monic r) (h : B.Homog r)
    (i : C ⟶ X) {Q : QC X}
    (hb : B.normal (A.pull (Grass.π Q 1) ∘ y) (-hyperplane Q) = 0)
    (rank : ((QC.pull i).obj Q).HasRank r)
    {S : Type*} [CommRing S] [Algebra ℚ S] (f : A C →+* S) (t : S) :
    B.normal (fun j => f ((A.pull i ∘ y) j) * t) (-1) =
      ∑ j ∈ range (r+1), f (chern ((QC.pull i).obj Q) j) * (-t)^j := by
  apply (isUnit_one.neg.pow r).mul_right_inj.mp
  rw [thread_eq h, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [projectivize hm h i hb rank (j := j) (by omega)]
  rw [show ((-1):S)^r = (-1)^(r-j) * (-1)^j by rw [← pow_add,show r-j+j=r by omega]]
  have e : t^j = (-1)^j * (-t)^j := by rw [← mul_pow,neg_mul_neg,one_mul]
  rw [e]
  ac_rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Linen
