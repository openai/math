module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Sheen
public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.LatticeModifications.BSCourt
public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Palace
public import OAI.NumberTheory.Langlands.AG.Grass

/-!
# Palace Chow induction.

* Rise: target properties (including generation by a span of lines).
* Dome: convenience projective-bundle step package.
* Dome.pb: expansion via ProjLaw.
* Integral for auxiliary factors via Fubini.
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto
open AG _root_.CategoryTheory
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]

open Space
variable [ChernAPI k] {X Y : Space k} {d : ℕ}

/-- Expressions built from the first Chern classes of lines in S. -/
inductive Rays (S : Set (Pic X)) : ℕ → A X → Prop
  | tick {x} : x ∈ S → Rays S 1 (sheen x)
  | const (c) : Rays S 0 (algebraMap ℚ _ c)
  | zero {i} : Rays S i 0
  | add {i x y} : Rays S i x → Rays S i y → Rays S i (x+y)
  | sub {i x y} : Rays S i x → Rays S i y → Rays S i (x-y)
  | mul {i j x y} : Rays S i x → Rays S j y → Rays S (i+j) (x*y)

variable {S : Set (Pic X)} {x : A X} {i : ℕ}

lemma Rays.pull {T} (h : Rays S i x) (f : Y ⟶ X)
    (hS : Set.MapsTo (Pic.pull f) S T) : Rays T i (A.pull f x) := by
  induction h with
  | tick hx => rw [← sheen_pull]; exact .tick (hS hx)
  | const c => rw [AlgHom.commutes]; exact .const _
  | zero => rw [map_zero]; exact .zero
  | add _ _ h g => rw [map_add]; exact .add h g
  | sub _ _ h g => rw [map_sub]; exact .sub h g
  | mul _ _ h g => rw [map_mul]; exact .mul h g

lemma Rays.pow (h : Rays S 1 x) (r : ℕ) : Rays S r (x^r) := by
  induction r with

  | zero => rw [pow_zero]; simpa using (Rays.const (S := S) 1)
  | succ r ih => rw [pow_succ]; exact .mul ih h

lemma Rays.sum {s : Finset ℕ} {a : ℕ → A X} (h : ∀ j ∈ s, Rays S i (a j)) :
    Rays S i (∑ j ∈ s, a j) := by
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact .add (h _ (Finset.mem_insert_self ..)) (ih fun _ hx => h _ (Finset.mem_insert_of_mem hx))

abbrev weigh (X : Space k) := (flatOp (toPt X)).integral

structure Rise (X : Space k) (d : ℕ) (S : Set (Pic X)) : Prop where
  smooth : BSmooth (toPt X) d
  proper : BProper (toPt X)
  generate {x : A X} {i : ℕ} : x.HasDegree (i : ℤ) → Rays S i x
  outside {x : A X} {i : ℤ} : x.HasDegree i → i ∉ Set.Icc 0 (d : ℤ) → x = 0
  test {x : A X} : x.HasDegree (d : ℤ) → weigh X x = 0 → x = 0
  full : ∃ x : A X, x.HasDegree (d : ℤ) ∧ weigh X x = 1

structure Dome (f : X ⟶ Y) (r : ℕ) (ξ : A X) : Prop where
  smooth : BSmooth f r
  proper : BProper f
  degree : ξ.HasDegree 1
  full : (flatOp f).integral (ξ^r) = 1
  expand {x : A X} {i : ℤ} : x.HasDegree i → ∃ a : ℕ → A Y,
    (∀ j ≤ r, (a j).HasDegree (i-j)) ∧
    x = ∑ j ∈ Finset.range (r+1), A.pull f (a j) * ξ^j

variable [FlatBasic k] {f : X ⟶ Y} {r : ℕ} {ξ : A X}

omit [ChernAPI k] in
lemma weigh_push (sy : BSmooth (toPt Y) d) (py : BProper (toPt Y))
    (s : BSmooth f r) (p : BProper f) (z : A X) :
    weigh X z = weigh Y ((flatOp f).integral z) := by
  unfold weigh
  rw [← flatOp_thenAs sy.flat s.flat (show f ≫ toPt Y = toPt X from rfl),
    Op.integral_thenAs _ _ py p]
lemma Rise.step (b : Rise Y d (Pic.pull f ⁻¹' S))
    (h : Dome f r ξ) (ray : Rays S 1 ξ) : Rise X (d+r) S := by
  have eq (x : A Y) : weigh X (A.pull f x * ξ^r) = weigh Y x := by
    rw [weigh_push b.smooth b.proper h.smooth h.proper, Op.integral_pull_mul _ h.proper,
      h.full, mul_one]
  refine ⟨?_, h.proper.comp b.proper, ?_, ?_, ?_, ?_⟩
  · rw [Nat.add_comm]
    exact h.smooth.comp b.smooth
  · intro x i hx
    obtain ⟨a,ha,rfl⟩ := h.expand hx
    refine Rays.sum fun j hj => ?_
    have e := ha j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    by_cases l : j ≤ i
    · rw [← Nat.cast_sub l] at e
      exact Nat.sub_add_cancel l ▸ Rays.mul ((b.generate e).pull f fun _ => id) (ray.pow j)
    · rw [b.outside e (by rw [Set.mem_Icc]; omega), map_zero, zero_mul]
      exact Rays.zero
  · intro x i hx out
    rw [Set.mem_Icc] at out
    obtain ⟨a,ha,rfl⟩ := h.expand hx
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [b.outside (ha j (by omega)) (by rw [Set.mem_Icc]; omega), map_zero, zero_mul]
  · intro x hx z
    obtain ⟨a,ha,rfl⟩ := h.expand hx
    have t : ∑ j ∈ Finset.range r, A.pull f (a j) * ξ^j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [b.outside (ha j hj.le) (by rw [Set.mem_Icc]; omega), map_zero, zero_mul]
    rw [Finset.sum_range_succ, t, zero_add] at z ⊢
    rw [eq] at z
    rw [b.test (by simpa using ha r le_rfl) z, map_zero, zero_mul]
  · obtain ⟨x,hx,y⟩ := b.full
    exact ⟨_, by simpa using (hx.pull f).mul (h.degree.pow r), (eq x).trans y⟩

omit [ChernAPI k] in
lemma Dome.iso (e : X ≅ Y) : Dome e.hom 0 0 where
  smooth := .iso _
  proper := .iso _
  degree := (Op.mem_graded).mp (Submodule.zero_mem _)
  full := by rw [pow_zero, flatOp_iso, BEquiv.integral_one]
  expand {x i} h := by
    refine ⟨fun _ => A.pull e.inv x, ?_, ?_⟩
    · rintro (_|j) hj
      · simpa using h.pull e.inv
      · omega
    · rw [Finset.sum_range_one, pow_zero, mul_one, ← A.pull_comp, Iso.hom_inv_id, A.pull_id]

omit [FlatBasic k]

open MvPolynomial
variable {ι : Type} {L : ι → QC.Line X}

lemma PicGenerated.polynomial {x} (h : PicGenerated L x) :
    ∃ p : MvPolynomial ι ℚ, p.IsHomogeneous 1 ∧ aeval (fun j => c1 (L j)) p = sheen x := by
  induction h with
  | line j => exact ⟨_, isHomogeneous_X _ j, aeval_X ..⟩
  | zero => exact ⟨0, isHomogeneous_zero _ _ _, by rw [map_zero, map_zero]⟩
  | add _ _ hx hy =>
    obtain ⟨p,hp,ep⟩ := hx
    obtain ⟨q,hq,eq⟩ := hy
    exact ⟨_, hp.add hq, by rw [map_add, ep, eq, map_add]⟩
  | root n nz _ ih =>
    obtain ⟨p,hp,ep⟩ := ih
    refine ⟨_, (isHomogeneous_C _ (n : ℚ)⁻¹).mul hp, ?_⟩
    rw [map_mul, aeval_C, ep, map_zsmul, ← Algebra.smul_def, ← Int.cast_smul_eq_zsmul ℚ,
      inv_smul_smul₀ (by exact_mod_cast nz)]

lemma Rise.panorama (b : Rise X d (picSpan L)) : Panorama X d L where
  bsmooth := b.smooth
  bproper := b.proper
  outside := b.outside
  top_test := b.test
  top_one := b.full
  generate h := by
    have g := b.generate h
    clear h
    induction g with
    | tick x => exact PicGenerated.polynomial x
    | const c => exact ⟨_, isHomogeneous_C _ c, aeval_C ..⟩
    | zero => exact ⟨0, isHomogeneous_zero _ _ _, map_zero _⟩
    | add _ _ hx hy =>
      obtain ⟨p,hp,ep⟩ := hx
      obtain ⟨q,hq,eq⟩ := hy
      exact ⟨_, hp.add hq, by rw [map_add, ep, eq]⟩
    | sub _ _ hx hy =>
      obtain ⟨p,hp,ep⟩ := hx
      obtain ⟨q,hq,eq⟩ := hy
      exact ⟨_, hp.sub hq, by rw [map_sub, ep, eq]⟩
    | mul _ _ hx hy =>
      obtain ⟨p,hp,ep⟩ := hx
      obtain ⟨q,hq,eq⟩ := hy
      exact ⟨_, hp.mul hq, by rw [map_mul, ep, eq]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto
open AG _root_.CategoryTheory
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]

open Space
variable {X Y : Space k} {f : X ⟶ Y} {r : ℕ} {ξ : A X}

omit [Orientation k] in
private lemma put (o : Op f) (hf : BRep f) (j : ℕ) (a : A Y) :
    o.thenAs (A.pull f a * ξ^j) (Category.id_comp _) =
      o.bundlePut ξ (Category.comp_id _) j a := by
  apply Op.ext
  intro T U _ u v p s x
  have := hf s
  rw [Op.bundlePut_act _ _ hf (.id _) j a (.id_vert u) s (Category.comp_id p) s,
    Op.thenAs_act _ _ hf (.id _) s (.id_vert v) (Category.id_comp p) s]
  change A.cap v _ _ = A.cap v _ (o.act s (A.cap u a x))
  rw [A.act_cap, ← s.w, ← A.cap_pull, mul_comm, map_mul]
  rfl

lemma Dome.ofProj [FlatAPI k] (h : (flatOp f).ProjLaw ξ (r+1)) (s : BSmooth f r)
    (deg : ξ.HasDegree 1) : Dome f r ξ where
  smooth := s
  proper := h.proper
  degree := deg
  full := by
    have c := (h.ops (.id _) (Category.comp_id _)).pair (i := 0) (j := r)
      (by omega) (1 : A Y)
    rw [← put _ s.rep, map_one, one_mul, ite_eq_left (by omega)] at c
    change (((flatOp f).thenAs _ _).thenAs (ξ^0) _).post _ _ = _ at c
    rw [pow_zero, A.one_def, Op.thenAs_unit _ s.rep] at c
    exact c
  expand {x i} hx := by
    obtain ⟨a,eq⟩ := (h.ops (.id _) (Category.comp_id _)).spanning
      ((flatOp f).thenAs x (Category.id_comp _))
    have cert := h.coeff_degree (by simpa using s.flat.degree) deg (.id _) (Category.comp_id _) a
      (by rw [eq]; exact s.flat.degree.thenAs hx _)
    refine ⟨a, fun j hj => ?_, ?_⟩
    · convert cert j (by omega) using 1
      omega

    apply s.strong.cancel (.id _) (Category.id_comp _)
    rw [← eq]
    change _ = Op.thenAsₗ _ (flatOp f) (∑ j ∈ _, _)
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => (put _ s.rep ..).symm

variable [FlatAPI k] [ProjChowAPI k] [ChernAPI k]

lemma Dome.pb {M : QC X} (rank : M.HasRank (r+1)) :
    Dome (Grass.π M 1) r (c1 (ProjB.O1 M)) :=
  Dome.ofProj (projLaw rank) (by simpa using grass_smooth rank 1) (c1_degree _)

lemma Palace.rise (seed : ∀ S, Rise (pt k) 0 S)
    {d S} (h : Palace X d S) : Rise X d S := by
  induction h with
  | start => exact seed _
  | iso e _ ih => exact ih.step (Dome.iso e) Rays.zero
  | step M rank _ twist line ih =>
    refine ih.step (Dome.pb rank) ?_
    have q := Rays.tick line
    rw [map_add, sheen_cls, sheen_pull] at q
    have g := ih.generate (sheen_degree twist)
    simpa using q.sub (g.pull _ fun _ => id)

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto
open AG _root_.CategoryTheory
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]

open Space
variable [FlatBasic k] {X Y : Space k}

def Weighty (X : Space k) : Prop := BProper (toPt X) ∧ ∃ d, BSmooth (toPt X) d

lemma Weighty.pt : Weighty (pt k) :=
  ⟨BProper.iso (𝟙 _), 0, BSmooth.iso (𝟙 _)⟩

lemma Weighty.iso (e : X ≅ Y) (h : Weighty Y) : Weighty X := by
  obtain ⟨p,_,s⟩ := h
  exact ⟨(BProper.iso e.hom).comp p, _, (BSmooth.iso e.hom).comp s⟩

lemma Weighty.change (e : X ≅ Y) (h : Weighty Y) (x : A Y) :
    weigh X (A.pull e.hom x) = weigh Y x := by
  obtain ⟨p,_,s⟩ := h
  rw [weigh_push s p (.iso e.hom) (.iso _), ← mul_one (A.pull _ _),
    Op.integral_pull_mul _ (.iso _), flatOp_iso, BEquiv.integral_one, mul_one]

lemma weigh_pt (x : A (pt k)) : weigh (pt k) x = x := by
  have e := Op.integral_pull_mul (flatOp (𝟙 (pt k))) (.iso _) x 1
  rw [A.pull_id, mul_one] at e
  exact e.trans (by rw [flatOp_iso, BEquiv.integral_one, mul_one])

lemma Weighty.product (hx : Weighty X) (hy : Weighty Y) :
    Weighty (X ×ₛ Y) := by
  obtain ⟨p,_,s⟩ := hx
  obtain ⟨q,_,t⟩ := hy
  have sq := prod.isPullback X Y
  exact ⟨(p.base sq).comp q, _, (s.base sq).comp t⟩

lemma weigh_product (hx : Weighty X) (hy : Weighty Y) (x : A X) (y : A Y) :
    weigh _ (A.pull prod.fst x * A.pull prod.snd y) = weigh _ x * weigh _ y := by
  obtain ⟨p,_,s⟩ := hx
  obtain ⟨q,_,t⟩ := hy
  have sq := prod.isPullback X Y
  have e := Op.pull_integral (flatOp _) p sq x
  rw [flatOp_base s.flat] at e
  rw [weigh_push t q (s.base sq) (p.base sq), mul_comm (A.pull prod.fst x),
    Op.integral_pull_mul _ (p.base sq), ← e, mul_comm y]
  exact Op.integral_pull_mul _ q ..

lemma weigh_pi {ι : Type} [Fintype ι] (F : ι → Space k) (h : ∀ i, Weighty (F i))
    (x : ∀ i, A (F i)) :
    Weighty (Space.pi F) ∧ weigh _ (∏ i, A.pull (Space.pi.π F i) (x i)) = ∏ i, weigh _ (x i) := by
  classical
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    cases isEmpty_or_nonempty ι with
    | inl _ =>
      refine ⟨Weighty.pt.iso (piNone F), ?_⟩
      rw [Fintype.prod_empty, Fintype.prod_empty, ← weigh_pt (1 : A (pt k)),
        ← Weighty.pt.change (piNone F), map_one (A.pull _)]
    | inr hi =>
      obtain ⟨i⟩ := hi
      let J := {j // j ≠ i}
      have lt : Fintype.card J < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt (x := i) (not_not_intro rfl)
      let F' : J → Space k := fun j => F j.val
      obtain ⟨w,q⟩ := ih _ lt F' (fun j => h j.val) (fun j => x j.val) rfl
      have w' := (h i).product w
      refine ⟨w'.iso (piSpot F i), ?_⟩
      conv_lhs => rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
      conv_rhs => rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
      rw [← q, ← weigh_product (h i) w, ← w'.change (piSpot F i)]
      simp only [map_mul, map_prod, ← A.pull_comp]
      rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto
open AG _root_.CategoryTheory
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]

open Space
variable [ChernAPI k] {X Y : Space k} {d : ℕ}

variable [FlatAPI k] [ProjChowAPI k]

omit [ChernAPI k] [FlatAPI k] [ProjChowAPI k] in
private lemma Weighty.of_dome {ξ : A X} (h : Dome (toPt X) d ξ) : Weighty X :=
  ⟨h.proper, _, h.smooth⟩

variable (seed : ∀ S, Rise (pt k) 0 S)
include seed

omit [ProjChowAPI k] in
private lemma weigh_dome {ξ : A X} (h : Dome (toPt X) d ξ) (n : ℕ) :
    weigh X (ξ^n) = if n = d then 1 else 0 := by
  split
  · subst n; exact h.full
  · exact (seed ∅).outside (h.smooth.flat.degree.integral (h.degree.pow n))
      (by rw [Set.mem_Icc]; omega)

variable {n : ℕ} {E : Type} (P : Profile n E)

set_option backward.isDefEq.respectTransparency.types false in
private lemma weigh_dress (e : P.Aux → ℕ) :
    Weighty (P.trimDress k) ∧
      weigh _ (∏ i, c1 (P.sashLine k i) ^ e i) = if e = P.dim then 1 else 0 := by
  let M := fun i => warpBundle k (P.dim i + 1)
  let x := fun i => c1 (ProjB.O1 (M i)) ^ e i
  let y := fun i => A.pull (P.sashIso k i).hom (x i)
  have dm i : Dome (toPt (ProjB (M i))) (P.dim i) (c1 (ProjB.O1 _)) :=
    Dome.pb (rank_warpBundle ..)
  have w i := Weighty.of_dome (dm i)
  have yi i : weigh _ (y i) = if e i = P.dim i then 1 else 0 :=
    ((w i).change _ _).trans (weigh_dome seed (dm i) _)
  obtain ⟨wp,eq⟩ := weigh_pi _ (fun i => (w i).iso (P.sashIso k i)) y
  refine ⟨wp, ?_⟩
  calc
    _ = weigh _ (∏ i, A.pull (Space.pi.π _ i) (y i)) := by
      simp only [y, x, Profile.sashLine, c1_pull, A.pull_comp, map_pow]
      rfl
    _ = _ := by
      rw [eq]; simp only [yi]
      split
      · subst e; simp
      · rename_i h
        obtain ⟨i,hi⟩ := Function.ne_iff.mp h
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

lemma MassAPI.assemble [CourtAPI] : MassAPI k where
  panorama h := (h.rise seed).panorama
  cast_integral P a x e := by
    have v := (CourtAPI.velvet a k).rise seed
    obtain ⟨w,eq⟩ := weigh_dress seed P e
    simp only [Profile.castLine, c1_pull, ← map_pow, ← map_prod]
    change weigh _ (A.pull prod.fst x * A.pull prod.snd _) = _
    unfold Profile.castSpace
    rw [weigh_product ⟨v.proper, _, v.smooth⟩ w, eq]
    split
    · rw [mul_one]
    · rw [mul_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto
