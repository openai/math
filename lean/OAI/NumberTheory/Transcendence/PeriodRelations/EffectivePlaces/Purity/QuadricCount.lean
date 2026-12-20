module

public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity.SquareCount
public import OAI.NumberTheory.Transcendence.Deep.Weil.PointCount
import OAI.NumberTheory.Transcendence.Geo.Limit.Formal

/-!
# Counting a quadric

Adapting Deep.Weil.PointCount to a possibly nonlifting quadric.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity

universe u v w

open SFT CycleClass
open Deep.Weil.Profile SpecCycle
open Deep.Weil (Profile amp)
open Deep.Weil.Pencil hiding Geometry

namespace Counting

open PSpace Filter

variable (k : Type) [Field k] (r : ℕ) [Fact r.Prime] [CharP k r]
variable {n d : ℕ} {ι : Type}

lemma one_lt (hn : 0 < n) : 1 < r^n :=
  Nat.one_lt_pow hn.ne' (Fact.out (p := r.Prime)).one_lt

def fixedField (n : ℕ) : Subfield k :=
  (iterateFrobenius k r n).eqLocusField (.id k)

lemma fixedField_fixed (x : fixedField k r n) : iterateFrobenius k r n x = x := x.property

variable [IsAlgClosed k]

open Polynomial in
lemma card_field (hn : 0 < n) :
    Nat.card (fixedField k r n) = r^n := by
  let f : Polynomial k := Polynomial.X^(r^n) - Polynomial.X
  have deg : f.natDegree = r^n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow,natDegree_X]
    exact one_lt r hn
  have sep : f.Separable := by
    rw [separable_def,derivative_sub,derivative_X_pow,derivative_X]
    simp [CharP.cast_eq_zero, hn.ne']
    exact ⟨0,-1, by simp⟩
  have eq : (fixedField k r n : Set k) = f.rootSet k := by
    ext x
    rw [mem_rootSet_of_ne sep.ne_zero]
    change iterateFrobenius k r n x = x ↔ _
    simp [f,iterateFrobenius_def, sub_eq_zero]
  change Nat.card (fixedField k r n : Set k) = _
  rw [eq,Nat.card_eq_fintype_card, card_rootSet_eq_natDegree sep (IsAlgClosed.splits _),deg]

lemma finite_field (hn : 0 < n) : Finite (fixedField k r n) :=
  Nat.finite_of_card_ne_zero (by rw [card_field k r hn]; exact (zero_lt_one.trans (one_lt r hn)).ne')

variable {k r}

variable {X : SchFT k} {f : X ⟶ X} {u : Pts X → (PSpace ι).pt k}

structure Match (r : ℕ) [Fact r.Prime] [CharP k r] (n : ℕ) (f : X ⟶ X)
    (u : Pts X → (PSpace ι).pt k) : Prop where
  inj : Injective u
  action (x) : u (act f x) = (u x).map (iterateFrobenius k r n)

namespace Cone
open Deep.Weil.Cone (card_ne)

local notation "K" => fixedField k r n

def overVec (v : ι → K) : ι → k := fun i => v i

omit [IsAlgClosed k] in
lemma norm_rep (h : Match r n f u) (x : Fixed f) :
    ∃ i, ∃ v : ι → K, v i = 1 ∧ Rep (u x.val) (overVec v) := by
  obtain ⟨i,hi⟩ := exists_inChart (u x.val)
  refine ⟨i,fun j => ⟨normVec i (u x.val) j, ?_⟩,
    Subtype.ext hi.normVec_self, hi.rep⟩
  change iterateFrobenius k r n _ = _
  rw [← hi.normVec_map, ← h.action,x.property]
  rfl

omit [IsAlgClosed k] in
lemma fixed_of_rep (h : Match r n f u)
    (x : Pts X) (v : ι → K) (hv : Rep (u x) (overVec v)) :
    act f x = x := by
  apply h.inj
  rw [h.action]
  exact (hv.map _).unique (by
    rw [show iterateFrobenius k r n ∘ overVec v = overVec v from funext fun i =>
      fixedField_fixed k r (v i)]
    exact hv)

lemma count_cone [Finite ι] (hn : 0 < n)
    (h : Match r n f u)
    (good : (ι → K) → Prop) (h₀ : good 0)
    (hg : ∀ v y, Rep y (overVec v) → (y ∈ Set.range (u) ↔ good v)) :
    (r^n - 1) * count f + 1 = Nat.card (Subtype good) := by
  have := finite_field k r hn
  choose i v hv hr using norm_rep h
  let z : Subtype good := ⟨0,h₀⟩
  let map (p : {c : K // c ≠ 0} × Fixed f) := p.1.val • v p.2
  have value p : map p (i p.2) = p.1.val := by simp [map,hv]
  have rep p : Rep (u p.2.val) (overVec (map p)) :=
    (hr p.2).unit_smul (Units.mk0 (p.1.val : k) (fun hc => p.1.property (Subtype.ext hc)))
  let lift p : {w // w ≠ z} :=
    ⟨⟨map p,(hg _ _ (rep p)).mp ⟨_,rfl⟩⟩,fun he => p.1.property
      ((value p).symm.trans (congrArg (fun w : Subtype good => w.val (i p.2)) he))⟩
  have card : r^n - 1 = Nat.card {c : K // c ≠ 0} :=
    by rw [← card_field k r hn]; have := card_ne (0 : K); omega
  rw [card,count, ← Nat.card_prod, ← card_ne z]
  refine congrArg (·+1) (Nat.card_congr (Equiv.ofBijective lift ⟨?_,?_⟩))
  · intro p q he
    have e : map p = map q := congrArg (fun w => w.val.val) he
    have ex : p.2 = q.2 := Subtype.ext (h.inj ((rep p).unique (by rw [e];exact rep q)))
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
    let b : Fixed f := ⟨x, fixed_of_rep h x w hy⟩
    have e : w (i b) • v b = w := by
      funext j
      have he : w (i b) * v b j = w j * v b (i b) :=
        Subtype.ext (hy.cross (hr b) (i b) j)
      rw [hv,mul_one] at he
      exact he
    have nz : w (i b) ≠ 0 := fun h0 => hnz (by rw [h0,zero_smul] at e; exact e.symm)
    exact ⟨(⟨_,nz⟩,b), Subtype.ext (Subtype.ext e)⟩

end Cone

open Deep.Weil.Quad (good card_cone card_index)

variable [FFAlg k] (r)

omit [IsAlgClosed k] in
lemma match_emb [Finite ι] (j : X ⟶ CycleClass.P k ι) [IsClosedImmersion j.hom] :
    ∀ᶠ n in highly, Match r n (highFrob r X n) (fun x => relPt (j.pt x)) := by
  have := Spread.isFP_PSpace ι
  filter_upwards [highFrob_absolute (p:=r) (j.hom ≫ Limits.prod.snd)] with n h
  refine ⟨relPt_injective.comp (fun _ _ e => Subtype.ext (j.hom.pt_injective
    (congrArg Subtype.val e))), ?_⟩
  intro x
  apply Scheme.pt.ext
  change ((x.val.hom ≫ (highFrob r X n).hom) ≫ j.hom) ≫ Limits.prod.snd =
    Sp.map _ ≫ (x.val.hom ≫ _) ≫ Limits.prod.snd
  erw [Category.assoc, Category.assoc, Category.assoc]
  rw [h, ← Scheme.iterateFrobenius_Sp]
  exact Scheme.iterateFrobenius_naturality_assoc ..

variable (k)

lemma card_proj (ι : Type) [Finite ι] :
    ∀ᶠ n in highly, (r^n - 1) * fixes r (CycleClass.P k ι) n + 1 = (r^n)^Nat.card ι := by
  filter_upwards [match_emb r (𝟙 (CycleClass.P k ι)),highly_pos] with n h hn
  rw [fixes_eq, Cone.count_cone hn h (fun _ => True) trivial]
  · rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial)),
      Nat.card_fun, card_field k r hn]
  · intro _ y _
    exact iff_true_intro ⟨relPtLift _ y, by simp⟩

variable {k r}

omit [IsAlgClosed k] [FFAlg k] in
private lemma good_iff (v : Coord d → fixedField k r n) :
    good (Cone.overVec v) ↔ good v := by
  have inj := (fixedField k r n).subtype.injective
  rw [good,good, ← map_eq_zero_iff _ inj, map_sum]
  simp_rw [map_mul]
  rfl

variable (j : X ⟶ Space k d)

omit [IsAlgClosed k] [FFAlg k] in
private lemma image_iff (e : QuadEquation j)
    (v : Coord d → fixedField k r n)
    (y : (PSpace (Coord d)).pt k) (hy : Rep y (Cone.overVec v)) :
    y ∈ Set.range (fun x : Pts X => relPt (j.pt x)) ↔ good v := by
  obtain ⟨y,rfl⟩ := (relPtEquiv _ (⟨𝟙 (Sp k)⟩ : (Sp k).pt k)).surjective y
  rw [← good_iff, good, ← e _ _ y _ hy, Set.mem_range, Set.mem_range]
  exact exists_congr fun _ => relPt_injective.eq_iff

variable (r)

lemma quad [IsClosedImmersion j.hom] (e : QuadEquation j) :
    ∀ᶠ n in highly, r^n * fixes r X n + 1 = fixes r (Space k d) n + (r^n)^d := by
  filter_upwards [match_emb r j,card_proj k r (Coord d),highly_pos] with n h G hn
  have := finite_field k r hn
  have H := card_cone (fixedField k r n) d
  rw [← Cone.count_cone hn h good (by simp [good]) (image_iff j e), card_field k r hn] at H
  rw [fixes_eq]
  rw [card_index] at G
  rw [← G, mul_add, mul_one, mul_left_comm] at H
  apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt (one_lt r hn))
  rw [mul_add,mul_add,mul_one, ← add_left_inj 1,add_assoc,
    Nat.sub_add_cancel (one_lt r hn).le,H, add_right_comm]
