module

public import OAI.Yamabe.Cohomology.CochainQuotient

namespace OAI

/-!
# Alexander–Spanier cochains, core

For a space `X`, `A X` is a `RationalComplex`, all degrees packaged together.
Cochains (`: A X`) form a ℚ-algebra under the cup product, written `*`.

- `(A X).p n`: projector onto integer degree `n`.
- `(A X).HasDegree n`: homogeneous of degree `n`.
- `(A X).d`: differential.
- `A.σ`: sign involution (+ on even degrees, − on odd).
- `A.pull f`: pullback on cochains by a continuous map.
- `supp`: closed support of a cochain.
- `A.point`, `A.embed`: from/to all scalar-valued functions (degree 0 cochains).
-/

noncomputable section

namespace Yamabe.Cohomology.AlexanderSpanier

open Set Filter Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace cochainComplex

variable {B : Type*} [Semiring B] [Algebra ℚ B]

/-- Descend an algebra map through the Alexander–Spanier quotient. -/
public def desc (F : TupleCochain X →ₐ[ℚ] B)
    (hF : ∀ a b : TupleCochain X, of a = of b → F a = F b) : cochainComplex X →ₐ[ℚ] B :=
  AlgHom.ofLinearMap (F.toLinearMap ∘ₗ representative)
    (by
      change F (representative 1) = 1
      rw [hF _ 1 (by simp), map_one])
    (by
      intro x y
      change F (representative _) = F _ * F _
      rw [← map_mul]
      exact hF _ _ (by simp))

public theorem desc_of (F : TupleCochain X →ₐ[ℚ] B)
    (hF : ∀ a b : TupleCochain X, of a = of b → F a = F b)
    (a : TupleCochain X) : desc F hF (of a) = F a :=
  hF _ _ (of_rep _)

public section

@[elab_as_elim] theorem induction {motive : cochainComplex X → Prop} (a : cochainComplex X)
    (of : ∀ b : TupleCochain X, motive (cochainComplex.of b)) : motive a := by
  obtain ⟨b,rfl⟩ := of_surjective a
  exact of b

def pull (f : C(X,Y)) : cochainComplex Y →ₐ[ℚ] cochainComplex X :=
  desc (of.comp (TupleCochain.pull f)) fun _ _ h =>
    of_eq.mpr fun x => ((of_eq.mp h) _).pull (f.continuous.tendsto x)

theorem pull_of (f : C(X,Y)) (a : TupleCochain Y) : pull f (of a) = of (TupleCochain.pull f a) :=
  desc_of _ _ _

def σ : cochainComplex X →ₐ[ℚ] cochainComplex X :=
  desc (of.comp TupleCochain.σ) fun _ _ h => of_eq.mpr fun x => (of_eq.mp h x).σ

theorem σ_of (a : TupleCochain X) : σ (of a) = of (TupleCochain.σ a) :=
  desc_of _ _ _

@[simp] theorem pull_id (a : cochainComplex X) : pull (.id X) a = a := by
  induction a using cochainComplex.induction with | of a =>
  rw [pull_of]
  congr 1
  ext x l
  simp

theorem pull_comp (g : C(Y,Z)) (f : C(X,Y)) (a : cochainComplex Z) :
    pull (g.comp f) a = pull f (pull g a) := by
  induction a using cochainComplex.induction with | of a =>
  rw [pull_of, pull_of, pull_of]
  congr 1
  ext x l
  simp [TupleCochain.pull_run]

theorem d_pull (f : C(X,Y)) (a : cochainComplex Y) : (cochainComplex X).d (pull f a) = pull f
    ((cochainComplex Y).d a) := by
  induction a using cochainComplex.induction with | of a =>
  rw [pull_of, d_of, d_of, pull_of, TupleCochain.pull_d]

theorem p_pull (f : C(X,Y)) (n : ℤ) (a : cochainComplex Y) :
    (cochainComplex X).p n (pull f a) = pull f ((cochainComplex Y).p n a) := by
  induction a using cochainComplex.induction with | of a =>
  rw [pull_of, p_of, p_of, pull_of, TupleCochain.pull_p]

theorem σ_pull (f : C(X,Y)) (a : cochainComplex Y) : σ (pull f a) = pull f (σ a) := by
  induction a using cochainComplex.induction with | of a =>
  rw [pull_of, σ_of, σ_of, pull_of, TupleCochain.pull_σ]

@[expose] def pullbackHom (f : C(X,Y)) : RationalComplex.Hom (cochainComplex Y) (cochainComplex X) where
  f := (pull f).toLinearMap
  d := d_pull f
  p := p_pull f

theorem pullHom_apply (f : C(X,Y)) (a : cochainComplex Y) : pullbackHom f a = pull f a := rfl

@[simp] theorem σ_σ (a : cochainComplex X) : σ (σ a) = a := by
  induction a using cochainComplex.induction with | of a =>
  rw [σ_of, σ_of, TupleCochain.σ_σ]

theorem d_mul (a b : cochainComplex X) :
    (cochainComplex X).d (a*b) = (cochainComplex X).d a * b + σ a * (cochainComplex X).d b := by
  induction a using cochainComplex.induction with | of a =>
  induction b using cochainComplex.induction with | of b =>
  rw [← map_mul, d_of, d_of, σ_of, d_of, TupleCochain.d_mul, map_add, map_mul, map_mul]

@[simp] theorem d_one : (cochainComplex X).d 1 = 0 := by
  simpa using d_mul (1 : cochainComplex X) 1

theorem d_σ (a : cochainComplex X) : (cochainComplex X).d (σ a) = -σ ((cochainComplex X).d a) := by
  induction a using cochainComplex.induction with | of a =>
  rw [σ_of, d_of, d_of, σ_of, TupleCochain.d_σ, map_neg]

theorem σ_p (n : ℤ) (a : cochainComplex X) : σ ((cochainComplex X).p n a) = (-1:ℚ)^n •
    (cochainComplex X).p n a := by
  induction a using cochainComplex.induction with | of a =>
  rw [p_of, σ_of, TupleCochain.σ_p, map_smul]

theorem p_σ (n : ℤ) (a : cochainComplex X) : (cochainComplex X).p n (σ a) = (-1:ℚ)^n •
    (cochainComplex X).p n a := by
  induction a using cochainComplex.induction with | of a =>
  rw [σ_of, p_of, p_of, TupleCochain.p_σ, TupleCochain.σ_p, map_smul]

theorem p_negative (n : ℤ) (hn : n < 0) (a : cochainComplex X) : (cochainComplex X).p n a = 0 := by
  induction a using cochainComplex.induction with | of a =>
  rw [p_of, TupleCochain.p_neg_index hn, map_zero]

theorem p_p_mul (m n : ℤ) (a b : cochainComplex X) :
    (cochainComplex X).p (m+n) ((cochainComplex X).p m a * b) = (cochainComplex X).p m a * (cochainComplex X).p n b := by
  induction a using cochainComplex.induction with | of a =>
  induction b using cochainComplex.induction with | of b =>
  rw [p_of, ← map_mul, p_of, TupleCochain.p_mul_left, add_sub_cancel_left, map_mul, p_of]

theorem p_mul_p (m n : ℤ) (a b : cochainComplex X) :
    (cochainComplex X).p (m+n) (a * (cochainComplex X).p n b) = (cochainComplex X).p m a * (cochainComplex X).p n b := by
  induction a using cochainComplex.induction with | of a =>
  induction b using cochainComplex.induction with | of b =>
  rw [p_of, ← map_mul, p_of, TupleCochain.p_mul_right, add_sub_cancel_right, map_mul, p_of]

end
end cochainComplex

public section

theorem RationalComplex.HasDegree.mul {m n : ℤ} {a b : cochainComplex X}
    (ha : (cochainComplex X).HasDegree m a) (hb : (cochainComplex X).HasDegree n b) :
    (cochainComplex X).HasDegree (m+n) (a*b) := by
  rw [RationalComplex.HasDegree]
  simpa only [ha.eq,hb.eq] using cochainComplex.p_p_mul m n a b

theorem RationalComplex.HasDegree.A_pull {n : ℤ} {a : cochainComplex Y}
    (ha : (cochainComplex Y).HasDegree n a) (f : C(X,Y)) :
    (cochainComplex X).HasDegree n (cochainComplex.pull f a) := by rw [RationalComplex.HasDegree, cochainComplex.p_pull, ha.eq]

theorem RationalComplex.HasDegree.σ_eq {n : ℤ} {a : cochainComplex X}
    (ha : (cochainComplex X).HasDegree n a) :
    cochainComplex.σ a = (-1:ℚ)^n • a := by simpa only [ha.eq] using cochainComplex.σ_p n a

/-- Two Alexander–Spanier cochains represent the same germ at a point. -/
def GermEq (x : X) (a b : cochainComplex X) : Prop :=
    TupleCochain.GermEq x (cochainComplex.representative a) (cochainComplex.representative b)

namespace GermEq

open cochainComplex

variable {x : X} {a b c a' b' : cochainComplex X}

theorem refl : GermEq x a a := .rfl
theorem symm (h : GermEq x a b) : GermEq x b a := TupleCochain.GermEq.symm h
theorem trans (h : GermEq x a b) (k : GermEq x b c) : GermEq x a c := TupleCochain.GermEq.trans h k

theorem of_iff {a b : TupleCochain X} : GermEq x (of a) (of b) ↔ TupleCochain.GermEq x a b := by
  have a' := of_eq.mp (of_rep (of a)) x
  have b' := of_eq.mp (of_rep (of b)) x
  exact ⟨fun h => a'.symm.trans ((TupleCochain.GermEq.trans h) b'), fun h => a'.trans (h.trans b'.symm)⟩

theorem of_zero_iff {a : TupleCochain X} : GermEq x (of a) 0 ↔ TupleCochain.GermEq x a 0 := by
  simpa using (of_iff (x := x) (a := a) (b := 0))

theorem eventually (h : GermEq x a b) : ∀ᶠ y in 𝓝 x, GermEq y a b :=
  TupleCochain.GermEq.eventually h

theorem ext (h : ∀ x, GermEq x a b) : a = b := by
  rw [← of_rep a, ← of_rep b]
  exact of_eq.mpr h

theorem add (h : GermEq x a a') (k : GermEq x b b') : GermEq x (a+b) (a'+b') := by
  rw [GermEq,map_add,map_add]
  exact TupleCochain.GermEq.add h k

theorem neg (h : GermEq x a a') : GermEq x (-a) (-a') := by
  rw [GermEq,map_neg,map_neg]
  exact TupleCochain.GermEq.neg h

theorem sub (h : GermEq x a a') (k : GermEq x b b') : GermEq x (a-b) (a'-b') := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add k.neg

theorem sub_zero : GermEq x (a-b) 0 ↔ GermEq x a b :=
  ⟨fun h => by simpa using h.add (refl (a:=b)),fun h => by simpa using h.sub (refl (a:=b))⟩

theorem smul (h : GermEq x a a') (r : ℚ) : GermEq x (r • a) (r • a') := by
  rw [GermEq,map_smul,map_smul]
  exact TupleCochain.GermEq.smul h r

theorem mul (h : GermEq x a a') (k : GermEq x b b') : GermEq x (a*b) (a'*b') := by
  rw [← of_rep a, ← of_rep a', ← of_rep b, ← of_rep b',
      ← map_mul of, ← map_mul of, of_iff]
  exact TupleCochain.GermEq.mul h k

theorem d (h : GermEq x a a') : GermEq x ((cochainComplex X).d a) ((cochainComplex X).d a') := by
  rw [← of_rep a, ← of_rep a', d_of, d_of, of_iff]
  exact TupleCochain.GermEq.d h

theorem p (h : GermEq x a a') (n : ℤ) : GermEq x ((cochainComplex X).p n a)
    ((cochainComplex X).p n a') := by
  rw [← of_rep a, ← of_rep a', p_of, p_of, of_iff]
  exact TupleCochain.GermEq.p h n

theorem σ (h : GermEq x a a') : GermEq x (cochainComplex.σ a) (cochainComplex.σ a') := by
  rw [← of_rep a, ← of_rep a', σ_of, σ_of, of_iff]
  exact TupleCochain.GermEq.σ h

theorem pull {y : Y} {f : C(Y,X)} (h : GermEq (f y) a b) :
    GermEq y (cochainComplex.pull f a) (cochainComplex.pull f b) := by
  rw [← of_rep a, ← of_rep b, pull_of, pull_of, of_iff]
  exact TupleCochain.GermEq.pull h (f.continuous.tendsto y)

theorem pull_congr {y : Y} {f g : C(Y,X)} (hfg : f =ᶠ[𝓝 y] g) (a : cochainComplex X) :
    GermEq y (cochainComplex.pull f a) (cochainComplex.pull g a) := by
  rw [← of_rep a, pull_of, pull_of, of_iff]
  refine ⟨_, hfg, TupleCochain.agrees_iff.mpr ?_⟩
  intro z hz l hl
  have h0 : f z = g z := hz
  have h1 : l.map f = l.map g := List.map_congr_left hl
  rw [TupleCochain.pull_run,TupleCochain.pull_run,h0,h1]

/-- Equality of pullback germs descends along local surjections. -/
theorem of_pull {y : Y} {f : C(Y,X)}
    (hf : ∀ s ∈ 𝓝 y, f '' s ∈ 𝓝 (f y))
    (h : GermEq y (cochainComplex.pull f a) (cochainComplex.pull f b)) :
    GermEq (f y) a b := by
  rw [← of_rep a, ← of_rep b, pull_of, pull_of, of_iff] at h
  obtain ⟨s,hs,h⟩ := h
  refine ⟨_, hf s hs, TupleCochain.agrees_iff.mpr ?_⟩
  intro z hz l hl
  obtain ⟨w,hw,rfl⟩ := hz
  have hk : ∃ k : List Y, k.map f = l ∧ ∀ w ∈ k, w ∈ s := by
    induction l with
    | nil => exact ⟨[],rfl,by simp⟩
    | cons z l ih =>
      obtain ⟨v,hv,rfl⟩ := hl z (List.mem_cons_self ..)
      obtain ⟨k,rfl,hk⟩ := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
      exact ⟨v::k, rfl, by simpa [hv]⟩
  obtain ⟨k,rfl,hk⟩ := hk
  simpa only [TupleCochain.pull_run] using TupleCochain.agrees_iff.mp h w hw k hk

theorem pull_iff {f : C(Y,X)} (hf : IsOpenMap f) (y : Y) :
    GermEq y (cochainComplex.pull f a) (cochainComplex.pull f b) ↔ GermEq (f y) a b :=
  ⟨of_pull (fun _ => hf.image_mem_nhds),pull⟩

end GermEq

/-- Closed support of an Alexander–Spanier cochain. -/
def supp (a : cochainComplex X) : Set X := {x | ¬ GermEq x a 0}

theorem notMem_supp {x : X} {a : cochainComplex X} : x ∉ supp a ↔ GermEq x a 0 := not_not

theorem isClosed_supp (a : cochainComplex X) : IsClosed (supp a) :=
  isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun _ hx =>
    (notMem_supp.mp hx).eventually.mono fun _ k => notMem_supp.mpr k)

@[simp] theorem supp_zero : supp (0 : cochainComplex X) = ∅ :=
  eq_empty_of_forall_notMem fun _ => notMem_supp.mpr .refl

theorem supp_eq_empty {a : cochainComplex X} : supp a = ∅ ↔ a = 0 :=
  ⟨fun h => GermEq.ext fun _ => notMem_supp.mp (by simp [h]), by rintro rfl; exact supp_zero⟩

theorem supp_add (a b : cochainComplex X) : supp (a+b) ⊆ supp a ∪ supp b := by
  apply compl_subset_compl.mp
  intro x h
  apply notMem_supp.mpr
  simpa using (notMem_supp.mp (fun hx => h (.inl hx))).add
    (notMem_supp.mp (fun hx => h (.inr hx)))

@[simp] theorem supp_neg (a : cochainComplex X) : supp (-a) = supp a := by
  have h (b : cochainComplex X) : supp (-b) ⊆ supp b :=
    compl_subset_compl.mp fun _ hx => notMem_supp.mpr (by simpa using (notMem_supp.mp hx).neg)
  exact Subset.antisymm (h a) (by simpa using h (-a))

theorem supp_sub (a b : cochainComplex X) : supp (a-b) ⊆ supp a ∪ supp b := by
  rw [sub_eq_add_neg]
  simpa using supp_add a (-b)

theorem supp_smul (r : ℚ) (a : cochainComplex X) : supp (r • a) ⊆ supp a :=
  compl_subset_compl.mp fun _ h => notMem_supp.mpr (by simpa using (notMem_supp.mp h).smul r)

theorem supp_mul (a b : cochainComplex X) : supp (a*b) ⊆ supp a ∩ supp b :=
  subset_inter
    (compl_subset_compl.mp fun _ h => notMem_supp.mpr (by
      simpa using (notMem_supp.mp h).mul (GermEq.refl (a := b))))
    (compl_subset_compl.mp fun _ h => notMem_supp.mpr (by
      simpa using (GermEq.refl (a := a)).mul (notMem_supp.mp h)))

theorem supp_d (a : cochainComplex X) : supp ((cochainComplex X).d a) ⊆ supp a :=
  compl_subset_compl.mp fun _ h => notMem_supp.mpr (by simpa using (notMem_supp.mp h).d)

theorem supp_p (n : ℤ) (a : cochainComplex X) : supp ((cochainComplex X).p n a) ⊆ supp a :=
  compl_subset_compl.mp fun _ h => notMem_supp.mpr (by simpa using (notMem_supp.mp h).p n)

@[simp] theorem supp_σ (a : cochainComplex X) : supp (cochainComplex.σ a) = supp a := by
  have h (b : cochainComplex X) : supp (cochainComplex.σ b) ⊆ supp b :=
    compl_subset_compl.mp fun _ h => notMem_supp.mpr (by simpa using (notMem_supp.mp h).σ)
  exact Subset.antisymm (h a) (by simpa using h (cochainComplex.σ a))

theorem supp_pull (f : C(Y,X)) (a : cochainComplex X) : supp
    (cochainComplex.pull f a) ⊆ f ⁻¹' supp a := by
  apply compl_subset_compl.mp
  intro y h
  apply notMem_supp.mpr
  have k := notMem_supp.mp (show f y ∉ supp a from h)
  simpa using k.pull

theorem supp_pull_of_open {f : C(Y,X)} (hf : IsOpenMap f) (a : cochainComplex X) :
    supp (cochainComplex.pull f a) = f ⁻¹' supp a := by
  ext y
  simp only [mem_preimage]
  apply not_iff_not.mp
  rw [notMem_supp, notMem_supp, ← GermEq.pull_iff hf y, map_zero]

theorem cochainComplex.pull_eq {f : C(Y,X)} (hf : IsOpenMap f) {a b : cochainComplex X} :
    cochainComplex.pull f a = cochainComplex.pull f b ↔ ∀ y, GermEq (f y) a b :=
  ⟨fun h y => (GermEq.pull_iff hf y).mp (by rw [h]; exact .refl),
   fun h => GermEq.ext fun y => (h y).pull⟩

theorem cochainComplex.pull_surjective (f : C(Y,X)) (hf : Function.Injective f) :
    Function.Surjective (cochainComplex.pull f) := by
  intro a
  rcases isEmpty_or_nonempty Y with h|h
  · exact ⟨0, GermEq.ext fun y => isEmptyElim y⟩
  let g := Function.invFun f
  refine ⟨cochainComplex.of (TupleCochain.pull g (cochainComplex.representative a)), ?_⟩
  have hgf : g ∘ f = id := funext (Function.leftInverse_invFun hf)
  rw [cochainComplex.pull_of, ← TupleCochain.pull_comp, hgf, TupleCochain.pull_id, cochainComplex.of_rep]

namespace cochainComplex

/-- Include an arbitrary function as a 0-cochain. -/
def embed : (X → ℚ) →ₐ[ℚ] cochainComplex X := of.comp TupleCochain.discrete

/-- Evaluate on singleton strings. -/
def point : cochainComplex X →ₐ[ℚ] (X → ℚ) :=
  desc (AlgHom.pi TupleCochain.eval) (by
    intro a b h
    funext x
    obtain ⟨s,hs,k⟩ := of_eq.mp h x
    exact TupleCochain.agrees_iff.mp k x (mem_of_mem_nhds hs) [] (by simp))

theorem of_discrete (f : X → ℚ) : of
    (TupleCochain.discrete f) = embed f := by unfold embed; exact (AlgHom.comp_apply ..).symm

theorem point_of (a : TupleCochain X) : point (of a) = fun x => a.run x [] := desc_of _ _ _

@[simp] theorem point_embed (f : X → ℚ) : point (embed f) = f := by
  rw [← of_discrete, point_of]
  rfl

@[simp] theorem embed_point (a : cochainComplex X) : embed (point a) = (cochainComplex X).p 0 a := by
  induction a using cochainComplex.induction with | of a =>
  rw [point_of,p_of,TupleCochain.p_zero_eq,of_discrete]

theorem point_pull (f : C(X,Y)) (a : cochainComplex Y) : point (pull f a) = point a ∘ f := by
  induction a using cochainComplex.induction with | of a =>
  rw [pull_of, point_of, point_of]
  rfl

theorem pull_embed (f : C(X,Y)) (g : Y → ℚ) : pull f (embed g) = embed (g ∘ f) := by
  rw [← of_discrete, pull_of, TupleCochain.pull_discrete, of_discrete]

@[simp] theorem point_d (a : cochainComplex X) : point ((cochainComplex X).d a) = 0 := by
  induction a using cochainComplex.induction with | of a =>
  rw [d_of,point_of]
  ext x
  exact TupleCochain.d_nil _ _

@[simp] theorem is_embed (f : X → ℚ) : (cochainComplex X).HasDegree 0 (embed f) := by
  rw [RationalComplex.HasDegree, ← embed_point, point_embed]

@[simp] theorem is_one : (cochainComplex X).HasDegree 0 1 := by
  simpa using is_embed (1 : X → ℚ)

theorem near_embed {f g : X → ℚ} {x : X} :
    GermEq x (embed f) (embed g) ↔ f =ᶠ[𝓝 x] g := by
  rw [← of_discrete, ← of_discrete, GermEq.of_iff]
  constructor
  · rintro ⟨s,hs,h⟩
    filter_upwards [hs] with y hy
    exact TupleCochain.agrees_iff.mp h y hy [] (by simp)
  · intro h
    refine ⟨_, h, TupleCochain.agrees_iff.mpr ?_⟩
    intro y hy l _
    rw [TupleCochain.discrete_run,TupleCochain.discrete_run,show f y = g y from hy]

theorem notMem_supp_d_embed {f : X → ℚ} {x : X} :
    x ∉ supp ((cochainComplex X).d (embed f)) ↔ ∀ᶠ y in 𝓝 x, f y = f x := by
  rw [notMem_supp]
  constructor
  · rw [← of_discrete, d_of, GermEq.of_zero_iff]
    rintro ⟨s,hs,h⟩
    have hx := mem_of_mem_nhds hs
    filter_upwards [hs] with y hy
    apply sub_eq_zero.mp
    simpa [TupleCochain.run_cons] using TupleCochain.agrees_iff.mp h x hx [y] (by simpa)
  · intro h
    let c : ℚ := f x
    have h' : GermEq x (embed f) (embed (c • 1)) := by
      rw [near_embed]
      filter_upwards [h] with y hy
      simpa using hy
    simpa using h'.d

end cochainComplex

theorem supp_embed (f : X → ℚ) : supp (cochainComplex.embed f) = closure (Function.support f) := by
  ext x
  rw [mem_closure_iff_frequently]
  apply not_iff_not.mp
  rw [notMem_supp, ← map_zero cochainComplex.embed, cochainComplex.near_embed, not_frequently]
  simp [Filter.EventuallyEq]

end

end Yamabe.Cohomology.AlexanderSpanier

end

end OAI
