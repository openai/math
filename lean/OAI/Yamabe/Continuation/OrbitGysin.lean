module

public import OAI.Yamabe.Continuation.CohomologyEquivalence
public import OAI.Yamabe.Continuation.SphereCover
public import OAI.Yamabe.Continuation.OrbitTopology
import OAI.Yamabe.Cohomology.MappingCone
import OAI.Yamabe.Cohomology.DegreeShift
import OAI.Yamabe.Cohomology.CochainSheaf
import OAI.Yamabe.Cohomology.ClosedExtension
import OAI.Yamabe.Cohomology.DegreeZero
import OAI.Yamabe.Continuation.DeckDescent
import OAI.Yamabe.Continuation.LoopCohomology
import Mathlib.Topology.Covering.Quotient
import Mathlib.Analysis.Normed.Module.Connected

namespace OAI

/-!
# Gysin argument for the almost-free orbit quotient

Proof behind `OAI.Yamabe.Continuation.OrbitVanishing`.
-/

open Set Function Topology Filter TopologicalSpace
open Yamabe.Cohomology.AlexanderSpanier

noncomputable section
namespace Yamabe.Continuation.RationalCohomology.Orbit

section Germs

variable {X : Type} [TopologicalSpace X]

/-- A flabby cochain complex described entirely in terms of its
global cochains and equality of their germs. -/
structure Germs (X : Type) [TopologicalSpace X] (M : RationalComplex.{0}) where
  Eq (x : X) (a b : M) : Prop
  refl {x a} : Eq x a a
  symm {x a b} : Eq x a b → Eq x b a
  trans {x a b c} : Eq x a b → Eq x b c → Eq x a c
  sub {x a b c d} : Eq x a b → Eq x c d → Eq x (a - c) (b - d)
  p {x a b} (n : ℤ) : Eq x a b → Eq x (M.p n a) (M.p n b)
  d {x a b} : Eq x a b → Eq x (M.d a) (M.d b)
  nhd {x a b} : Eq x a b → ∀ᶠ y in 𝓝 x, Eq y a b
  ext {a b} : (∀ x, Eq x a b) → a = b
  glue {ι : Type} (U : ι → Set X) (op : ∀ i, IsOpen (U i)) (a : ι → M)
      (coh : ∀ i j x, x ∈ U i → x ∈ U j → Eq x (a i) (a j)) :
    ∃ b, ∀ i x, x ∈ U i → Eq x b (a i)

namespace Germs

variable {M : RationalComplex.{0}} (g : Germs X M)

/-- Degree n cocycles exact at every stalk are sectionwise exact on all
open sets. This condition will be proved inductively from stalk
vanishing in lower degrees. -/
def CanGlue (n : ℤ) : Prop :=
  ∀ (U : Set X), IsOpen U → ∀ c, M.HasDegree n c → (∀ x ∈ U, ∃ b, g.Eq x (M.d b) c) →
    ∃ b, ∀ x ∈ U, g.Eq x (M.d b) c

/-- Stalk cohomology everywhere zero at degree n. -/
def Vanishes (n : ℤ) : Prop :=
  ∀ x c, M.HasDegree n c → g.Eq x (M.d c) 0 → ∃ b, g.Eq x (M.d b) c

lemma homogeneous_correction {x : X} {n : ℤ} {a b : M}
    (ha : M.HasDegree n a) (e : g.Eq x (M.d b) a) :
    g.Eq x (M.d (M.p (n-1) b)) a := by
  rw [← M.pd]
  exact ha.eq ▸ g.p n e

/-- Glue representatives of compatible local data (degree n), given
stalk-to-section exactness at degree n. The predicate specifies the
desired germ modulo locally exact terms. -/
lemma paste_mod_exact {n : ℤ} (cg : g.CanGlue n)
    (X₀ : Set X) (ox : IsOpen X₀) (P : X → M → Prop)
    (loc : ∀ x ∈ X₀, ∃ a, M.HasDegree n a ∧ ∀ᶠ y in 𝓝 x, P y a)
    (modulo : ∀ x ∈ X₀, ∀ a b, M.HasDegree n a → M.HasDegree n b → P x a →
      (P x b ↔ ∃ c, g.Eq x (M.d c) (a - b))) :
    ∃ a, M.HasDegree n a ∧ ∀ x ∈ X₀, P x a := by
  let I := {u : Set X × M // IsOpen u.1 ∧ u.1 ⊆ X₀ ∧ M.HasDegree n u.2 ∧ ∀ x ∈ u.1, P x u.2}
  let r (i j : I) := ∀ x, x ∈ i.1.1 → x ∈ j.1.1 → g.Eq x i.1.2 j.1.2
  let C := maxChain r
  have m : IsMaxChain r C := maxChain_spec
  let U (i : C) := i.1.1.1
  obtain ⟨a', ha'⟩ := g.glue U (fun i => i.1.2.1) (fun i => i.1.1.2) (by
    intro i j x hx hy
    by_cases e : i.1 = j.1
    · rw [Subtype.ext e]
      exact g.refl
    rcases m.1 i.2 j.2 e with h|h
    · exact h x hx hy
    · exact g.symm (h x hy hx))
  let a := M.p n a'
  have aa : M.HasDegree n a := M.hasDegree_p ..
  have ha (i : C) (x : X) (hx : x ∈ U i) : g.Eq x a i.1.1.2 := by
    simpa only [i.1.2.2.2.1.eq] using g.p n (ha' i x hx)
  let W := ⋃ i, U i
  have ow : IsOpen W := isOpen_iUnion fun i => i.1.2.1
  have aW (x : X) (hx : x ∈ W) : P x a := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    apply (modulo x (i.1.2.2.1 hi) i.1.1.2 a i.1.2.2.2.1 aa (i.1.2.2.2.2 x hi)).mpr
    exact ⟨0, by simpa using g.sub (ha i x hi) (g.refl (a := a))⟩
  refine ⟨a, aa, fun x hx => aW x ?_⟩
  obtain ⟨b, bb, pb⟩ := loc x hx
  obtain ⟨V, vs, ov, xv⟩ := mem_nhds_iff.mp (inter_mem (ox.mem_nhds hx) pb)
  obtain ⟨c, dc⟩ := cg (V ∩ W) (ov.inter ow) (b - a) (bb.sub aa) (by
    intro y h
    exact (modulo y (vs h.1).1 b a bb aa (vs h.1).2).mp (aW y h.2))
  let d := M.d (M.p (n-1) c)
  have bd : M.HasDegree n (b - d) := bb.sub (by simpa using (M.hasDegree_p (n-1) c).d)
  let j : I := ⟨(V, b-d), ov, fun _ h => (vs h).1, bd, by
    intro y hy
    apply (modulo y (vs hy).1 b (b - d) bb bd (vs hy).2).mpr
    refine ⟨M.p (n-1) c, ?_⟩
    rw [sub_sub_cancel]
    exact g.refl⟩
  have hj : j ∈ C := by
    have t : IsChain r (insert j C) := m.1.insert fun i hi _ => Or.inl (by
      intro y yv yi
      have yw : y ∈ W := mem_iUnion.mpr ⟨⟨i,hi⟩, yi⟩
      have e : g.Eq y (b-d) a := by
        have h := g.homogeneous_correction (bb.sub aa) (dc y ⟨yv, yw⟩)
        simpa using g.sub (g.refl (a := b)) h
      exact g.trans e (ha ⟨i,hi⟩ y yi))
    rw [m.2 t (subset_insert ..)]
    exact mem_insert ..
  exact mem_iUnion.mpr ⟨⟨j,hj⟩, xv⟩

lemma step {n : ℤ} (cg : g.CanGlue (n-1)) (van : g.Vanishes (n-1)) : g.CanGlue n := by
  intro U ou c hc loc
  let P x a := g.Eq x (M.d a) c
  have loc' : ∀ x ∈ U, ∃ a, M.HasDegree (n-1) a ∧ ∀ᶠ y in 𝓝 x, P y a := by
    intro x hx
    obtain ⟨a, ha⟩ := loc x hx
    exact ⟨M.p _ a, M.hasDegree_p .., g.nhd (g.homogeneous_correction hc ha)⟩
  obtain ⟨b, _, hb⟩ := g.paste_mod_exact cg U ou P loc' (by
    intro x _ a b ha hb ea
    constructor
    · intro eb
      exact van x (a-b) (ha.sub hb) (by
        rw [map_sub]
        simpa using g.sub ea eb)
    · rintro ⟨d,e⟩
      have f := g.d e
      rw [M.d_comp_d, map_sub] at f
      apply g.trans _ ea
      simpa using g.sub (g.refl (a := M.d a)) (g.symm f))
  exact ⟨b,hb⟩

/-- Lower bound on cochains. -/
def Bounded (M : RationalComplex.{0}) : Prop := ∃ k : ℤ, ∀ i ≤ k, ∀ a, M.HasDegree i a → a = 0

lemma canGlue_of_van_below (bd : Bounded M) (n : ℤ) (van : ∀ i < n, g.Vanishes i) :
    g.CanGlue n := by
  obtain ⟨k, b⟩ := bd
  generalize h : (n-k).toNat = z
  induction z generalizing n with
  | zero =>
    intro _ _ c hc _
    exact ⟨0, fun _ _ => by rw [b n (by omega) c hc, map_zero]; exact g.refl⟩
  | succ z ih =>
    exact g.step (ih (n-1) (fun i hi => van i (by omega)) (by omega)) (van _ (by omega))

theorem local_global (bd : Bounded M) (n : ℤ) (van : ∀ i ≤ n, g.Vanishes i)
    (a : M) (ha : M.HasDegree n a) (da : M.d a = 0) :
    ∃ b, M.HasDegree (n-1) b ∧ M.d b = a := by
  obtain ⟨b,hb⟩ := g.canGlue_of_van_below bd n (fun i hi => van i hi.le)
      univ isOpen_univ a ha (fun x _ => van n le_rfl x a ha (da ▸ g.refl))
  exact ⟨M.p _ b, M.hasDegree_p .., g.ext (fun x => g.homogeneous_correction ha (hb x (mem_univ _)))⟩

end Germs

end Germs

section Resolution

/-!
## Germ resolutions

Cochain complexes with a flabby germ structure and explicit models
of the stalks (up to quasi-isomorphism).
-/

/-- A flabby bounded-below complex, with explicit stalk models via trivial fibrations. -/
structure Resolution (X : Type) [TopologicalSpace X] where
  M : RationalComplex.{0}
  S : X → RationalComplex.{0}
  g : Germs X M
  bounded : Germs.Bounded M
  ρ (x : X) : M.Hom (S x)
  eq_res {x a b} : g.Eq x a b → ρ x a = ρ x b
  lift (x) (a) (b : S x) : g.Eq x (M.d a) 0 → ρ x a = (S x).d b →
    ∃ c, g.Eq x (M.d c) a ∧ ρ x c = b

namespace Resolution

variable {X : Type} [TopologicalSpace X] (A : Resolution X)

lemma res_closed {x a} (e : A.g.Eq x (A.M.d a) 0) :
    (A.S x).d (A.ρ x a) = 0 := by rw [(A.ρ x).d, A.eq_res e, map_zero]

lemma reflect {x a} (e : A.g.Eq x (A.M.d a) 0)
    (h : (A.S x).cl (A.ρ x a) = 0) : ∃ b, A.g.Eq x (A.M.d b) a := by
  obtain ⟨c, hc⟩ := ((A.S x).cl_zero (A.res_closed e)).mp h
  obtain ⟨b, hb, _⟩ := A.lift x a c e hc.symm
  exact ⟨b,hb⟩

lemma van_of_Z (n : ℤ) (hz : ∀ x, (A.S x).Vanishes n) : A.g.Vanishes n := by
  intro x c h e
  exact A.reflect e (hz x _ (((A.ρ x).maps_hasDegree h).cl (A.res_closed e)))

lemma Z (n : ℤ) (hz : ∀ i ≤ n, ∀ x, (A.S x).Vanishes i) : A.M.Vanishes n := by
  intro a h
  obtain ⟨c,hc,dc,rfl⟩ := h.rep
  obtain ⟨b,_,rfl⟩ := A.g.local_global A.bounded n
    (fun i hi => A.van_of_Z i (hz i hi)) c hc dc
  exact A.M.cl_d b

lemma exists_rep (n : ℤ) (τ : (x : X) → (A.S x).H)
    (hz : ∀ i < n, ∀ x, (A.S x).Vanishes i)
    (hl : ∀ x, ∃ a, A.M.HasDegree n a ∧ A.g.Eq x (A.M.d a) 0 ∧
      ∀ᶠ y in 𝓝 x, (A.S y).cl (A.ρ y a) = τ y) :
    ∃ a, A.M.HasDegree n a ∧ A.M.d a = 0 ∧ ∀ y, (A.S y).cl (A.ρ y a) = τ y := by
  let P x a := A.g.Eq x (A.M.d a) 0 ∧ (A.S x).cl (A.ρ x a) = τ x
  obtain ⟨a,ha,ga⟩ := A.g.paste_mod_exact
    (A.g.canGlue_of_van_below A.bounded n fun i hi => A.van_of_Z i (hz i hi))
    univ isOpen_univ P (by
      intro x _
      obtain ⟨a,ha,e,v⟩ := hl x
      exact ⟨a,ha,(A.g.nhd e).and v⟩) (by
      rintro x _ a b _ _ ⟨ea,va⟩
      constructor
      · rintro ⟨eb,vb⟩
        apply A.reflect
        · rw [map_sub]
          simpa using A.g.sub ea eb
        · rw [map_sub, map_sub, va, vb, sub_self]
      · rintro ⟨c,e⟩
        constructor
        · have h := A.g.d e
          rw [A.M.d_comp_d, map_sub] at h
          simpa using A.g.sub ea (A.g.symm h)
        · rw [← va, eq_comm, ← sub_eq_zero, ← map_sub, ← map_sub,
            ← A.eq_res e, ← (A.ρ x).d, (A.S x).cl_d])
  exact ⟨a,ha,A.g.ext (fun y => (ga y (mem_univ _)).1), fun y => (ga y (mem_univ _)).2⟩

structure Hom (B : Resolution X) where
  f : A.M.Hom B.M
  s (x : X) : (A.S x).Hom (B.S x)
  eq {x a b} : A.g.Eq x a b → B.g.Eq x (f a) (f b)
  comm (x a) : B.ρ x (f a) = s x (A.ρ x a)

end Resolution

end Resolution

section Cone

namespace Resolution

variable {X : Type} [TopologicalSpace X] {A B : Resolution X}

@[implicit_reducible] def shift (A : Resolution X) (k : ℤ) : Resolution X where
  M := A.M.shift k
  S x := (A.S x).shift k
  g :=
    { Eq := A.g.Eq
      refl := A.g.refl
      symm := A.g.symm
      trans := A.g.trans
      sub := A.g.sub
      d := A.g.d
      p n := A.g.p (n-k)
      nhd := A.g.nhd
      glue := A.g.glue
      ext := A.g.ext }
  bounded := by
    obtain ⟨m,h⟩ := A.bounded
    exact ⟨m+k, fun i hi => h (i-k) (by omega)⟩
  ρ x := (A.ρ x).shift k
  eq_res := A.eq_res
  lift := A.lift

namespace Hom

variable (f : A.Hom B)

@[implicit_reducible] def cone : Resolution X where
  M := f.f.cone
  S x := (f.s x).cone
  g :=
    { Eq := fun x a b => A.g.Eq x a.1 b.1 ∧ B.g.Eq x a.2 b.2
      refl := ⟨A.g.refl, B.g.refl⟩
      symm e := ⟨A.g.symm e.1, B.g.symm e.2⟩
      trans e h := ⟨A.g.trans e.1 h.1, B.g.trans e.2 h.2⟩
      sub e h := ⟨A.g.sub e.1 h.1, B.g.sub e.2 h.2⟩
      p n e := ⟨A.g.p n e.1, B.g.p _ e.2⟩
      d e := ⟨A.g.d e.1, B.g.sub (f.eq e.1) (B.g.d e.2)⟩
      nhd e := (A.g.nhd e.1).and (B.g.nhd e.2)
      ext e := Prod.ext (A.g.ext fun x => (e x).1) (B.g.ext fun x => (e x).2)
      glue U op z h := by
        obtain ⟨a,ha⟩ := A.g.glue U op (fun i => (z i).1)
          (fun i j x xi xj => (h i j x xi xj).1)
        obtain ⟨b,hb⟩ := B.g.glue U op (fun i => (z i).2)
          (fun i j x xi xj => (h i j x xi xj).2)
        exact ⟨(a,b), fun i x xi => ⟨ha i x xi, hb i x xi⟩⟩ }
  bounded := by
    obtain ⟨m,h⟩ := A.bounded
    obtain ⟨n,k⟩ := B.bounded
    refine ⟨min m n, fun i hi z hz => ?_⟩
    obtain ⟨h₁,h₂⟩ := (f.f.cone_hasDegree i z).mp hz
    exact Prod.ext (h i (by omega) _ h₁) (k (i-1) (by omega) _ h₂)
  ρ x := f.f.coneMap _ _ _ (f.comm x)
  eq_res e := Prod.ext (A.eq_res e.1) (B.eq_res e.2)
  lift x z y dz dy := by
    obtain ⟨a,da,va⟩ := A.lift x z.1 y.1 dz.1 (congrArg Prod.fst dy)
    obtain ⟨b,db,vb⟩ := B.lift x (f.f a - z.2) y.2 (by
      rw [map_sub, f.f.d]
      exact B.g.trans (B.g.sub (f.eq da) B.g.refl) dz.2) (by
      have e : B.ρ x z.2 = f.s x y.1 - (B.S x).d y.2 := congrArg Prod.snd dy
      rw [map_sub, f.comm, va, e, sub_sub_cancel])
    refine ⟨(a,b), ⟨da,?_⟩, Prod.ext va vb⟩
    change B.g.Eq x (f.f a - B.M.d b) z.2
    simpa using B.g.sub (B.g.refl (a := f.f a)) db

theorem iso (h : ∀ x, (f.s x).QuasiIso) : f.f.QuasiIso :=
  f.f.iso_iff_cone.mpr fun n =>
    f.cone.Z n (fun i _ x => (f.s x).iso_iff_cone.mp (h x) i)

end Hom
end Resolution

end Cone

section Lift

theorem lift {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] (i : C(Y,X)) (hi : IsClosedEmbedding i)
    (a : cochainComplex X) (b : cochainComplex Y)
    (ha : ∀ y, GermEq (i y) ((cochainComplex X).d a) 0) (hb : cochainComplex.pull i a = (cochainComplex Y).d b) :
    ∃ c, (∀ y, GermEq (i y) ((cochainComplex X).d c) a) ∧ cochainComplex.pull i c = b := by
  obtain ⟨c,h₁,h₂,-⟩ := cochainComplex.extend_d hi hb.symm
    (fun y => notMem_supp.mpr (ha y)) isOpen_univ (by simp)
  exact ⟨c,h₂,h₁⟩

end Lift

section Base

/-!
## Alexander–Spanier resolution on the base, and its relative version
-/

variable {X E B : Type} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace B]

def Germs.push {M : RationalComplex.{0}} (g : Germs E M) (p : C(E,B)) (h : IsClosedMap p) :
    Germs B M where
  Eq y a b := ∀ x, p x = y → g.Eq x a b
  refl _ _ := g.refl
  symm e x hx := g.symm (e x hx)
  trans e f x hx := g.trans (e x hx) (f x hx)
  sub e f x hx := g.sub (e x hx) (f x hx)
  p n e x hx := g.p n (e x hx)
  d e x hx := g.d (e x hx)
  nhd e := h.eventually_nhds_fiber _ (fun x hx => g.nhd (e x hx))
  ext e := g.ext (fun x => e (p x) x rfl)
  glue U op a coh := by
    obtain ⟨b,hb⟩ := g.glue (fun i => p ⁻¹' U i) (fun i => (op i).preimage p.continuous) a
      (fun i j x xi xj => coh i j (p x) xi xj x rfl)
    exact ⟨b, by rintro i _ yi x rfl; exact hb i x yi⟩

variable (X)

theorem bounded_cochainComplex : Germs.Bounded (cochainComplex X) :=
  ⟨-1, fun n hn a ha => ha.eq.symm.trans (cochainComplex.p_negative n (by omega) a)⟩

def inc (p : C(E,B)) (y : B) : C(p ⁻¹' {y}, E) := ⟨Subtype.val,continuous_subtype_val⟩

def ptMap := ContinuousMap.const X ()

def ptPull := cochainComplex.pullbackHom (ptMap X)

variable [MetrizableSpace X] [MetrizableSpace E] [MetrizableSpace B]

@[implicit_reducible] def base : Resolution X where
  M := cochainComplex X
  S _ := cochainComplex Unit
  g :=
    { Eq := GermEq
      refl := GermEq.refl
      symm := GermEq.symm
      trans := GermEq.trans
      sub := GermEq.sub
      p n h := h.p n
      d := GermEq.d
      nhd := GermEq.eventually
      ext := GermEq.ext
      glue := cochainComplex.patch }
  bounded := bounded_cochainComplex X
  ρ x := cochainComplex.pullbackHom (.const Unit x)
  eq_res e := GermEq.ext fun _ => GermEq.pull e
  lift x a b ha hb := by
    have he : IsClosedEmbedding (ContinuousMap.const Unit x) :=
      (ContinuousMap.const Unit x).continuous.isClosedEmbedding (fun _ _ _ => Subsingleton.elim ..)
    obtain ⟨c,hc,e⟩ := lift _ he a b (fun _ => ha) hb
    exact ⟨c,hc (),e⟩

variable (p : C(E,B)) (h : IsClosedMap p)

@[implicit_reducible] def over (h : IsClosedMap p) : Resolution B where
  M := cochainComplex E
  S y := cochainComplex (p ⁻¹' {y})
  g := (base E).g.push p h
  bounded := bounded_cochainComplex E
  ρ y := cochainComplex.pullbackHom (inc p y)
  eq_res e := GermEq.ext fun x => GermEq.pull (e x.1 x.2)
  lift y a b ha hb := by
    have he : IsClosedEmbedding (inc p y) :=
      (isClosed_singleton.preimage p.continuous).isClosedEmbedding_subtypeVal
    obtain ⟨c,hc,e⟩ := lift _ he a b (fun x => ha x.1 x.2) hb
    exact ⟨c,fun x hx => hc ⟨x,hx⟩,e⟩

@[implicit_reducible] def rel : (base B).Hom (over p h) where
  f := cochainComplex.pullbackHom p
  s y := ptPull (p ⁻¹' {y})
  eq := by
    rintro _ _ _ e x rfl
    exact GermEq.pull e
  comm y a := by
    change cochainComplex.pull (inc p y) (cochainComplex.pull p a) =
      cochainComplex.pull (ptMap (p ⁻¹' {y})) (cochainComplex.pull (.const Unit y) a)
    rw [← cochainComplex.pull_comp, ← cochainComplex.pull_comp]
    congr 2
    exact ContinuousMap.ext fun x => x.2

end Base

section Fiber

/-!
## Cohomology of orbit fibers

Pullback to the acting group identifies the cohomology of every
orbit with the cohomology of the group, by finite transfer.
-/

theorem avg {D M : Type} [Fintype D] [Nonempty D]
    [AddCommGroup M] [Module ℚ M] (f : D → M) (a : M) (h : ∀ g, f g = a) :
    ((Fintype.card D : ℚ))⁻¹ • ∑ g, f g = a := by
  simp only [h, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by simp)]

/-- For a finite deck quotient with trivial deck action in cohomology,
pullback is an isomorphism in cohomology, by averaging/descent. -/
theorem transfer {X Y D : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace Y] [Group D] [Finite D] [MulAction D X] [ContinuousConstSMul D X]
    (p : C(X,Y)) (h : IsQuotientCoveringMap p D)
    (triv : ∀ (g : D) (a : cochainComplex X), (cochainComplex X).d a = 0 →
      (cochainComplex X).cl (cochainComplex.pull ⟨_, continuous_const_smul g⟩ a) = (cochainComplex X).cl a) :
    (cochainComplex.pullbackHom p).QuasiIso := by
  let := Fintype.ofFinite D
  let s (g : D) : C(X,X) := ⟨_, continuous_const_smul g⟩
  let t (a : cochainComplex X) := ((Fintype.card D : ℚ))⁻¹ • ∑ g : D, cochainComplex.pull (s g) a
  have hp := h.isCoveringMap.isLocalHomeomorph
  have inj := pull_injective p hp h.surjective
  have desc (a) : ∃ b, cochainComplex.pull p b = t a := by
    refine descends D p hp h.surjective (fun _ _ => h.apply_eq_iff_mem_orbit) _ (fun g => ?_)
    have e (i) : (s i).comp (s g) = s (i*g) :=
      ContinuousMap.ext fun _ => (mul_smul ..).symm
    change cochainComplex.pull (s g) _ = _
    simp only [t, map_smul, map_sum, ← cochainComplex.pull_comp, e]
    congr 1
    exact Equiv.sum_comp (Equiv.mulRight g) (fun i => cochainComplex.pull (s i) a)
  have dt (a) : (cochainComplex X).d (t a) = t ((cochainComplex X).d a) := by simp [t, cochainComplex.d_pull]
  intro n
  constructor
  · rw [RationalComplex.Hom.injective_iff]
    intro b _ db eb
    obtain ⟨a, da⟩ := ((cochainComplex X).cl_zero ((cochainComplex.pullbackHom p).dx db)).mp eb
    obtain ⟨c, hc⟩ := desc a
    refine ((cochainComplex Y).cl_zero db).mpr ⟨c, inj ?_⟩
    rw [← cochainComplex.d_pull, hc, dt, da, cochainComplex.pullHom_apply]
    apply avg
    intro g
    have : p.comp (s g) = p := ContinuousMap.ext fun _ =>
      h.apply_eq_iff_mem_orbit.mpr ⟨g,rfl⟩
    rw [← cochainComplex.pull_comp, this]
  · apply RationalComplex.Hom.surjective_of_exists
    intro u _
    obtain ⟨a, da, rfl⟩ := (cochainComplex X).cl_surjective u
    obtain ⟨b,hb⟩ := desc a
    have db : (cochainComplex Y).d b = 0 := inj (by
      rw [← cochainComplex.d_pull, hb, dt, da]
      simp [t])
    refine ⟨(cochainComplex Y).cl b, ?_⟩
    rw [(cochainComplex.pullbackHom p).h_cl db, cochainComplex.pullHom_apply, hb]
    simp only [t, map_smul, map_sum]
    exact avg _ _ (fun g => triv g a da)

variable {G : Type} [TopologicalSpace G] [MetrizableSpace G] [CompactSpace G]

/-- In a family of maps out of a compact space, the pulled-back class
is locally constant. Only closedness near a given image is necessary. -/
theorem family {Y X : Type} [TopologicalSpace Y] [MetrizableSpace Y]
    [TopologicalSpace X] (f : Y → C(G,X))
    (hf : Continuous fun z : G × Y => f z.2 z.1)
    (a : cochainComplex X) (y : Y) (ha : ∀ g, GermEq (f y g) ((cochainComplex X).d a) 0) :
    ∀ᶠ z in 𝓝 y,
      (cochainComplex G).cl (cochainComplex.pull (f z) a) = (cochainComplex G).cl (cochainComplex.pull (f y) a) := by
  let F : C(G×Y,X) := ⟨_, hf⟩
  let K : C(G×Y,X) := ⟨fun z => f y z.1, (f y).continuous.comp continuous_fst⟩
  let b := cochainComplex.pull F a - cochainComplex.pull K a
  let i (z : Y) : C(G,G×Y) := ⟨fun g => (g,z), by fun_prop⟩
  have ei : IsClosedEmbedding (i y) :=
    (i y).continuous.isClosedEmbedding (fun _ _ e => congrArg Prod.fst e)
  have db (g) : GermEq (i y g) ((cochainComplex (G×Y)).d b) 0 := by
    have e : GermEq (F (i y g)) ((cochainComplex X).d a) 0 := ha g
    have e' : GermEq (K (i y g)) ((cochainComplex X).d a) 0 := ha g
    simpa [b, cochainComplex.d_pull] using e.pull.sub e'.pull
  have ib (z) : cochainComplex.pull (i z) b = cochainComplex.pull (f z) a - cochainComplex.pull (f y) a := by
    dsimp only [b]
    rw [map_sub, ← cochainComplex.pull_comp, ← cochainComplex.pull_comp]
    rfl
  obtain ⟨c,hc,_⟩ := lift (i y) ei b 0 db (by rw [ib, sub_self, map_zero])
  have ev := isClosedMap_snd_of_compactSpace.eventually_nhds_fiber
    (p := fun x => GermEq x ((cochainComplex (G×Y)).d c) b) y (by
      rintro ⟨g,u⟩ e
      change u = y at e
      subst u
      exact (hc g).eventually)
  filter_upwards [ev] with z hz
  have eq : cochainComplex.pull (i z) ((cochainComplex (G×Y)).d c) = cochainComplex.pull (i z) b :=
    GermEq.ext (fun g => (hz _ rfl).pull)
  rw [← sub_eq_zero, ← map_sub, ← ib, ← eq, ← cochainComplex.d_pull, (cochainComplex G).cl_d]

variable [Group G] [IsTopologicalGroup G] [PreconnectedSpace G]

def right (g : G) : C(G,G) := ⟨(· * g), by fun_prop⟩

theorem right_cl (g : G) (a : cochainComplex G) (ha : (cochainComplex G).d a = 0) :
    (cochainComplex G).cl (cochainComplex.pull (right g) a) = (cochainComplex G).cl a := by
  have loc : IsLocallyConstant (fun g => (cochainComplex G).cl (cochainComplex.pull (right g) a)) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun g =>
      family right continuous_mul a g (fun _ => by rw [ha]; exact .refl)
  have e : right (1 : G) = .id G := ContinuousMap.ext mul_one
  simpa [e] using IsLocallyConstant.iff_is_const.mp loc g 1

namespace AlmostFreeQuotient

open MulAction

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    [MulAction G E] [ContinuousSMul G E] [MetrizableSpace E]
    {p : E → B}

/-- Orbit map to a fiber. -/
def orbitMap (hp : AlmostFreeQuotient G p) (b : B) (x : E) (hx : p x = b) :
    C(G, p ⁻¹' {b}) where
  toFun g := ⟨g • x, ((hp.rel _ _).mpr ⟨_,rfl⟩).trans hx⟩
  continuous_toFun := by fun_prop

omit [PreconnectedSpace G] in
theorem covering_orbitMap (hp : AlmostFreeQuotient G p) (x : E) :
    IsQuotientCoveringMap (hp.orbitMap _ x rfl) (stabilizer G x).op := by
  have surj : Surjective (hp.orbitMap _ x rfl) := by
    rintro ⟨y, hy⟩
    obtain ⟨g, rfl⟩ := (hp.rel y x).mp hy
    exact ⟨g, rfl⟩
  have hc := (hp.orbitMap _ x rfl).continuous
  apply (hc.isClosedMap.isQuotientMap hc surj).isQuotientCoveringMap_of_subgroupOp
  · exact (hp.finite x).isDiscrete
  · intro g h
    rw [Subtype.ext_iff]
    change g • x = h • x ↔ (g⁻¹ * h) • x = x
    rw [mul_smul, inv_smul_eq_iff, eq_comm]

theorem orbit_iso (hp : AlmostFreeQuotient G p) (b : B) (x : E) (hx : p x = b) :
    (cochainComplex.pullbackHom (hp.orbitMap b x hx)).QuasiIso := by
  subst b
  have : Finite (stabilizer G x).op := by
    have : Finite (stabilizer G x) := (hp.finite x).to_subtype
    exact Finite.of_injective (fun z => (⟨z.val.unop,z.property⟩ : stabilizer G x))
      (fun _ _ e => Subtype.ext (congrArg (fun t : stabilizer G x => MulOpposite.op t.val) e))
  exact transfer _ (hp.covering_orbitMap x) (fun g => right_cl g.val.unop)

omit [MetrizableSpace E] in
theorem orbit_eq (hp : AlmostFreeQuotient G p) (b : B) (x y : E) (hx : p x = b) (hy : p y = b)
    (u : (cochainComplex (p ⁻¹' {b})).H) :
    (cochainComplex.pullbackHom (hp.orbitMap b x hx)).onCohomology u = (cochainComplex.pullbackHom (hp.orbitMap b y hy)).onCohomology u := by
  obtain ⟨g,hg⟩ := (hp.rel _ _).mp (hx.trans hy.symm)
  have e : (hp.orbitMap b y hy).comp (right g) = hp.orbitMap b x hx :=
    ContinuousMap.ext fun z => Subtype.ext ((mul_smul z g y).trans (congrArg (z • ·) hg))
  obtain ⟨a, da, rfl⟩ := (cochainComplex _).cl_surjective u
  rw [← e, RationalComplex.Hom.h_cl _ da, RationalComplex.Hom.h_cl _ da, cochainComplex.pullHom_apply, cochainComplex.pull_comp]
  exact right_cl _ _ (by rw [cochainComplex.d_pull, da, map_zero])

end AlmostFreeQuotient

end Fiber

section Line

/-!
## Single-generator cohomology of the relative cone on a spherical fiber
-/

/-- A generator, when cohomology is a line in degree d. -/
structure CyclicGenerator (M : RationalComplex.{0}) (d : ℤ) (u : M.H) : Prop where
  homogeneous : M.ClassHasDegree d u
  ne : u ≠ 0
  span {n : ℤ} {a : M.H} : M.ClassHasDegree n a → ∃ c : ℚ, c • u = a

variable {M N : RationalComplex.{0}} {d : ℤ} {u : M.H} {v : N.H}

theorem CyclicGenerator.z (l : CyclicGenerator M d u) {n : ℤ} (h : n ≠ d) : M.Vanishes n := by
  intro a ha
  obtain ⟨c,rfl⟩ := l.span ha
  rw [← ha.eq, ← (l.homogeneous.smul c).eq, M.ππ, ite_eq_right h]

theorem CyclicGenerator.iso (l : CyclicGenerator M d u) (k : CyclicGenerator N d v)
    (f : M.Hom N) (e : f.onCohomology u = v) :
    f.QuasiIso := by
  intro n
  constructor
  · intro a ha hz
    obtain ⟨c,rfl⟩ := l.span ha
    rw [map_smul, e] at hz
    by_cases h : c = 0
    · rw [h, zero_smul]
    exact (k.ne (by rw [← inv_smul_smul₀ h v, hz, smul_zero])).elim
  · apply RationalComplex.Hom.surjective_of_exists
    intro b hb
    obtain ⟨c,rfl⟩ := k.span hb
    exact ⟨c • u, by rw [map_smul, e]⟩

theorem line_point : CyclicGenerator (cochainComplex Unit) 0 1 where
  homogeneous := H.on_one
  ne h := by
    have e := congrArg H.point h
    rw [map_one, map_zero] at e
    exact one_ne_zero e
  span _ := ⟨_,(H.eq_smul_point_of_subsingleton () _).symm⟩

theorem line_point_shift (k : ℤ) :
    CyclicGenerator ((cochainComplex Unit).shift k) k (((cochainComplex Unit).shift k).cl (1 : cochainComplex Unit)) := by
  let f := (cochainComplex Unit).unshift k
  have e : f (((cochainComplex Unit).shift k).cl (1 : cochainComplex Unit)) = 1 :=
    ((cochainComplex Unit).unshift_cl k cochainComplex.d_one).trans cochainComplex.cl_one
  constructor
  · rw [RationalComplex.shift_classHasDegree, e, sub_self]
    exact line_point.homogeneous
  · intro h
    rw [h, map_zero] at e
    exact line_point.ne e.symm
  · intro n a ha
    rw [RationalComplex.shift_classHasDegree] at ha
    obtain ⟨c,hc⟩ := line_point.span ha
    exact ⟨c, f.injective (by rw [map_smul, e]; exact hc)⟩

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Reduced cohomology of a sphere. -/
structure SphereClass (d : ℤ) (u : H X) : Prop where
  homogeneous : (cochainComplex X).ClassHasDegree d u
  ne : u ≠ 0
  top {a} : (cochainComplex X).ClassHasDegree d a → ∃ c : ℚ, c • u = a
  zero {a} : (cochainComplex X).ClassHasDegree 0 a → ∃ c : ℚ, c • 1 = a
  z {n} : n ≠ d → n ≠ 0 → (cochainComplex X).Vanishes n

theorem SphereClass.lift {u : H X} (l : SphereClass d u)
    (p : C(X,Y)) (hp : (cochainComplex.pullbackHom p).QuasiIso) :
    ∃ v : H Y, SphereClass d v ∧ (cochainComplex.pullbackHom p).onCohomology v = u := by
  let f := cochainComplex.pullbackHom p
  obtain ⟨v,hv,e⟩ := hp.surj d u l.homogeneous
  refine ⟨v, ⟨hv, ?_, ?_, ?_, ?_⟩, e⟩
  · intro h
    rw [h,map_zero] at e
    exact l.ne e.symm
  · intro a ha
    obtain ⟨c,h⟩ := l.top (f.maps_classHasDegree ha)
    exact ⟨c, (hp.inj d).eq (hv.smul c) ha (by rw [map_smul, e]; exact h)⟩
  · intro a ha
    obtain ⟨c,h⟩ := l.zero (f.maps_classHasDegree ha)
    have one : f.onCohomology 1 = 1 := map_one (H.pull p)
    exact ⟨c, (hp.inj 0).eq (H.on_one.smul c) ha (by rw [map_smul, one]; exact h)⟩
  · intro n nd nz a ha
    exact hp.inj n a ha (l.z nd nz _ (f.maps_classHasDegree ha))

theorem SphereClass.line [Nonempty X] {u : H X} (l : SphereClass d u) (hd : d ≠ 0) :
    CyclicGenerator (ptPull X).cone (d+1) ((ptPull X).send u) := by
  let f := ptPull X
  have inj : Function.Injective f.onCohomology := by
    let i := ContinuousMap.const Unit (Classical.arbitrary X)
    apply Function.LeftInverse.injective (g := H.pull i)
    intro a
    exact (H.pull_comp (ptMap X) i a).symm.trans (H.pull_id a)
  refine ⟨f.classHasDegree_send l.homogeneous, ?_, ?_⟩
  · intro e
    obtain ⟨a,ha,h⟩ := (f.atY_classHasDegree l.homogeneous).mp e
    rw [line_point.z hd a ha, map_zero] at h
    exact l.ne h.symm
  · intro n c hc
    obtain ⟨b,hb,rfl⟩ := (f.atCone_classHasDegree hc).mp (inj (by rw [map_zero, f.h_fst]))
    by_cases e : n-1 = d
    · obtain ⟨r,rfl⟩ := l.top (e ▸ hb)
      exact ⟨r,(map_smul _ _ _).symm⟩
    refine ⟨0, (zero_smul _ _).trans (Eq.symm ?_)⟩
    by_cases z : n-1 = 0
    · obtain ⟨r,rfl⟩ := l.zero (z ▸ hb)
      have one : f.onCohomology 1 = 1 := map_one (H.pull _)
      exact (f.atY _).mpr ⟨r • 1, by rw [map_smul, one]⟩
    · rw [l.z e z b hb, map_zero]

end Line

section Cup

/-!
## Cupping with a relative Thom cocycle, and the Gysin argument
-/

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k : ℤ}

lemma pmul {a : cochainComplex X} (ha : (cochainComplex X).HasDegree k a) (b : cochainComplex X)
    (n : ℤ) :
    (cochainComplex X).p n (a * b) = a * (cochainComplex X).p (n-k) b := by
  simpa [ha.eq] using cochainComplex.p_p_mul k (n-k) a b

def cupHom (f : C(X,Y)) (hk : Even k)
    (z : (cochainComplex.pullbackHom f).cone) (hz : (cochainComplex.pullbackHom f).cone.HasDegree k z)
    (dz : (cochainComplex.pullbackHom f).cone.d z = 0) :
    ((cochainComplex Y).shift k).Hom (cochainComplex.pullbackHom f).cone where
  f :=
    { toFun := fun a => (z.1 * (show (cochainComplex Y).carrier from a), z.2 * cochainComplex.pull f a)
      map_add' := by
        intro (a : cochainComplex Y) b
        apply Prod.ext
        · exact mul_add z.1 a b
        · change z.2 * cochainComplex.pull f ((show (cochainComplex Y).carrier from a)+(show (cochainComplex Y).carrier from b)) = _ + (_ : cochainComplex X)
          rw [map_add, mul_add]
      map_smul' := by
        intro r (a : cochainComplex Y)
        apply Prod.ext
        · exact mul_smul_comm ..
        · change z.2 * cochainComplex.pull f (r • a) = r • _
          rw [map_smul, mul_smul_comm] }
  p n a := by
    obtain ⟨h₁,h₂⟩ := ((cochainComplex.pullbackHom f).cone_hasDegree k z).mp hz
    apply Prod.ext
    · exact pmul h₁ a n
    · change (cochainComplex X).p (n-1) (z.2 * cochainComplex.pull f a) = z.2 * cochainComplex.pull f ((cochainComplex Y).p (n-k) a)
      rw [pmul h₂, cochainComplex.p_pull, sub_sub_sub_cancel_right]
  d a := by
    obtain ⟨h₁,h₂⟩ := ((cochainComplex.pullbackHom f).cone_hasDegree k z).mp hz
    obtain ⟨d₁,d₂⟩ := ((cochainComplex.pullbackHom f).cone_cocycle z).mp dz
    apply Prod.ext
    · change (cochainComplex Y).d (z.1 * (show (cochainComplex Y).carrier from a)) = z.1 * (cochainComplex Y).d a
      rw [cochainComplex.d_mul, d₁, zero_mul, zero_add, h₁.σ_eq, hk.neg_one_zpow, one_smul]
    · change cochainComplex.pull f (z.1 * (show (cochainComplex Y).carrier from a)) - (cochainComplex X).d (z.2 * cochainComplex.pull f a)
          = z.2 * cochainComplex.pull f ((cochainComplex Y).d a)
      rw [cochainComplex.d_mul, d₂, cochainComplex.pullHom_apply, cochainComplex.d_pull, map_mul, h₂.σ_eq,
        zpow_sub₀ (by decide : (-1:ℚ) ≠ 0), hk.neg_one_zpow,
        zpow_one, div_neg, one_div_one, neg_one_smul, neg_mul,
        ← sub_eq_add_neg, sub_sub_cancel]

abbrev cone (p : C(X,Y)) [MetrizableSpace X] [MetrizableSpace Y]
    (h : IsClosedMap p) : Resolution Y :=
  (rel p h).cone

variable [MetrizableSpace X] [MetrizableSpace Y]

def cup (p : C(X,Y)) (h : IsClosedMap p) (hk : Even k)
    (z : (cone p h).M) (hz : (cone p h).M.HasDegree k z) (dz : (cone p h).M.d z = 0) :
    ((base Y).shift k).Hom (cone p h) where
  f := cupHom p hk z hz dz
  s y := cupHom (ptMap (p ⁻¹' {y})) hk ((cone p h).ρ y z)
    (((cone p h).ρ y).maps_hasDegree hz)
    (((cone p h).ρ y).dx dz)
  eq := by
    intro y a b e
    change GermEq y a b at e
    exact ⟨GermEq.refl.mul e, by rintro x rfl; exact GermEq.refl.mul e.pull⟩
  comm y a := by
    change (cochainComplex.pullbackHom p).cone at z
    change cochainComplex Y at a
    apply Prod.ext
    · exact map_mul (cochainComplex.pull (.const Unit y)) (z.1 : cochainComplex Y) (a : cochainComplex Y)
    · let i := inc p y
      have e : cochainComplex.pull i (cochainComplex.pull p a) = cochainComplex.pull (ptMap (p ⁻¹' {y})) (cochainComplex.pull (.const Unit y) a) :=
        (rel p h).comm y a
      exact (map_mul (cochainComplex.pull i) (z.2 : cochainComplex X) (cochainComplex.pull p a)).trans (congrArg _ e)

/-- It suffices to construct a Thom cocycle. -/
theorem even_of_thom (p : C(X,Y)) (h : IsClosedMap p)
    (hk : Even k) (hk' : 0 < k)
    (z : (cone p h).M) (hz : (cone p h).M.HasDegree k z) (dz : (cone p h).M.d z = 0)
    (l : ∀ y, CyclicGenerator ((cone p h).S y) k (((cone p h).S y).cl ((cone p h).ρ y z)))
    (hX : OddVanishes X) : OddVanishes Y := by
  let C := cone p h
  let f := cup p h hk z hz dz
  have iso : f.f.QuasiIso := f.iso (by
    intro y
    let Z : (ptPull (p ⁻¹' {y})).cone := C.ρ y z
    apply (line_point_shift k).iso (l y)
    have e : f.s y (1 : cochainComplex Unit) = Z := by
      change (Z.1 * (1 : cochainComplex Unit), Z.2 * cochainComplex.pull (ptMap _) 1) = Z
      rw [map_one, mul_one, mul_one]
      rfl
    exact ((f.s y).h_cl cochainComplex.d_one).trans (congrArg (C.S y).cl e))
  intro n hn
  generalize hd : (n+1).toNat = m
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
    by_cases neg : n < 0
    · exact H.Z_negative n neg
    have van : ((cochainComplex Y).shift k).Vanishes n :=
      ((cochainComplex Y).shift_vanishes k n).mpr (ih _ (by omega) (n-k) (hn.sub_even hk) rfl)
    have vz : C.M.Vanishes n := by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := iso.surj n _ hb
      rw [van _ ha, map_zero]
    have inj := ((cochainComplex.pullbackHom p).cone_vanishes_iff.mp vz).1
    exact fun _ ha => inj _ ha (hX n hn _ ((cochainComplex.pullbackHom p).maps_classHasDegree ha))

end Cup

section Thom

/-!
## Constructing the relative Thom cocycle
-/

variable {G E B : Type}
    [TopologicalSpace E] [MetrizableSpace E]
    [TopologicalSpace B]

section

variable [MetrizableSpace B]

/-- Extending a stalk cohomology class to a cochain closed near a fiber. -/
lemma extend {p : C(E,B)} (h : IsClosedMap p)
    (b : B) {u : H (p ⁻¹' {b})} {d : ℤ} (hu : (cochainComplex (p ⁻¹' {b})).ClassHasDegree d u) :
    ∃ c, (cochainComplex E).HasDegree d c ∧ (over p h).g.Eq b ((cochainComplex E).d c) 0 ∧
      (cochainComplex (p ⁻¹' {b})).cl (cochainComplex.pull (inc p b) c) = u := by
  let R := over p h
  obtain ⟨a,ha,da,rfl⟩ := hu.rep
  obtain ⟨c,dc,e⟩ := R.lift b 0 a (by rw [map_zero]; exact R.g.refl)
    ((map_zero _).trans da.symm)
  refine ⟨R.M.p d c, R.M.hasDegree_p .., ?_, ?_⟩
  · change R.g.Eq b (R.M.d (R.M.p d c)) 0
    rw [R.M.d_project]
    simpa using R.g.p (d+1) dc
  · have : R.ρ b (R.M.p d c) = a :=
      ((R.ρ b).p ..).symm.trans ((congrArg _ e).trans ha.eq)
    exact congrArg _ this

end

namespace AlmostFreeQuotient

variable [TopologicalSpace G] [MetrizableSpace G] [CompactSpace G]
    [Group G] [IsTopologicalGroup G] [PreconnectedSpace G]
    [MulAction G E] [ContinuousSMul G E]
    {p : C(E,B)} (hp : AlmostFreeQuotient G p)

section

variable [MetrizableSpace B]

def act (G : Type) [Group G] [TopologicalSpace G]
    [MulAction G E] [ContinuousSMul G E] (x : E) : C(G,E) :=
  ⟨(· • x), by fun_prop⟩

omit [MetrizableSpace G] [IsTopologicalGroup G] [PreconnectedSpace G] in
lemma compare (b : B) (x : E) (hx : p x = b) (c : cochainComplex E)
    (dc : (over p hp.isClosedMap).g.Eq b ((cochainComplex E).d c) 0) :
    (cochainComplex.pullbackHom (hp.orbitMap b x hx)).onCohomology ((cochainComplex (p ⁻¹' {b})).cl (cochainComplex.pull (inc p b) c)) =
      (cochainComplex G).cl (cochainComplex.pull (act G x) c) := by
  have h : (cochainComplex (p ⁻¹' {b})).d (cochainComplex.pull (inc p b) c) = 0 := (over p hp.isClosedMap).res_closed dc
  rw [RationalComplex.Hom.h_cl _ h, cochainComplex.pullHom_apply,
    ← cochainComplex.pull_comp]
  rfl

/-- For the canonical local system of fiber classes indexed by a class
on G, extension at one fiber already realizes the classes nearby. -/
lemma nearby {d : ℤ} {w : H G} {u : (b : B) → H (p ⁻¹' {b})}
    (hu : ∀ b, (cochainComplex (p ⁻¹' {b})).ClassHasDegree d (u b))
    (eu : ∀ b x hx, (cochainComplex.pullbackHom (hp.orbitMap b x hx)).onCohomology (u b) = w) (b : B) :
    ∃ c : cochainComplex E, (cochainComplex E).HasDegree d c ∧ (over p hp.isClosedMap).g.Eq b ((cochainComplex E).d c) 0 ∧
      ∀ᶠ y in 𝓝 b, (cochainComplex (p ⁻¹' {y})).cl (cochainComplex.pull (inc p y) c) = u y := by
  obtain ⟨c,hc,dc,vc⟩ := extend hp.isClosedMap b (hu b)
  have ev := hp.isClosedMap.eventually_nhds_fiber
    (p := fun x => (cochainComplex G).cl (cochainComplex.pull (act G x) c) = w) b (by
      intro x hx
      have loc := family (act G) continuous_smul c x (fun g =>
        dc (g • x) (((hp.rel _ _).mpr ⟨g,rfl⟩).trans hx))
      rw [← hp.compare b x hx c dc, vc, eu b x hx] at loc
      exact loc)
  refine ⟨c,hc,dc,?_⟩
  filter_upwards [ev, (over p hp.isClosedMap).g.nhd dc] with y h e
  obtain ⟨x,hx⟩ := hp.quotient.surjective y
  apply ((hp.orbit_iso y x hx).inj d).eq _ (hu y)
  · rw [hp.compare y x hx c e, eu]
    exact h x hx
  · exact (hc.A_pull _).cl ((over p hp.isClosedMap).res_closed e)

lemma realizable {d : ℤ} {w : H G} {u : (b : B) → H (p ⁻¹' {b})}
    (hu : ∀ b, (cochainComplex (p ⁻¹' {b})).ClassHasDegree d (u b))
    (eu : ∀ b x hx, (cochainComplex.pullbackHom (hp.orbitMap b x hx)).onCohomology (u b) = w) (b : B) :
    let C := cone p hp.isClosedMap
    ∃ z, C.M.HasDegree (d+1) z ∧ C.g.Eq b (C.M.d z) 0 ∧
      ∀ᶠ y in 𝓝 b, (C.S y).cl (C.ρ y z) = (ptPull (p ⁻¹' {y})).send (u y) := by
  intro C
  let R := over p hp.isClosedMap
  let f := cochainComplex.pullbackHom p
  obtain ⟨c,hc,dc,vc⟩ := hp.nearby hu eu b
  refine ⟨f.inr c, ?_, ?_, ?_⟩
  · change f.cone.HasDegree (d+1) (f.inr c)
    rw [RationalComplex.HasDegree, f.p_inr, add_sub_cancel_right, hc.eq]
  · change C.g.Eq b (f.cone.d (f.inr c)) 0
    rw [f.d_inr]
    refine ⟨(base B).g.refl, ?_⟩
    change R.g.Eq b (-R.M.d c) 0
    change R.g.Eq b (R.M.d c) 0 at dc
    simpa using R.g.sub (R.g.refl (a := 0)) dc
  · filter_upwards [vc, R.g.nhd dc] with y h e
    have j : (cochainComplex (p ⁻¹' {y})).d (cochainComplex.pull (inc p y) c) = 0 := R.res_closed e
    rw [← h, RationalComplex.Hom.send_cl _ j]
    apply congrArg
    exact Prod.ext (map_zero (cochainComplex.pull _)) rfl

end

include hp in
theorem even_sphere {d : ℤ} (hd : 0 < d) (odd : Odd d)
    {w : H G} (sphere : SphereClass d w) (hE : OddVanishes E) : OddVanishes B := by
  have := hp.metrizable
  let C := cone p hp.isClosedMap
  have gen (b : B) : ∃ v : H (p ⁻¹' {b}), SphereClass d v ∧
      ∀ x hx, (cochainComplex.pullbackHom (hp.orbitMap b x hx)).onCohomology v = w := by
    obtain ⟨x,hx⟩ := hp.quotient.surjective b
    obtain ⟨v,h,e⟩ := sphere.lift _ (hp.orbit_iso b x hx)
    exact ⟨v,h,fun y hy => (hp.orbit_eq b y x hy hx v).trans e⟩
  choose u hu eu using gen
  let τ (b : B) : (C.S b).H := (ptPull (p ⁻¹' {b})).send (u b)
  have l (b) : CyclicGenerator (C.S b) (d+1) (τ b) := by
    obtain ⟨x,hx⟩ := hp.quotient.surjective b
    have : Nonempty (p ⁻¹' {b}) := ⟨⟨x,hx⟩⟩
    exact (hu b).line hd.ne'
  obtain ⟨z,hz,dz,vz⟩ := C.exists_rep (d+1) τ
    (fun _ hi b => (l b).z hi.ne)
    (hp.realizable (fun b => (hu b).homogeneous) eu)
  exact even_of_thom p hp.isClosedMap odd.add_one (by omega) z hz dz
    (fun b => (vz b).symm ▸ l b) hE

end AlmostFreeQuotient

end Thom

section Product

/-!
## Reduction to single spherical factors
-/

def OddVanishingDescends (G : Type) [TopologicalSpace G] [Group G] : Prop :=
  ∀ (E B : Type) [TopologicalSpace E] [MetrizableSpace E] [TopologicalSpace B]
    [MulAction G E] [ContinuousSMul G E] (p : E → B),
    AlmostFreeQuotient G p → OddVanishes E → OddVanishes B

variable {G H : Type} [TopologicalSpace G] [Group G] [TopologicalSpace H] [Group H]

theorem OddVanishingDescends.prod [CompactSpace G] (hG : OddVanishingDescends G)
    (hH : OddVanishingDescends H) : OddVanishingDescends (G × H) := by
  intro E B _ _ _ _ _ p hp hE
  obtain ⟨_, F, _, _, q, r, _, _, hq, hr, _⟩ := hp.factor
  have := hq.metrizable
  exact hH F B r hr (hG E F q hq hE)

theorem OddVanishingDescends.of_surjective (hH : OddVanishingDescends H) (f : H →ₜ* G)
    (hs : Function.Surjective f) (hf : Finite f.ker) : OddVanishingDescends G := by
  intro E B _ _ _ _ _ p hp hE
  obtain ⟨_, _, hp'⟩ := hp.pull f.toMonoidHom f.continuous hs (Set.finite_coe_iff.mp hf)
  exact hH E B p hp' hE

theorem topo {X : Type} [TopologicalSpace X] {d : ℕ} (hd : 0 < d)
    (h : Nonempty (X ≃ₜ sphereEucl d)) :
    MetrizableSpace X ∧ CompactSpace X ∧ PreconnectedSpace X := by
  have : PreconnectedSpace (sphereEucl d) :=
    Subtype.preconnectedSpace (isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast Nat.succ_lt_succ hd) _ _)
  obtain ⟨e⟩ := h
  exact ⟨e.isEmbedding.metrizableSpace, e.symm.compactSpace,
    e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous⟩

theorem oddVanishingDescends_of_sphericalCover
    (single : ∀ (d : ℕ), 0 < d → Odd d →
      ∀ (K : Type) [TopologicalSpace K] [Group K] [IsTopologicalGroup K]
        [MetrizableSpace K] [CompactSpace K] [PreconnectedSpace K],
        Nonempty (K ≃ₜ sphereEucl d) → OddVanishingDescends K)
    (hG : SphericalCover G) : OddVanishingDescends G := by
  obtain ⟨A, T, _, _, _, _, _, _, f, hs, hf, hA, hT⟩ := hG
  obtain ⟨_,_,_⟩ := topo (by decide) hA
  obtain ⟨_,_,_⟩ := topo (by decide) hT
  have a := single 3 (by decide) (by decide) A hA
  have t := single 1 (by decide) (by decide) T hT
  exact (a.prod (a.prod (a.prod t))).of_surjective f hs hf

end Product

public theorem even_aux
    {G E B : Type} [Group G] [TopologicalSpace G]
    [TopologicalSpace E] [MetrizableSpace E] [TopologicalSpace B]
    [MulAction G E] [ContinuousSMul G E]
    {p : E → B} (hp : AlmostFreeQuotient G p) (hG : SphericalCover G) (hE : OddVanishes E) :
    OddVanishes B := by
  refine oddVanishingDescends_of_sphericalCover ?_ hG E B p hp hE
  intro d hd odd K _ _ _ _ _ _ hK X Y _ _ _ _ _ q hq hX
  obtain ⟨w,hw,ne,top,z⟩ := sphere_cohom d hd K hK
  have sphere : SphereClass (d : ℤ) w :=
    ⟨hw, ne, top _, fun {a} ha =>
      ⟨_, (H.π_zero_connected (1 : K) a).symm.trans ha.eq⟩,
     fun {_} => z _⟩
  exact AlmostFreeQuotient.even_sphere (p := ⟨q,hq.quotient.continuous⟩) hq
    (by exact_mod_cast hd) (by exact_mod_cast odd) sphere hX

end Yamabe.Continuation.RationalCohomology.Orbit

end

end OAI
