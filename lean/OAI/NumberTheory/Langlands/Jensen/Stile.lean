module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Langlands.Jensen.MarkOn
public import OAI.NumberTheory.Langlands.Rack.NatTransfer
import OAI.NumberTheory.Langlands.MarkLimits
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.Rack.Maximal
import OAI.NumberTheory.Langlands.BLine.BoxBasic

/-! # Local saturation of a presheaf of Jensen generators

A maximality argument for local closure + MarkOn closure simultaneously.
Analogous to maximal racks, but simultaneously over open domains, so eg
one can freely mix gluing and compact-uniform limits. -/

public section

namespace OAI.NumberTheory.Langlands.Jensen
open BLine Rack Set

universe u v

variable {K : Type v} [NontriviallyNormedField K] [IsUltrametricDist K]
    {C : Ac.{u}} [Tensor C] [Rows C] {S : LMS C} {A : Row C}
    {g : Set (BLine K) → Gens S K} {D : Set (BLine K)}

structure Stile (D : Set (BLine K)) (g : Set (BLine K) → Gens S K) : Prop where
  anti {U V} : IsOpen U → U ⊆ D → IsOpen V → V ⊆ U → g U ≤ g V
  onOpen {U} : IsOpen U → U ⊆ D → On S U (g U)

namespace Stile

structure Closed (D : Set (BLine K)) (g : Set (BLine K) → Gens S K) : Prop
    extends Stile D g where
  localMem {U} : IsOpen U → U ⊆ D → ∀ {A} {x : K → S A},
    (∀ p ∈ U, ∃ V : Set (BLine K), p ∈ V ∧ IsOpen V ∧ V ⊆ U ∧ MarkOn S V (g V) x) →
      x ∈ g U A

private theorem extend_maximal (hg : Stile D g) :
    ∃ m, g ≤ m ∧ Maximal (Stile D) m := by
  refine zorn_le_nonempty₀ {m | Stile D m} ?_ g hg
  intro c hc hd y hy
  change ∀ m ∈ c, Stile D m at hc
  let q (W : Set (BLine K)) := (fun m => m W) '' c
  refine ⟨fun W A => {x | ∃ r ∈ q W, x ∈ r A}, ⟨?_, ?_⟩, ?_⟩
  · rintro W V o s o' s' _ _ ⟨_,⟨m,hm,rfl⟩,hx⟩
    exact ⟨_,⟨m,hm,rfl⟩,(hc m hm).anti o s o' s' _ hx⟩
  · intro W o s
    constructor
    · rintro _ _ ⟨_,⟨m,hm,rfl⟩,hx⟩
      exact ((hc m hm).onOpen o s).reg hx
    · rintro _ _ ⟨_,⟨m,hm,rfl⟩,hx⟩
      exact ((hc m hm).onOpen o s).rank hx
    · intro p hp _ _ hx
      have d : DirectedOn (· ≤ ·) (q W) := by
        rintro _ ⟨_,h,rfl⟩ _ ⟨_,k,rfl⟩
        obtain ⟨m,a,b,t⟩ := hd.directedOn _ h _ k
        exact ⟨_,⟨m,a,rfl⟩,b W,t W⟩
      obtain ⟨_,⟨m,hm,rfl⟩,hx⟩ := Word.of_directed (c := q W) ⟨_,y,hy,rfl⟩ d hx
      exact ((hc m hm).onOpen o s).test hp hx
  · exact fun m hm _ _ _ hx => ⟨_,⟨m,hm,rfl⟩,hx⟩

theorem extend [IsAlgClosed K] [CompleteSpace K] (hg : Stile D g) :
    ∃ m, g ≤ m ∧ Closed D m := by
  classical
  obtain ⟨m,le,h,max⟩ := extend_maximal hg
  refine ⟨m,le,h, ?_⟩
  intro U o s A x hx
  have v (p : BLine K) :
      ∃ V, p ∈ V ∧ IsOpen V ∧ (p ∈ U → V ⊆ U ∧ MarkOn S V (m V) x) := by
    by_cases hp : p ∈ U
    · obtain ⟨V,hv,ov,k⟩ := hx p hp
      exact ⟨_,hv,ov,fun _ => k⟩
    · exact ⟨_, mem_univ _, isOpen_univ, fun k => (hp k).elim⟩
  choose V mem op loc using v
  -- enlarge all rosters by gluing over this cover
  let n (W) : Gens S K := fun _ => {y | IsOpen W → W ⊆ D →
    ∀ p ∈ W, MarkOn S (W ∩ V p) (m (W ∩ V p)) y}
  have mn : m ≤ n := by
    intro W _ _ k a b p _
    exact (h.onOpen (a.inter (op p)) (inter_subset_left.trans b)).markOn
      (h.anti a b (a.inter (op p)) inter_subset_left _ k)
  have hn : Stile D n := by
    constructor
    · intro W Z a b c sub _ _ k _ _ p hp
      have i : Z ∩ V p ⊆ W ∩ V p := inter_subset_inter_left _ sub
      exact ((k a b p (sub hp)).mono i).of_le
        (h.anti (a.inter (op p)) (inter_subset_left.trans b) (c.inter (op p)) i)
    · intro W a b
      refine On.of_cover fun p hp => ⟨W ∩ V p, ⟨hp,mem p⟩,?_⟩
      exact (h.onOpen (a.inter (op p)) (inter_subset_left.trans b)).of_markOn
        (a.inter (op p)) (fun k => k a b p hp)
  apply max hn mn U A
  intro _ _ p hp
  rw [inter_eq_self_of_subset_right (loc p hp).1]
  exact (loc p hp).2


variable {U : Set (BLine K)} {x : K → S A}

/-- Thus any MarkOn rules become generator rules. -/
lemma Closed.mem_iff (h : Closed D g) (o : IsOpen U) (s : U ⊆ D) :
    x ∈ g U A ↔ MarkOn S U (g U) x :=
  ⟨(h.onOpen o s).markOn,fun m => h.localMem o s fun _ hp => ⟨_,hp,o,rfl.subset,m⟩⟩

lemma Closed.uniform [IsAlgClosed K] [NatTransferWorks.{u,v}]
    (h : Closed D g) (o : IsOpen U) (s : U ⊆ D)
    (a : ∀ b : Box K, b.set ⊆ U → ∀ ε : ℝ, 0 < ε →
      ∃ y ∈ g (interior b.set) A, ∀ z, pt z ∈ interior b.set → dist (x z) (y z) ≤ ε) :
    x ∈ g U A := by
  apply h.localMem o s
  intro p hp
  obtain ⟨b,m,t⟩ := exists_box (o.mem_nhds hp)
  have sub := interior_subset.trans t
  refine ⟨_,m,isOpen_interior,sub, MarkOn.of_approx isOpen_interior ?_⟩
  intro c hc ε hε
  obtain ⟨_,k,e⟩ := a b t ε hε
  exact ⟨_,((h.mem_iff isOpen_interior (sub.trans s)).mp k).mono hc,fun z m => e z (hc m)⟩

end Stile
end OAI.NumberTheory.Langlands.Jensen
