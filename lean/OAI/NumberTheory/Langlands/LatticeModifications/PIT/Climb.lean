module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tariff.TariffFoot
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Peer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Roll
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Roll

/-!
Adding axes to marked words
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace Track

open Supply Tariff Cube Band Filter
open scoped Ac

variable {I : Type} {s : Station I}
    {m : I → Marker} {A T : I → Tokens} {x y : Qty} {n : ℕ}

/-- Base mark for adding from T. Like Site, without whiteness;
used for negative starting widths. -/
structure Steppe (s : Station I) (x : Qty) (T A : I → Tokens) (m : I → Marker) : Prop where
  width : Near s (fun i => (A i).width) x
  allowed : Allowed s.U s.K s.F A
  marked : ∀ᶠ i in s.U.f, (s.K i).Marked (A i) (m i) ∧ (m i).slots = s.F.slots
  gate : ∀ᶠ i in s.U.f, s.Gate (m i)
  use : s.Open A
  fits : Fits s A m T

theorem steppe (a : Site s x A m) (b : Fits s A m T) : Steppe s x T A m :=
  ⟨a.width,a.allowed,a.marked,a.gate,a.use,b⟩

theorem steppe_of_foot (a : Foot s x A m) (u : s.Open A) (b : Fits s A m T) :
    Steppe s x T A m :=
  ⟨a.width,a.allowed,a.badge.mono (fun _ h => ⟨h.1,h.2.1.1⟩),
    a.badge.mono (fun _ h => h.2.2),u,b⟩

/-- Addendum from T at y. -/
structure Plus (s : Station I) (T : I → Tokens) (y : Qty) (X : I → Tokens) : Prop extends
    Extra s y X where
  sub : ∀ᶠ i in s.U.f, X i ⊆ T i

namespace Steppe

variable {X : I → Tokens}

theorem fits_plus (a : Steppe s x T A m) (b : Plus s T y X) : Fits s A m X :=
  fits_right a.fits b.sub

theorem more (a : Steppe s x T A m) (k : s.Adjusted)
    (b : Plus s T y X) (w : s.F.White (x+y)) :
    Site s (x+y) (addenda A X) m := by
  have f := a.fits_plus b
  have u := a.use.union b.use
  exact ⟨⟨w,(a.width.plus_approach b.app).congr_width
    (f.disj.mono fun _ d => (Tokens.width_union d).symm),a.allowed.union b.allowed,
    (a.marked.and f.before).mono fun _ h => ⟨h.1.1.union h.2,h.1.2⟩,
    a.gate,k.trim _ u.spare⟩,u⟩

theorem shift (a : Steppe s x T A m)
    {Y Z : I → Tokens} {z} (b : Plus s T y X) (c : Plus s T z Z)
    (e : ∀ᶠ i in s.U.f, deg (X i) + deg (Y i) = deg (Z i)) :
    ∀ᶠ i in s.U.f, deg (addenda A X i) + deg (Y i) = deg (addenda A Z i) := by
  filter_upwards [e,(a.fits_plus b).disj,(a.fits_plus c).disj] with _ d p q
  unfold addenda
  rw [deg_union p,deg_union q,add_assoc,d]

end Steppe

local notation "Ø" => (fun _ : I => (∅ : Tokens))

theorem plus_empty : Plus s T 0 Ø :=
  ⟨⟨.empty,⟨Buffered.empty,.of_forall fun _ _ h => (Finset.notMem_empty _ h).elim⟩,
    (Approaches.const (fun _ _ => rfl)).congr (.of_forall fun _ => Tokens.width_empty.symm)⟩,
    .of_forall fun _ => Finset.empty_subset _⟩

theorem add_empty : addenda A Ø = A := funext fun _ => Finset.union_empty _

theorem Plus.restrict {X} (a : Plus s T y X) : Plus s X y X :=
  ⟨a.toExtra,.of_forall fun _ => le_rfl⟩

variable {Y : Fin n → I → Tokens}

def patches (s : Station I) (Y : Fin n → I → Tokens) :=
  ∀ {v z : Vtx n} (e : Edge v z),
    ∀ᶠ i in s.U.f, deg (fill Y v i) + deg (Y e.step.choose i) = deg (fill Y z i)

theorem patches_of (h : ∀ᶠ i in s.U.f, Pairwise fun a b => Disjoint (Y a i) (Y b i)) :
    patches s Y := by
  intro v z e
  filter_upwards [h] with i d
  rw [← Payroll.patch_fill Y e]
  refine (deg_union ?_).symm
  refine Finset.disjoint_left.mpr ?_
  intro _ m
  obtain ⟨j,p,x⟩ := Finset.mem_biUnion.mp m
  refine Finset.disjoint_left.mp (d ?_) x
  rintro rfl
  exact Bool.false_ne_true (e.step.choose_spec.src.symm.trans (Finset.mem_filter.mp p).2)

theorem level_low : level (⊥ : Vtx n) = 0 := by
  simp [level]

theorem fill_low : fill Y ⊥ = Ø := by
  funext; simp [fill]

theorem quiet_fill (h : Quiet s Y) (v) : ∀ᶠ i in s.U.f, (fill Y v i).Plain := by
  filter_upwards [eventually_all.mpr h] with i p
  intro t m
  obtain ⟨j,_,n⟩ := Finset.mem_biUnion.mp m
  exact p j _ n

end Track

namespace Schedule.SetUp

open Track Supply Tariff Band Cube Filter
variable {I D : Type} {s : Station I} {M : Machine I} {n : ℕ}
    {Y : Fin n → I → Tokens} {E : Battery M} {z : Entry I D}
    (h : Schedule.SetUp s z Y E)
include h

theorem slices (j) :
    Usage s.U s.K s.F (openLane I) (Y j) :=
  h.usage.mono (.of_forall fun _ _ m =>
    Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,m⟩)

private theorem plus {A : I → Tokens} {x}
    (e : Approaches s.U s.F (fun i => (A i).width) x)
    (b : ∀ᶠ i in s.U.f, A i ⊆ full Y i) : Plus s (full Y) x A :=
  let u := h.usage.mono b
  ⟨⟨u.toAllowed,⟨u.spare.roleSpare,u.regular⟩,e⟩,b⟩

theorem slice (j) : Plus s (full Y) z.width (Y j) :=
  h.plus (h.approaches.congr ((h.pay j).mono fun _ => Eq.symm))
    (.of_forall fun _ _ m => Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,m⟩)

theorem vertex (v) :
    Plus s (full Y) (level v • z.width) (fill Y v) := by
  apply Payroll.chain (P := fun v => Plus s (full Y) (level v • z.width) (fill Y v))
  · rw [fill_low,level_low,zero_smul]
    exact plus_empty
  · intro a b e ih
    have g := h.slice e.step.choose
    rw [e.level,add_smul,one_smul]
    refine h.plus ((ih.app.add g.app).congr ?_) ?_
    · filter_upwards [patches_of h.disj e] with i k
      have d := (deg_cat k).disj
      rw [← Tokens.width_union d,(deg_cat k).eq]
    · filter_upwards [ih.sub,g.sub] with i k l
      rw [← Payroll.patch_fill Y e]
      exact Finset.union_subset k l

omit h in
theorem tail_fill (v) : fill (gains Y) v = fill Y (Fin.tail v) := by
  funext i
  ext t
  simp only [fill,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,p,q⟩
    cases j using Fin.cases
    · simp [gains] at q
    · rename_i j
      exact ⟨j,p,by simpa [gains] using q⟩
  · rintro ⟨j,p,q⟩
    exact ⟨j.succ,p,by simpa [gains]⟩

theorem gain_vertex (v) :
    Plus s (full Y) (steps v • z.width) (fill (gains Y) v) := by
  rw [tail_fill]; exact h.vertex _

theorem gain_patches : patches s (gains Y) := by
  apply patches_of
  filter_upwards [h.disj] with i d
  intro a b e
  cases a using Fin.cases <;> cases b using Fin.cases <;> simp [gains]
  exact d (fun k => e (congrArg _ k))

end Schedule.SetUp

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
