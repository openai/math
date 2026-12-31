module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Passage
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Using marked contexts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac Topology

variable {I D : Type} {M : Machine I} {s : Station I}
variable {m : I → Marker} {p q : Sheet M.N D}

namespace Station

variable {A B C : I → Tokens}

theorem Before.mono (h : s.Before B C) (e : ∀ᶠ i in s.U.f, A i ⊆ B i) :
    s.Before A C := by
  filter_upwards [h,e] with i b e using b.mono e (Finset.Subset.refl _)

theorem Before.union (a : s.Before A C) (b : s.Before B C) :
    s.Before (fun i => A i ∪ B i) C := by
  filter_upwards [a,b] with i a b using a.union_left b

theorem Before.disjoint (a : s.Before A B) :
    ∀ᶠ i in s.U.f, Disjoint (A i) (B i) := by
  filter_upwards [a] with i a using a.disjoint

theorem Open.union (a : s.Open A) (b : s.Open B) :
    s.Open (fun i => A i ∪ B i) where
  spare := a.spare.union b.spare
  regular := by
    filter_upwards [a.regular,b.regular] with i a b using a.union b

theorem Open.mono (h : s.Open B) (e : ∀ᶠ i in s.U.f, A i ⊆ B i) :
    s.Open A where
  spare := h.spare.mono e
  regular := by
    filter_upwards [h.regular,e] with i b e using b.mono e

theorem unit_pos (s : Station I) (m i) : 0 < s.unit m i :=
  Scale.unit_pos ..

end Station

variable {r : Roles I}

theorem Parcel.regular (a : Parcel M s r p) : s.Open p.box.use :=
  ⟨a.usage.spare.roleSpare, a.usage.regular⟩

theorem Parcel.free (a : Parcel M s r p) : FreeParcel s p where
  toClear := a.toClear
  usage := {a.usage with roles := .of_forall fun _ _ _ => Set.mem_univ _}
  bound := a.bound

def HasMass (s : Station I) (m : I → Marker) (b : Batch M.N) (x : ℝ) :=
  Tendsto (fun i => weight M b i * s.unit m i) s.U.f (𝓝 x)

theorem Marked.hasMass (a : Marked s m p) : ∃ x, HasMass s m p.box x :=
  ⟨_,tendsto_bounded a.mass (.of_forall fun i =>
      mul_nonneg (weight_nonneg ..) (s.unit_pos m i).le)⟩

theorem HasMass.mul {b : Batch M.N} {x} (h : HasMass s m b x)
    (a : Parcel M s r p) :
    HasMass s m (b.mul p.box) (x * rank M s.U p.box) := by
  apply (Tendsto.mul h a.tends).congr'
  exact .of_forall fun i => by dsimp; rw [weight_mul, mul_right_comm]

@[simp] theorem Stamp.use (v : Stamp M) : v.batch.use = v.text := Batch.use_word ..

theorem Stamp.Normal.hasMass {v : Stamp M} (a : v.Normal s) :
    HasMass s v.mark v.batch 1 := by
  apply a.factor.congr'
  exact .of_forall fun i => by simp [batch,mul_comm]

section
variable [AddCommGroup D]

theorem Marked.mul (a : Marked s m p) (b : Parcel M s r q)
    (d : Fresh s.U p.box q.box)
    (e : s.Before q.box.use (fun i => (m i).word)) :
    Marked s m (p*q) where
  toClear := a.toClear.mul b.toClear d
  regular := (a.regular.union b.regular).mono (a.clean.use_mul b.clean)
  badge := by
    rw [Sheet.mul_box]
    filter_upwards [a.badge, a.clean.cat b.clean d,e] with i h c e
    refine ⟨?_,h.2⟩
    rintro ⟨j,k⟩
    rw [(c j k).2.2]
    exact (h.1 j).union (e.mono (q.box.subset_use i k) (Finset.Subset.refl _))
  mass := by
    obtain ⟨_,h⟩ := a.hasMass
    exact bounded_above (h.mul b)

theorem Stamp.Normal.marked {v : Stamp M} (a : v.Normal s) :
    Marked s v.mark (v.sheet D) where
  approaches := .const (s.F.supports_zero)
  allowed := v.use.symm ▸ a.allowed
  term := by
    refine .of_forall fun i j => ?_
    change deg (undeg (deg (v.text i))) = deg (v.text i) ∧
      (undeg (deg (v.text i))).width = 0
    rw [undeg_deg]
    exact ⟨rfl, Marker.width _⟩
  regular := by
    change s.Open v.batch.use
    rw [v.use]
    exact ⟨a.spare, a.mark.mono fun _ h => h.1.regular⟩
  badge := by
    filter_upwards [a.mark] with i h
    refine ⟨fun j => ?_, h⟩
    change (s.K i).Marked (undeg (deg (v.text i))) _
    rw [undeg_deg]
    exact Kit.marked_word ..
  mass := bounded_above a.hasMass

end

namespace Context

variable {x : Context M D} {A B : I → Tokens}

theorem use_empty (x : Context M D) : x.Use s (fun _ => ∅) :=
  ⟨.of_forall fun _ => Finset.disjoint_empty_right _, .of_forall fun _ => Kit.empty_before _ _⟩

theorem Use.mono (a : x.Use s B) (e : ∀ᶠ i in s.U.f, A i ⊆ B i) :
    x.Use s A := by
  refine ⟨?_, a.2.mono e⟩
  filter_upwards [a.1,e] with i h e using h.mono_right e

theorem Use.union (a : x.Use s A) (b : x.Use s B) :
    x.Use s (fun i => A i ∪ B i) := by
  refine ⟨?_,a.2.union b.2⟩
  filter_upwards [a.1,b.1] with i h g using Finset.disjoint_union_right.mpr ⟨h,g⟩

theorem Use.mul {c d : Batch M.N} (a : x.Use s c.use) (b : x.Use s d.use)
    (hc : c.Clean s.U) (hd : d.Clean s.U) :
    x.Use s (c.mul d).use :=
  (a.union b).mono (hc.use_mul hd)

variable [AddCommGroup D]

@[simp] theorem tag (x : Context M D) : x.sheet.tag = x.pre.tag :=
  zero_add _

theorem OK.marked (a : x.OK s) : Marked s x.stamp.mark x.sheet := by
  refine a.stamp.marked.mul a.parcel ?_ a.before
  change ∀ᶠ i in s.U.f, Disjoint (x.stamp.batch.use i) _
  rw [Stamp.use]; exact a.before.disjoint.mono fun _ h => h.symm

theorem OK.hasMass (a : x.OK s) :
    HasMass s x.stamp.mark x.sheet.box (rank M s.U x.pre.box) := by
  rw [← one_mul (rank ..)]; exact a.stamp.hasMass.mul a.parcel

theorem OK.fresh {b : Batch M.N} (a : x.OK s) (u : x.Use s b.use) :
    Fresh s.U x.sheet.box b := by
  have z : x.stamp.batch.Clean s.U := (a.stamp.marked (D := D)).clean
  have t := z.use_mul a.parcel.clean
  rw [Stamp.use] at t
  filter_upwards [t,u.1,u.2.disjoint] with i t p h
  exact (Finset.disjoint_union_left.mpr ⟨h.symm,p⟩).mono_left t

theorem OK.marked_mul (a : x.OK s) (b : Parcel M s r p) (u : x.Use s p.box.use) :
    Marked s x.stamp.mark (x.sheet*p) :=
  a.marked.mul b (a.fresh u) u.2

theorem OK.lit {ι : Type} {h : Heading D ι} (a : x.OK s)
    (b : Parcel M s r p) (u : x.Use s p.box.use) (v : h.Live (x.sheet*p).tag) :
    Lit s h (x.sheet*p) :=
  ⟨⟨_,a.marked_mul b u⟩,v⟩

end Context

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
