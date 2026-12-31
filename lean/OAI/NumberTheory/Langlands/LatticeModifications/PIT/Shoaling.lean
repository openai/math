module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lease
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-! # Shoals from a marked sheet, and fitting a scaled stamp -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Topology

variable {I D ι : Type} {M : Machine I} {s : Station I}
    {p q : Sheet M.N D} {r : Roles I} {m : I → Marker}

section

variable (pad : 0 ≤ s.pad)
include pad

theorem Near.of_approaches {y : I → Qty} {x : Qty}
    (h : Approaches s.U s.F y x) : Near s y x := by
  refine ⟨h.supports,h.current,h.le,fun c ε hε => ?_⟩
  exact (tendsto_pi_nhds.mp h.tendsto c).eventually
    (ge_mem_nhds <| lt_of_le_of_lt (le_add_of_nonneg_right pad) (lt_add_of_pos_right _ hε))

theorem Clear.near {N : I → Ac.{0}} {p : Sheet N D} (h : Clear s p) :
    Near s p.tag.year p.tag.width :=
  Near.of_approaches pad h.approaches

theorem Clear.shoal (h : Clear s p) (a : s.Open p.box.use) :
    Shoal s p.tag.width p.box :=
  ⟨⟨_, h.near pad, h.term⟩, h.allowed, a.spare⟩

theorem Parcel.draftable (h : Parcel M s r p) (w : s.F.White p.tag.width) :
    Draftable s p.tag.width p.box :=
  ⟨h.toClear.shoal pad h.regular, w, h.regular.regular, h.bound⟩

theorem Marked.swarm (h : Marked s m p) (w : s.F.White p.tag.width) :
    Swarm s p.tag.width p.box := by
  obtain ⟨t,a⟩ := h.mass
  refine ⟨h.toClear.shoal pad h.regular,w,t,?_⟩
  filter_upwards [h.badge,a] with i b a
  refine ⟨fun _ => m i, fun j => ⟨b.1 j,b.2.1.1,b.2.2⟩,?_⟩
  rw [← Finset.sum_mul]
  exact a

theorem Lit.valuable [AddCommGroup D] {h : Heading D ι} (k : h.Valid s.F) (v : Lit s h p) :
    Valuable s h p :=
  ⟨v.1.choose_spec.swarm pad (k.bright v.2).1,v.2⟩

end

namespace Stamp

variable {a : Stamp M} {x : ℝ}

theorem Normal.scaled (v : a.Normal s) : a.Scaled s 1 :=
  ⟨⟨v.allowed,v.mark,v.spare,bounded_above v.factor⟩,v.factor⟩

theorem Scaled.hasMass (v : a.Scaled s x) : HasMass s a.mark a.batch x :=
  v.tends.congr' (.of_forall fun i => by simp [scale,batch,mul_comm])

variable [AddCommGroup D]

theorem Scaled.marked (v : a.Scaled s x) : Marked s a.mark (a.sheet D) where
  approaches := .const s.F.supports_zero
  allowed := a.use.symm ▸ v.allowed
  term := by
    refine .of_forall fun i j => ?_
    change deg (undeg (deg (a.text i))) = deg (a.text i) ∧
      (undeg (deg (a.text i))).width = 0
    rw [undeg_deg]
    exact ⟨rfl, Marker.width _⟩
  regular := by
    change s.Open a.batch.use
    rw [a.use]
    exact ⟨v.spare, v.mark.mono fun _ h => h.1.regular⟩
  badge := by
    filter_upwards [v.mark] with i h
    refine ⟨fun j => ?_, h⟩
    change (s.K i).Marked (undeg (deg (a.text i))) _
    rw [undeg_deg]
    exact Kit.marked_word ..
  mass := bounded_above v.hasMass

theorem Scaled.mul (v : a.Scaled s x)
    (b : Parcel M s r p) (f : a.Fits s p.box) :
    Marked s a.mark (a.sheet D * p) := by
  refine v.marked.mul b ?_ f
  change ∀ᶠ i in s.U.f, Disjoint (a.batch.use i) _
  rw [Stamp.use]
  exact (Station.Before.disjoint f).mono fun _ h => h.symm

end Stamp

/-- Two compatible unstamped pieces. -/
structure LoadPair (M : Machine I) (s : Station I) (p q : Sheet M.N D) : Prop where
  left : FreeParcel s p
  right : FreeParcel s q
  fresh : Fresh s.U p.box q.box

namespace LoadPair

variable [AddCommGroup D] (h : LoadPair M s p q) {a : Stamp M} {x : ℝ}
include h

theorem prod : FreeParcel s (p*q) :=
  h.left.mul h.right h.fresh

theorem fits (fp : a.Fits s p.box) (fq : a.Fits s q.box) :
    a.Fits s (p*q).box :=
  (Station.Before.union fp fq).mono (h.left.clean.use_mul h.right.clean)

theorem marked (v : a.Scaled s x) (fp : a.Fits s p.box) (fq : a.Fits s q.box) :
    Marked s a.mark (a.sheet D * p * q) := by
  refine (v.mul h.left fp).mul h.right ?_ fq
  have z : a.batch.Clean s.U := (v.marked (D := D)).clean
  have t := z.use_mul h.left.clean
  rw [Stamp.use] at t
  filter_upwards [t,h.fresh,Station.Before.disjoint fq] with i t p d
  exact (Finset.disjoint_union_left.mpr ⟨d.symm,p⟩).mono_left t

end LoadPair

@[simp] theorem tagLoad [AddCommGroup D] (a : Stamp M) (p q : Sheet M.N D) :
    (a.sheet D * p * q).tag = (p*q).tag :=
  congrArg (· + q.tag) (zero_add p.tag)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
