module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Glide
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Windlass
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Padded sacks

As for `Sack.Valid`, but the current width need only be near the nominal
one. Also API for width-annotated payloads (`Freight`). To tow, require
the *total* current width near the total nominal width, for example if one
part is near and one approaches.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Topology

variable {I : Type} {M : Machine I} (s : Station I)

namespace Sack

variable (a : Sack M)

/-- `Valid` for near widths. -/
structure Sailed (x : Qty) (c : ℝ) : Prop where
  near : Near s a.year x
  allowed : Allowed s.U s.K s.F a.box.use
  spare : RoleSpare s.U a.box.use
  term : ∀ᶠ i in s.U.f, ∀ j,
    let t := (a.box i).term j
    deg (word t) = t.g ∧ (word t).width = a.year i ∧
    (s.K i).Marked (word t) (a.mark i j) ∧
    (a.mark i j).slots = s.F.slots ∧ s.Gate (a.mark i j)
  converges : Tendsto (a.mass s) s.U.f (𝓝 c)

/-- Unmarked payload with actual width. -/
structure Freight (w : I → Qty) (d : Batch M.N) : Prop where
  allowed : Allowed s.U s.K s.F d.use
  spare : RoleSpare s.U d.use
  term : ∀ᶠ i in s.U.f, ∀ j,
    let t := (d i).term j
    deg (word t) = t.g ∧ (word t).width = w i
  bound : ∃ b, ∀ᶠ i in s.U.f, weight M d i ≤ b

@[instance_reducible]
def wr (w : I → Qty) (d : Batch M.N) : Sack M where
  box := a.box.mul d
  year := a.year + w
  mark i j := a.mark i j.1

@[instance_reducible]
def uniform (b : Batch M.N) (y : I → Qty) (m : I → Marker) : Sack M where
  box := b
  year := y
  mark i _ := m i

theorem mass_wr (w) (d : Batch M.N) (i) :
    (a.wr w d).mass s i = a.mass s i * weight M d i := by
  unfold mass weight
  open scoped Ac in
  change (∑ j : (a.box i).idx × (d i).idx, (M.bench i).rank
    (((a.box i).term j.1).aux ⊗ₒ ((d i).term j.2).aux) * (s.s i).unit (a.mark i j.1)) = _
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Bench.rank_tensor,mul_right_comm]

variable {s a} {x : Qty} {c : ℝ} {Y : I → Tokens}
  {m : I → Marker} {d : Batch M.N} {w : I → Qty}

theorem Valid.sailed (h : a.Valid s x c) (p : 0 ≤ s.pad) : a.Sailed s x c :=
  ⟨.from_approach h.approaches p,h.allowed,h.spare,h.term,h.converges⟩

theorem Sailed.valid (h : a.Sailed s x c) (e : Approaches s.U s.F a.year x) :
    a.Valid s x c :=
  ⟨e,h.allowed,h.spare,h.term,h.converges⟩

theorem Sailed.clean (h : a.Sailed s x c) :
    a.box.Clean s.U := h.term.mono fun _ g j => (g j).1

theorem Freight.clean (h : Freight s w d) : d.Clean s.U :=
  h.term.mono fun _ g j => (g j).1

theorem Freight.tends (h : Freight s w d) :
    Tendsto (weight M d) s.U.f (𝓝 (rank M s.U d)) :=
  tendsto_bounded h.bound (Eventually.of_forall (weight_nonneg M d))

theorem Load.freight (h : Load s Y x d)
    (t : Allowed s.U s.K s.F Y) (sp : RoleSpare s.U Y) :
    ∃ w, Approaches s.U s.F w x ∧ Freight s w d := by
  obtain ⟨w,k,l⟩ := h.width
  exact ⟨w,k,t.mono h.reserve,sp.mono h.reserve,l,h.bound⟩

theorem Sailed.swarm (h : a.Sailed s x c) (hx : s.F.White x) : Swarm s x a.box where
  width := ⟨_,h.near,h.term.mono fun _ g j => ⟨(g j).1,(g j).2.1⟩⟩
  allowed := h.allowed
  spare := h.spare
  white := hx
  markers := by
    obtain ⟨b,t⟩ := bounded_above h.converges
    exact ⟨b,(h.term.and t).mono fun i g =>
      ⟨a.mark i,(fun j => (g.1 j).2.2),g.2⟩⟩

theorem Mono.mass (h : a.Mono s m) :
    a.mass s =ᶠ[s.U.f] (fun i => weight M a.box i * s.unit m i) := by
  unfold Sack.mass weight
  filter_upwards [h] with i e
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [e j]; rfl

theorem Sailed.moment (h : a.Sailed s x c) (hm : a.Mono s m)
    (ok : ∀ᶠ i in s.U.f, (m i).slots = s.F.slots ∧ s.Gate (m i)) :
    Moment s a.box x a.year m c where
  near := h.near
  deck := by
    filter_upwards [h.term,hm,ok] with i t e o
    exact ⟨fun j => ⟨(t j).1,e j ▸ (t j).2.2.1,(t j).2.1⟩,o⟩
  allowed := h.allowed
  spare := h.spare
  mass := h.converges.congr' hm.mass

theorem sails_moment (hm : a.Mono s m) (h : Moment s a.box x a.year m c) :
    a.Sailed s x c where
  near := h.near
  allowed := h.allowed
  spare := h.spare
  term := by
    filter_upwards [hm,h.deck] with i e ⟨t,o⟩ j
    exact ⟨(t j).1,(t j).2.2,by rw [e j]; exact ⟨(t j).2.1,o⟩⟩
  converges := h.mass.congr' hm.mass.symm

theorem uniform_mono : (uniform d w m).Mono s m :=
  Eventually.of_forall fun _ _ => rfl

theorem Mono.wr (h : a.Mono s m) (w d) : (a.wr w d).Mono s m :=
  Eventually.mono h fun _ g j => g j.1

theorem Fit.mono {X} (h : a.Fit s Y) (e : ∀ᶠ i in s.U.f, X i ⊆ Y i) : a.Fit s X := by
  filter_upwards [h,e] with i t k
  exact ⟨t.1.mono_right k,fun j => (t.2 j).mono k (Finset.Subset.refl _)⟩

theorem Fit.fresh (h : a.Fit s d.use) : Fresh s.U a.box d :=
  Eventually.mono h fun _ g => g.1

theorem Sailed.wr (h : a.Sailed s x c) (g : Freight s w d) (k : a.Fit s d.use)
    {y} (n : Near s (a.year + w) y) :
    (a.wr w d).Sailed s y (c * rank M s.U d) where
  near := n
  allowed := (h.allowed.union g.allowed).mono (h.clean.use_mul g.clean)
  spare := (h.spare.union g.spare).mono (h.clean.use_mul g.clean)
  term := by
    filter_upwards [h.term,g.term,k,h.clean.cat g.clean k.fresh] with i p q v t
    rintro ⟨j,k⟩
    obtain ⟨deg,disj,we⟩ := t j k
    exact ⟨deg, we.symm ▸ by rw [Tokens.width_union disj,(p j).2.1,(q k).2]; rfl,
      we.symm ▸ (p j).2.2.1.union ((v.2 j).mono (d.subset_use ..) (Finset.Subset.refl _)),
      (p j).2.2.2⟩
  converges := by
    rw [funext (mass_wr s a w d)]
    exact h.converges.mul g.tends

end Sack

variable {s}
variable {a : Batch M.N} {x : Qty}

theorem Moment.sailed {y m c} (h : Moment s a x y m c) :
    (Sack.uniform a y m).Sailed s x c := Sack.sails_moment Sack.uniform_mono h

theorem Moment.swarm {y m c} (h : Moment s a x y m c) (hx : s.F.White x) :
    Swarm s x a := h.sailed.swarm hx

theorem Moment.wr {y m c} (h : Moment s a x y m c) {w d}
    (g : Sack.Freight s w d) (k : (Sack.uniform a y m).Fit s d.use)
    {z} (n : Near s (y + w) z) :
    Moment s (a.mul d) z (y + w) m (c * rank M s.U d) :=
  (h.sailed.wr g k n).moment (Sack.uniform_mono.wr ..) (h.deck.mono fun _ e => e.2)

theorem Draftable.freight (h : Draftable s x a) :
    ∃ w, Near s w x ∧ Sack.Freight s w a := by
  obtain ⟨w,n,t⟩ := h.width
  exact ⟨w,n,h.allowed,h.spare,t,h.bound⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
