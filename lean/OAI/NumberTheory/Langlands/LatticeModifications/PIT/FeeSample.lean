module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Load
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fog.Overlap
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Sampling signed marks

The point of sampling in this format is that we want uniform estimates
from unary estimates. For this we should have a nonempty space of samples
(fallback, outside of the relevant years); we should not assume
nonempty index type (e.g., of terms in a packet). And coding the
data all at once allows dependent constructions on sampled data.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac Topology

variable {I : Type} {J : I → Type} {M : Machine I} {i : I}
  {p : Lamps M} {s : Station I} {x : Qty} {B : Kite.Provider M}

theorem Minute.select {U : UFrame I} {X : I → Type} [∀ i, Nonempty (X i)]
    (sample : ∀ i, J i → X i)
    (probe : ∀ i, X i → ℝ)
    (h : ∀ a, Picks U sample a → Tendsto (fun i => probe i (a i)) U.f (𝓝 0)) :
    Minute U (fun i j => probe i (sample i j)) :=
  Low.select sample probe (fun a ha _ hd => (h a ha).eventually (ge_mem_nhds hd))
    (fun _ => inferInstance)

theorem stampGauge_pos (s : Station I) (m : I → Marker) (i) : 0 < s.unit m i :=
  Scale.unit_pos ..

abbrev stampGauge (s : Station I) (p : Lamps M) (m : I → Marker) : Fog I where
  U := s.U
  p i := (p i).film
  u := s.unit m
  pos := stampGauge_pos s m

structure FeeSample (M : Machine I) (i : I) where
  A : Tokens
  m : Marker
  r : Slip M i

instance : Nonempty (FeeSample M i) :=
  ⟨⟨default,default,⟨∅,∅,0⟩⟩⟩

namespace FeeSample

variable (z : FeeSample M i)

abbrev center (p : Lamps M) := (p i).eval (M.V i z.A)
abbrev origin (p : Lamps M) := (p i).eval (M.V i z.r.root)
abbrev arrow (p : Lamps M) : Mor (z.origin p) (z.center p) :=
  (p i).eye.map (z.r.map z.A)
abbrev charge (s : Station I) (p : Lamps M) (X : (p i).C) :=
  (p i).ν X / (s.s i).unit z.m

end FeeSample

structure FeePoll (s : Station I) (x : Qty) (z : ∀ i, FeeSample M i) : Prop where
  mark : Mark s x (fun i => (z i).A) (fun i => (z i).m)
  spare : RoleSpare s.U (fun i => (z i).A)
  auth : Auth s (fun i => (z i).A) (fun i => (z i).r)

variable {z : ∀ i, FeeSample M i}

theorem Roll.feePoll {A : ∀ i, J i → Tokens} {m : ∀ i, J i → Marker}
    {r : ∀ i, J i → Slip M i} (h : Roll s x A m)
    (hr : ∀ᶠ i in s.U.f, ∀ j, (r i j).Valid (A i j))
    (e : Picks s.U (fun i j => ⟨A i j, m i j, r i j⟩) z) :
    FeePoll s x z := by
  obtain ⟨mark,sp⟩ := h (fun i => (z i).A) (fun i => (z i).m) (by
    filter_upwards [e] with i ⟨j,he⟩
    rw [← he]
    exact ⟨j,rfl⟩)
  refine ⟨mark,sp,?_⟩
  filter_upwards [hr,e] with i hi ⟨j,he⟩
  rw [← he]
  exact hi j

namespace FeePoll

variable (h : FeePoll s x z)
include h

theorem root (g : s.Adjusted) :
    OrdMark s x (fun i => (z i).r.root) (fun i => (z i).m) :=
  (h.auth.root g h.mark h.spare).1

theorem fee (g : Anchor s p B) :
    Small s p (fun i => (z i).m) (fun i => ((z i).arrow p).ker.obj) ∧
    Small s p (fun i => (z i).m) (fun i => ((z i).arrow p).range.quot) :=
  h.mark.fee g h.spare h.auth

theorem overlap [Serre.Available.{0}] (g : Anchor s p B) :
    (stampGauge s p (fun i => (z i).m)).Overlap (fun i => (z i).arrow p) :=
  .mk (h.fee g).1 (h.fee g).2

end FeePoll

theorem Anchor.fees (g : Anchor s p B) : FeeActs s p := by
  intro J A m x roll r hr
  let sample (i) (j) : FeeSample M i := ⟨A i j, m i j, r i j⟩
  constructor
  · exact Minute.select sample (fun i z => z.charge s p (z.arrow p).ker.obj)
      fun z e => ((roll.feePoll hr e).fee g).1
  · exact Minute.select sample (fun i z => z.charge s p (z.arrow p).range.quot)
      fun z e => ((roll.feePoll hr e).fee g).2

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
