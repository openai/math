module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Threads
public import OAI.NumberTheory.Langlands.LatticeModifications.Ballet
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Thread.SpoolIso

/-! # The raw rehearsal on seeds -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open DG Filter

variable {I : Type}

namespace PIT
open Supply Rollout

variable {M : Machine I} {D : Type} [AddCommGroup D] (H : Hedge M) (eff : D → Prop)
variable {N : Type}

/-- Stamp, packet selection and raw test arrows indexing the detector rehearsal. -/
structure Frill (M : Machine I) (test : N → N → Type) where
  stamp : Batch M.N
  pkt : N → Batch M.N
  arrow {m n} (u : test m n) (i) : Mat (M.R i) (M.bench i).A (pkt m i) (pkt n i)

namespace Frill

variable {test : N → N → Type} (L : Frill M test)

abbrev box (x : Grain M.N) (n : N) : Batch M.N :=
  (L.stamp.mul x.box).mul (L.pkt n)

abbrev value (x) (n) := M.value (L.box x n)

variable (live : (H.grove.seeds eff).Obj → N → Prop)

structure Ready : Prop where
  bank : ∀ᶠ i in H.st.U.f, (M.bench i).S.Bank (H.region i)
  arrow {m n} (u : test m n) :
    ∀ᶠ i in H.st.U.f, Held M i (H.region i)ᶜ (L.arrow u i)
  sat (x a n) : live x n ↔ live (H.attach x.1 a, x.2) n
  bound (x n) : live x n → ∃ c, ∀ᶠ i in H.st.U.f, (M.bench i).rank (L.value x.1.1 n i) ≤ c

variable {H eff L live} (k : H.Open) (h : L.Ready H eff live)

abbrev wire (h : L.Ready H eff live) (x n) (l : live x n) : H.thread :=
  ⟨L.value x.1.1 n, h.bound x n l⟩

/-- Ambient values entering the choreography. -/
def ballet (k : H.Open) (h : L.Ready H eff live) : Ballet (k.carriage eff) test live where
  base := H.region
  w := wire h
  step x a n _ _ := Bench.Thread.iso _ _ fun i =>
    step M i (L.stamp i) (x.1.1.atom i) (a.1 i) (L.pkt n i)
  edge e n _ _ i := edge M i (L.stamp i) ((H.grove.shoot eff e).val i) (L.pkt n i)
  ray x _ _ u _ _ i := ray M i (L.stamp i) (x.1.1.atom i) (L.arrow u i)

variable [Tools]

attribute [local irreducible] edge ray step

theorem sound : (ballet k h).Sound where
  bank := (H.st.U.store_bank _ _).mpr h.bank
  sat := h.sat
  edge e := by
    choose t ht hs using fun i =>
      (M.bench i).s.exists_tiny ((H.grove.shoot eff e).val i).arr
    exact ⟨t, (H.st.U.store_tiny _ _).mpr (.of_forall ht),
      fun n _ _ => .of_forall fun i => (Tools.facts M i (L.stamp i)).support _ (L.pkt n i) (hs i)⟩
  ray x _ _ u _ _ :=
    (h.arrow u).mono fun i c => (Tools.facts M i (L.stamp i)).ray_support (x.1.1.atom i) _ c
  swap e a n _ _ _ _ := .of_forall fun i => by
    cases e with
    | horizontal e d =>
      exact swap_edge M i (L.stamp i) (a.1 i) (e.shoot.val i) (L.pkt n i)
    | vertical x _ =>
      exact swap_id M i (L.stamp i) (a.1 i) (x.1.atom i) (L.pkt n i)
  natural x a _ _ u _ _ _ _ :=
    (h.bank.and (h.arrow u)).mono fun i c =>
      swap_ray M i (L.stamp i) (a.1 i) (x.1.1.atom i) _ c.1 c.2
  push x _ _ f n _ _ _ := .of_forall fun i =>
    step_add M i (L.stamp i) (x.1.1.atom i) (L.pkt n i) (Bench.Thread.wire f i)
  out x a f hf := by
    let g i := (M.bench i).A.wl (x.1.1.aux i) (f i) ≫ₐ (M.bench i).F.map (tRUnit _).hom
    refine ⟨k.static eff (H.attach x.1 a) x.1 rfl g
      (hf.mono fun i c => (c.wl _).seq ((M.bench i).s.supports_passive _ _)) x.2, ?_⟩
    exact fun n _ _ => .of_forall fun i =>
      step_out M i (L.stamp i) (x.1.1.atom i) (L.pkt n i) (f i)
  enter x a f hf := by
    let g i := Column.add (M.bench i).A (f i) (x.1.1.aux i)
    refine ⟨k.static eff x.1 (H.attach x.1 a) rfl g
      (hf.mono fun i c => ((M.bench i).s.supports_passive _ _).seq (c.wl _)) x.2, ?_⟩
    exact fun n _ _ => .of_forall fun i =>
      step_in M i (L.stamp i) (x.1.1.atom i) (L.pkt n i) (f i)

end Frill
end PIT
end OAI.NumberTheory.Langlands.LatticeModifications
