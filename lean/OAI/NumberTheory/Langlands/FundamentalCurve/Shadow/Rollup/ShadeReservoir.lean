module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup.Bin.BinRelay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Along
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionReturn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor

/-!
# Packing neutral wires

Use arithmetic returns to pack neutral wires. We isolate a
`Reservoir` condition for small-indexed ultrapowers: a returning
passage with bridges at prescribed objects. Then `Bin.of_relay`
applies with strict tensor structure mediated by bridges.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup
open scoped Ac Classical Topology
open ArithmeticIntersections Arith Cardinal Filter

/-- Small-indexed ultrapowers return specified objects. -/
@[expose] def Reservoir (R : Arith) : Prop :=
  ∀ {ι : Type} (U : UFrame ι) [U.CI], #ι ≤ 𝔠 →
    ∀ {J : Type} (X : J → R.Bundle), #J ≤ 𝔠 →
      ∃ p : Passage U (fun _ => R) R, ∀ j, Nonempty (Bridge p (fun _ => X j) (X j))

variable {R : Arith} {ι : Type} {U : UFrame ι}

/-- Criterion per ultrapower. -/
theorem reservoir_step (reg : R.Reg) {S T : Arith} {s : Map S T} {m : Map R S}
    {l : ALim U (fun _ => R) s}
    (d : Diagonal l.pass m) {θ} (F : ReturnFilter m θ)
    {J : Type} (X : J → R.Bundle) (h : #J < θ) :
    ∃ p : Passage U (fun _ => R) R, ∀ j, Nonempty (Bridge p (fun _ => X j) (X j)) := by
  have e : ∀ᶠ r in F.l, ∀ j, (r.backC (X j).obj).IsIso :=
    (eventually_cardinal_forall h).mpr (fun _ => F.isoC _)
  obtain ⟨r,hr⟩ := e.exists
  refine ⟨l.passAlong r.toMap r.strong reg, fun j => ?_⟩
  exact ⟨((d.bridge (X j)).along _ r.strong reg).via (hr j).iso⟩

theorem Reservoir.any (h : Reservoir R) : Nonempty (Passage UFrame.omega (fun _ => R) R) :=
  (h UFrame.omega (mk_nat.le.trans aleph0_lt_continuum.le) (fun _ : ℕ => R.unit)
    (mk_nat.le.trans aleph0_lt_continuum.le)).nonempty

variable [R.NeutralTensor]

private def relay (p : Passage U (fun _ => R) R) : Relay U.f R.N where
  Link X A := Bridge p (fun i => R.ofN (X i)) (R.ofN A)
  unit := p.unit
  pair := Bridge.tensor
  post := Bridge.mor
  aid' x := x.mor_aid
  seq x y z := x.mor_seq y z
  congr x y _ _ := x.mor_congr y
  tensor x y z w := x.mor_tMap y z w
  assoc x y z := x.mor_tAssoc y z
  braid x y := x.mor_tBraid y
  carry {r} X h :=
    let t : NSeq U (fun _ => R) := ⟨X, r, h.mono fun _ e => e.le⟩
    ⟨p.neutralAF t, ⟨p.bridge (NSeq.ui t)⟩,
      tendsto_nhds_unique (p.tendsto_len_neutral t)
        (tendsto_const_nhds.congr' (h.mono fun _ e => e.symm))⟩

theorem Reservoir.bin (h : Reservoir R) {V : Type} {P : Pool V} {L : V → R.N}
    (pos : ∀ v, 0 < len R.N (L v))
    (supply : ∀ t, 0 < t → ∃ v, len R.N (L v) = t)
    (I : Set P.I) (hi : #I ≤ 𝔠) :
    Nonempty (Bin L I) := by
  let U : UFrame (Finset I) := ⟨Ultrafilter.of atTop⟩
  let W := U.prod UFrame.omega
  have size : #(Finset I × ℕ) ≤ 𝔠 := by
    rw [mk_prod, lift_id, lift_id, mk_nat]
    have bound : #(Finset I) ≤ 𝔠 := by
      cases finite_or_infinite I
      · exact mk_le_aleph0.trans aleph0_lt_continuum.le
      · exact (mk_finset_of_infinite _).le.trans hi
    exact (mul_le_mul' bound
      aleph0_lt_continuum.le).trans_eq (mul_eq_self aleph0_lt_continuum.le)
  obtain ⟨p,hp⟩ := h W size (fun i : I => R.ofN (L (P.wire i))) hi
  refine Bin.of_relay (relay p) pos supply (fun s => s.1.map (Function.Embedding.subtype _))
    (fun j hj => ?_) (fun j hj => hp ⟨j,hj⟩)
  have e : ∀ᶠ s in U.f, (⟨j,hj⟩ : I) ∈ s :=
    Ultrafilter.of_le atTop (eventually_finset_mem_atTop _)
  filter_upwards [(U.prodFst _).tendsto.eventually e] with s hs
  exact Finset.mem_map.mpr ⟨_,hs,rfl⟩
