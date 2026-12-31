module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Retention.RetentionSelect
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStageExist

/-! Retention: counting retained roots -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Retention
open Bulb Wall AG Space _root_.CategoryTheory Filter Topology
open scoped Ultra

variable {G : Ground} {F : FieldOver G} {ι : Type} {d : ℕ}
    {D : Raw G ι (Fin d)} {P : Relay D} {α : Type} {U : UFrame α}


open Polynomial

variable (T : TwoStage F U) {L : Width F ι d} {r : α → ℝ} {v : α → Val F ι d}

lemma read_zero (h : P.Works) : read P P.χ = 0 := h.root

lemma yield_eq {k : Type} [Field k] [Algebra G.k k] (w : Base G ι (Fin d) →ₐ[G.k] k)
    (hw : ∀ j, w (MvPolynomial.X j) = 0) :
    P.cost = (P.F.map w.toRingHom).rootMultiplicity 0 := by
  let z := MvPolynomial.aeval (R:=G.k) (σ:=Bulb.I ι (Fin d)) (fun _ => (0 : G.k))
  have eq : (Algebra.ofId G.k k).comp z = w := by ext; simp [hw,z]
  rw [Relay.cost, eq_rootMultiplicity_map (algebraMap G.k k).injective, map_zero,
    Polynomial.map_map, ← eq]
  rfl

lemma factor {S : Type} [CommRing S] (h : P.Works) (w : Base G ι (Fin d) →+* S)
    (hw : w (MvPolynomial.X none) = 0) :
    P.χ.map w = P.F.map w * P.Fc.map w := by
  have hd := Polynomial.map_dvd w h.congr
  rwa [Polynomial.map_sub,Polynomial.map_mul,map_C,hw,C_0,zero_dvd_iff,sub_eq_zero] at hd

structure Pack (P : Relay D) (L : Width F ι d) (r : ℝ) (n : ℕ) where
  v : Val F ι d
  fit : L.Fit r v
  x : Fin n → (D.R ⟶ F.ring)
  closes (j) : D.Closes (x j).hom
  base (j) : (x j).hom.comp P.base = v
  pass (j) : Pass P (x j)
  inj : Function.Injective (fun j => x j P.h)

include T in
lemma count [Finite ι] (h : P.Works) (lim : Tendsto r U.f (𝓝[>] 0))
    {n : ℕ} (b : ∀ i, Pack P L (r i) n) : n ≤ P.cost := by
  let w := Width.stack U (fun i => (b i).v)
  let z := T.reduce.comp w
  let d₀ := T.reduce.toRingHom
  let e := T.residue.toRingHom
  let x j i := (b i).x j
  let y j : D.R →ₐ[G.k] F.V U := (fling U (x j)).hom
  have fit : ∀ᶠ i in U.f, L.Fit (r i) (b i).v := .of_forall fun i => (b i).fit
  have base j : (y j).comp P.base = w := AlgHom.ext fun a =>
    U.cls_eq.mpr (.of_forall fun i => DFunLike.congr_fun ((b i).base j) a)
  have base' j : (fall T (x j)).hom.comp P.base = z := congrArg T.reduce.comp (base j)
  have fac : (P.χ.map w.toRingHom).map d₀ =
      P.F.map z.toRingHom * P.Fc.map z.toRingHom := by
    rw [Polynomial.map_map]
    exact factor h _ (Width.coarse T lim fit).1
  have yield : P.cost = ((P.F.map z.toRingHom).map e).rootMultiplicity 0 := by
    rw [Polynomial.map_map]
    exact yield_eq (T.residue.comp z) (Width.fine T fit)
  rw [yield]
  refine selected_bound d₀ e fac ((h.F_monic.map _).map _).ne_zero
    (fun j => y j P.h) ?_ ?_ ?_ ?_
  · intro j k h
    have : ∀ᶠ i in U.f, x j i P.h = x k i P.h := U.cls_eq.mp h
    obtain ⟨i,hi⟩ := this.exists
    exact (b i).inj hi
  · intro j
    rw [IsRoot.def, ← base j, ← read_eq, read_zero h, map_zero]
  · intro j
    have good : ∀ᶠ i in U.f, Ready P L (r i) (x j i) :=
      fit.mono fun i hi => ⟨(b i).closes j, ((b i).base j).symm ▸ hi⟩
    rw [IsRoot.def,← base' j]
    change (P.Fc.map _).eval ((fall T (x j)).hom P.h) ≠ 0
    rw [← read_eq]
    exact (select T h lim good).2 (.of_forall fun i => (b i).pass j)
  · exact fun j => finer T (.of_forall fun i => (b i).closes j) _ h.center

lemma paid [Finite ι] (L : Width F ι d) (h : P.Works) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ¬ Nonempty (Pack P L r (P.cost+1)) := by
  by_contra! bad
  obtain ⟨r,hr,b⟩ := exists_seq_forall_of_frequently bad
  let U : UFrame ℕ := ⟨Ultrafilter.of atTop⟩
  obtain ⟨T⟩ := TwoStage.nonempty F U
  exact Nat.not_succ_le_self _ (count T h (hr.mono_left (Ultrafilter.of_le _))
    (fun i => Classical.choice (b i)))

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Retention
