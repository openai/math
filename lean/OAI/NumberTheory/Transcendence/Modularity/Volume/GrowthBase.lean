module

public import OAI.NumberTheory.Transcendence.Modularity.Volume.GrowthSlots
public import OAI.NumberTheory.Transcendence.Modularity.Volume.Height

/-! # Base systems

Base family and its determinant bound: lift the fixed-level
Fourier minor of Volume.Height into the Galois tester.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Volume.Growth

open Nat (Primes)
open Arith Arith.Local

def weights (x : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range (D x + 1) ×ˢ Finset.range (D x + 1)

theorem weights_bound {x a b} (h : (a,b) ∈ weights x) : a ≤ D x ∧ b ≤ D x := by
  simpa only [weights, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] using h

variable {p : Primes}

abbrev Base (ρ : Res p) (P : Panel) (x : ℕ) := ↥(P.systems ρ (weights x))

def repr (ρ : Res p) (e : Entry) : GR GQ (OBar p) :=
  Classical.epsilon (e.Attached ρ)

variable {ρ : Res p} {P : Panel} {x : ℕ}

theorem repr_ok [Weighted] (hρ : ρ.Good) {e : Entry} (he : e.Residual ρ) :
    e.Attached ρ (repr ρ e) :=
  Classical.epsilon_spec (he.exists_attached hρ)

abbrev base (i : Base ρ P x) := repr ρ i.val

theorem sample_base [Weighted] (hρ : ρ.Good) (i : Base ρ P x) :
    Sample ρ P x ∅ i.val (base i) where
  residual := i.property.2.1
  attach := repr_ok hρ i.property.2.1
  m_le := (weights_bound i.property.1).1
  i_le := (weights_bound i.property.1).2
  hits q _ := i.property.2.2 q
  dia _ h := (Finset.notMem_empty _ h).elim
  sign _ h := (Finset.notMem_empty _ h).elim


theorem val_dvd {z : OBar p} {n : ℕ} (h : 1 ≤ ‖z‖ * (p.val : ℝ)^n) :
    z ∣ (p.val : OBar p)^n := by
  rwa [dvd_iff_norm_le, norm_pow, norm_p_integers, inv_pow, ← one_div,
    div_le_iff₀ (by have := p.2.pos; positivity)]

variable (O : Type) [CommRing O] [Algebra O (OBar p)]

private theorem lift_coeff {I : Type} (e : I → Entry)
    {r : I → GR GQ (OBar p)} (hr : ∀ i, (e i).Attached ρ (r i))
    {L : ℕ} (hp : p.val ∣ L) (he : ∀ i, (e i).f.level ∣ L)
    {n : ℕ} (hn : n.Coprime L) :
    ∃ t : tester O r, ∀ i, (tester.eval O r i t : Qpbar p) =
      (ιp p).symm ((e i).a n) := by
  let f : tester O r →+* (I → ℂ) :=
    RingHom.pi fun i => (oToC p).comp (tester.eval O r i).toRingHom
  have ha : (fun i => (e i).a n) ∈ f.range := by
    refine Entry.a_mem e _ n (fun q hq => ?_)
    have hq' := (q.2.coprime_iff_not_dvd).mp (hn.of_dvd_left hq)
    have hne : q ≠ p := by rintro rfl; exact hq' hp
    have hg (i) : (e i).Good q := fun h => hq' (h.trans (he i))
    exact ⟨⟨tester.tr _ r (FrobQ q), funext fun i => (hr i).trace_frob hne (hg i)⟩,
      ⟨tester.det _ r (FrobQ q), funext fun i => (hr i).det_frob hne (hg i)⟩⟩
  obtain ⟨t,ht⟩ := ha
  exact ⟨t, fun i => ((ιp p).eq_symm_apply).mpr (congrFun ht i)⟩

/-- Low-cost evaluation determinant on the base systems. -/
def Cheap (ρ : Res p) (P : Panel) (h x : ℕ)
    [Fintype (Base ρ P x)] [DecidableEq (Base ρ P x)] : Prop :=
  let r : Base ρ P x → GR GQ (OBar p) := base
  ∃ y : Base ρ P x → tester O r,
    (Matrix.of fun i j => tester.eval O r i (y j)).det ∣
      (p.val : OBar p)^(h * D x ^ 3 * N x)

theorem cheap [Height] [Weighted] [Packets] (hρ : ρ.Good) (ht : P.Tame p) :
    ∃ h, ∀ x [Fintype (Base ρ P x)] [DecidableEq (Base ρ P x)],
      0 < x → Cheap O ρ P h x := by
  obtain ⟨N₀,hN₀,hN⟩ := ht.level_bound
  let L := p.val * N₀
  have : NeZero L := ⟨mul_ne_zero p.2.ne_zero hN₀.ne'⟩
  obtain ⟨h,hh⟩ := Height.det p L
  refine ⟨h, fun x _ _ hx => ?_⟩
  have he (i : Base ρ P x) : i.val ∈ Entry.box (D x) L :=
    ⟨(sample_base hρ i).m_le, (sample_base hρ i).i_le,
      (hN i.val i.property.2.2).trans (dvd_mul_left ..)⟩
  obtain ⟨n,hn,hd⟩ := hh x (D x) hx rfl _ Subtype.val_injective he
  choose y hy using fun j => lift_coeff O _ (fun i => (sample_base hρ i).attach)
    (dvd_mul_right ..) (fun i => (he i).2.2) (hn j).2
  let M := Matrix.of fun i j => tester.eval O base i (y j)
  refine ⟨y, val_dvd (z := M.det) ?_⟩
  let f : OBar p →+* Qpbar p := (integers (Qpbar p)).subtype
  have e : f.mapMatrix M =
      Matrix.of (fun i j => (ιp p).symm (i.val.a (n j))) :=
    Matrix.ext (fun i j => hy j i)
  rwa [show ‖M.det‖ = ‖f M.det‖ from rfl, f.map_det, e, N, ← mul_assoc]

end OAI.NumberTheory.Transcendence.Modularity.Volume.Growth
