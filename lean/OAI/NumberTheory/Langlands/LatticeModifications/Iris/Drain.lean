module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Aura
import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Sweep
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Star
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Heard.Reverb
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.ReadAlong
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.StoryProof
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Cord.Thrifty.Thrift
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.BobbinUse

/-!
# Draining funded sweeps
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open Filter Pane

private lemma aggregate {Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ] [RankCC Λ]
    {A : Type*} [GeneralizedBooleanAlgebra A] {M : Λ} {b : Law}
    {L : A → ℝ → ℝ → Λ} {μ : A → ℝ} (h : View M L μ b)
    {i j t D : ℝ} (hi : b.ok i) (hj : b.ok j) (hij : i ≤ j)
    (ht : 0 ≤ t) (hD : 0 ≤ D) (Ω : A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ π : Finpartition Ω in atBot,
      ∑ a ∈ π.parts, gap (L a j t) (L a i D ⊔ shift M (-((j-i)*t))) ≤ ε := by
  filter_upwards [(h.attain_parts Ω hj ht).eventually_const_le (sub_lt_self _ hε)]
    with π k
  apply (Finset.sum_le_sum (fun a _ => (h.fence a).sweep hi hj hij ht hD le_rfl)).trans
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h.mass.sum_parts]
  exact sub_le_comm.mp k

open PIT Ministry Worth Custodian Supply Filter

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L} {r : PIT.Station I}
  {Q : Floor r h e}

open Clerk
namespace Current

variable {allows : Province l → Prop} {paint : Paint S r}
  [Serre.Available.{0}] [PrintingKit]
  (k : Current Q allows) (B : Bank Q paint) (A : Aura Q paint)
  {F G : Filament I} {m : I → Marker}
  (d : Duet r (House.lx s) (House.ly s) F G m)

include k B d

private lemma speaker :
    ∃ E, let x : Client M := ⟨(F.pair G m).a,E⟩
      Speaking r (F.x + G.x) x m Q.W ∧ Precise r (F.x + G.x) x ∧
      Heard (window Q) x ((table Q).stitch F G) := by
  let X := (table Q).wire F * (table Q).wire G
  choose E spec using fun i =>
    (M.bench i).has_rank (max 0 (Q.W / X.unit i)) (le_max_left ..)
  let x : Client M := ⟨(F.pair G m).a,E⟩
  have t := k.standing
  have p := d.red t.split.bisects
  have j := t.split.stitch t.valid d
  have vol : ∀ᶠ i in r.U.f, (M.bench i).rank (x.E i) = Q.W / X.unit i := by
    filter_upwards [j.pos] with i u
    exact (spec i).trans (max_eq_right (div_nonneg k.instruments.pos.le u.le))
  have sp : Speaking r (F.x + G.x) x m Q.W := by
    refine ⟨t.valid.ord p,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [vol,j.pos,t.valid.unit t.split.bisects d] with i w u h
    rw [w,← h]
    exact (div_mul_cancel₀ _ u.ne').symm
  exact ⟨E,sp,p.approaches,k.instruments,j.toMounted,⟨_,B.famous sp⟩,vol⟩

include A

open StoryTools

variable [LengthComplete (dial Q).D]

private lemma sweeps (v : Vista e) {a : ℝ} {g} (hg : e.P.O.Valid g)
    (fund : Fund Q paint false g (F.x + G.x) a) :
    ((table Q).joint Q.Z F G).Sweeps v.g (here s e.P g) a := by
  obtain ⟨E,sp,pr,c⟩ := k.speaker B d
  obtain ⟨w,ok,vw,_⟩ := A.billed sp pr fund
  intro i j t D hi hij hj ht hD Δ ε he
  have li : w.ok i := ⟨hi.le,hij.le.trans (hj.trans ok.2)⟩
  have lj : w.ok j := ⟨li.1.trans hij.le,hj.trans ok.2⟩
  filter_upwards [aggregate vw li lj hij.le ht.le (ht.le.trans hD) Δ he] with π bound
  refine le_trans (le_of_eq ?_) (Bud.mono_bill bound)
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold Tariff.flag Country.flag
  rw [v.mark, v.mark]
  have a := k.paid.eagle
  exact c.burst
    (small_endpt a false hg d lj.1 ht.le)
    (small_endpt a false hg d li.1 (ht.le.trans hD))
    (small_toll a false hg)
    (mul_nonneg (sub_nonneg.mpr hij.le) ht.le)

lemma drains (v : Vista e) {a δ : ℚ}
    (fund : ∀ g, g = 0 ∨ e.P.O.Live (((δ:ℝ)/2) • v.u) g →
      Fund Q paint false g (F.x + G.x) a) :
    (stage Q allows).Drains v a δ F G where
  sweeps g p := k.sweeps B A d v (p.elim (fun e => e ▸ .zero) (·.valid)) (fund _ p)
  null j n _ _ hu le ht := by
    obtain ⟨E,sp,pr,c⟩ := k.speaker B d
    obtain ⟨w,ok,vw,_⟩ := A.billed sp pr (fund 0 (Or.inl rfl))
    have t := Cord.Thrifty.of_pos k.instruments.ready c.mounted.pos
    refine ⟨t.chain (c.mounted.good id).zero.2 ?_, t.below (.of_forall fun _ => le_top)⟩
    unfold Tariff.mask
    rw [v.mark, ← endpt_zero e false]
    have b := k.paid.eagle
    refine (c.loss (small_toll b false .zero) (small_endpt b false .zero j hu.le ht.le)).trans ?_
    have eq := (vw.fence j).null ⟨hu.le,le.trans ok.2⟩ ht.le n
    exact (congrArg _ (gap_eq_zero.mpr (le_of_eq eq.symm))).trans (map_zero _)

end Current
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
