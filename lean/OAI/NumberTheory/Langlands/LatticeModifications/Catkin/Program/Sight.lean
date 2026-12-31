module

public import OAI.NumberTheory.Langlands.LatticeModifications.Catkin.Program
public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Local

/-!
# Pricing a contacted sample

Expose a local claim rule for a roast based on a contact program.
Nearby places in the roast audience one can claim prices locally
converging (allowing tolerance already before convergence).
Pricing these claims plus a nonnegative shift suffices to earn.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Catkin
namespace Program

open Link Tags.String MGL Filter Insertion FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {L : Patch l} {h : L.Fit} {K : Type*} {M : Program h K}
  {I : Type*} {U : UFrame I} {q : ℕ → S.QuakeShape} {r : Station I l q}
  {A : Badges} {d δ : ℝ} {a : L.Around d δ r A}
  {Ω : Set (Offset S.n F)} {ρ : ℝ}

def Sight (M : Program h K) (a : L.Around d δ r A) (Ω : Set (Offset S.n F)) (ρ : ℝ)
    {i} (p : r.poses A i) (y : Bool → l.RootDay L.q.shape) : Prop :=
  p.Inside r.x (r.micro i) A ∧
    ∃ j : Bool → l.J,
      M.Located Ω ρ (fun b => after (j b) (p.label (a.bay b))) y ∧
      ∀ b, ∃ x, Synch M.t (a.bayCast b x) ((p.pair (a.bay b)).string false) ∧
        Synch M.t (l.dayShift (j b) x) (y b)

def error (M : Program h K) (ρ : ℝ) := M.step ^ 2 * (M.κ * ρ) / 2

lemma Good.error (g : M.Good) (pos : 0 < ρ) : 0 < M.error ρ :=
  div_pos (mul_pos (pow_pos g.step _) (mul_pos g.κ pos)) (by norm_num)


def claim (M : Program h K) (a : L.Around d δ r A) (Ω : Set (Offset S.n F)) (ρ H : ℝ)
    (k : K) (p : (Σ i, r.poses A i)) (lo hi : ℝ) : Prop :=
  ∃ y add balance v, M.Sight a Ω ρ p.2 y ∧ M.Reads ρ add balance v y ∧
    lo = v.share add k - balance k - M.error ρ ∧
    (hi = H ∨ (¬ (v.tip k).Flat ∧ hi = v.share add k - balance k + M.error ρ))

variable {s : Point.Roast (U.Sky (r.poses A)) K} {B : Slate L K}
  {add : ℝ} {balance : K → ℝ}

lemma Reads.nonneg {v : Bank K} {y}
    (rd : M.Reads ρ add balance v y) (ρ0 : 0 ≤ ρ)
    {k} (hk : ¬ (v.tip k).Flat) : 0 ≤ v.share add k - balance k := by
  obtain ⟨_,_,_,c⟩ := rd.coupon (fun b => if b then 1 * Offset.adel M.g₀ else 1) rfl
  obtain ⟨_,_,_,_,e⟩ := c k
  rw [(e hk).2.2]
  exact mul_nonneg ρ0 (e hk).2.1

structure Frosted (M : Program h K) (a : L.Around d δ r A) (Ω : Set (Offset S.n F))
    (ρ : ℝ) (s : Point.Roast (U.Sky (r.poses A)) K)
    (add : ℝ) (balance : K → ℝ) : Prop where
  nonneg (k) : 0 ≤ balance k
  flavor : ∀ x ∈ s.hall, ∀ ε > (0 : ℝ), ∀ k, ∀ᶠ p in x.f,
    ∃ y v, M.Sight a Ω ρ p.2 y ∧ M.Reads ρ add balance v y ∧
      (¬ (s.tip k x).Flat → ¬ (v.tip k).Flat) ∧
      s.top x ≤ v.top + add + ε ∧
      |s.share k x - v.share add k| ≤ ε

lemma RawPass.frosted (p : M.RawPass Ω ρ add B)
    (home : s.hall ⊆ r.Home U A) (f : Frost a M.t s B add) :
    ∃ balance, M.Frosted a Ω ρ s add balance := by
  obtain ⟨bal,b0,c⟩ := p
  refine ⟨bal, b0, fun x hx ε hε k => ?_⟩
  obtain ⟨n,stay⟩ := Station.mem_home.mp (home hx)
  filter_upwards [f x hx ε hε k,stay] with p hp ok
  obtain ⟨y,sy,act,flat,top,share⟩ := hp
  obtain ⟨j,w,agree,loc,rd⟩ := c _ _ act
  exact ⟨w,_,⟨ok.1.inside,j,loc,fun i => ⟨_,sy i,agree i⟩⟩,rd,flat,top,share⟩

namespace Frosted

variable (u : M.Frosted a Ω ρ s add balance)
include u

lemma observed (x) (hx : x ∈ s.hall) : ∀ᶠ p in x.f, ∃ y, M.Sight a Ω ρ p.2 y :=
  let ⟨k,_⟩ := Set.mem_iUnion.mp hx
  (u.flavor x hx 1 one_pos k).mono fun _ ⟨_,_,e,_⟩ => ⟨_,e⟩

lemma top (x) (hx : x ∈ s.hall) : s.top x ≤ M.height ρ := by
  obtain ⟨k,_⟩ := Set.mem_iUnion.mp hx
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨_,_,_,_,rd,_,e,_⟩ := (u.flavor x hx ε he k).exists
  exact e.trans (by gcongr; exact rd.top)

lemma earns {V W : Type*} [Lattice V] [Ranked V] [Lowers V]
    [Lattice W] [Ranked W] [Lowers W]
    {P : Surface (U.Sky (r.poses A)) V} {Q : Surface (U.Sky (r.poses A)) W}
    (g : M.Good) (pos : 0 < ρ) (k : K) (H : ℝ)
    (pay : ∀ low high, LocalPrices (M.claim a Ω ρ H k) s.hall H low high →
      Pricing P Q s.hall H low high) :
    s.Earns P Q k M.step (M.κ * ρ) H := by
  classical
  let low x := s.share k x - balance k - M.error ρ
  let high x := if (s.tip k x).Flat then H else s.share k x - balance k + M.error ρ
  have price := pay low high ?_
  · refine ⟨_,_,price.shift (add_nonneg (u.nonneg k) (g.error pos).le), ?_, ?_⟩
    · intro x _
      dsimp [low]
      linarith only
    · intro x hx
      simp only [high, ite_eq_right hx.2, error]
      linarith only
  · intro x hx ε he
    filter_upwards [u.flavor x hx ε he k] with p hp
    obtain ⟨y,v,sight,rd,act,_,close⟩ := hp
    let l := v.share add k - balance k - M.error ρ
    have lx : min (low x) H ≤ max l 0 + ε := by
      refine (min_le_left ..).trans (le_trans ?_ (add_le_add (le_max_left ..) le_rfl))
      dsimp [low,l]
      linarith only [(abs_le.mp close).2]
    by_cases hflat : (s.tip k x).Flat
    · refine ⟨l,H,⟨y,add,balance,v,sight,rd,rfl,.inl rfl⟩,lx,?_⟩
      simp only [high, ite_eq_left hflat]
      exact (min_le_right ..).trans (le_add_of_nonneg_right he.le)
    · refine ⟨l,_,⟨y,add,balance,v,sight,rd,rfl,.inr ⟨act hflat,rfl⟩⟩,lx,?_⟩
      simp only [high, ite_eq_right hflat]
      apply le_trans (min_le_left ..)
      rw [max_eq_left (add_nonneg (rd.nonneg pos.le (act hflat)) (g.error pos).le)]
      linarith only [(abs_le.mp close).1]

end Frosted

lemma Good.finish {V W : Type*} [Lattice V] [Ranked V] [Lowers V] [OrderBot V]
    [Lattice W] [Ranked W] [Lowers W]
    {P : Surface (U.Sky (r.poses A)) V} {Q : Surface (U.Sky (r.poses A)) W}
    (g : M.Good) (pos : 0 < ρ) {H fee} (bound : M.height ρ ≤ H)
    (raw : M.RawPass Ω ρ add B)
    (offer : Artifact a P Q B M.t add M.step (M.κ * ρ) H fee)
    (goal : V)
    (rich : P.Rich (r.Home U A))
    (cover : ∀ x : U.Sky (r.poses A),
      (∀ᶠ p in x.f, ∃ y, M.Sight a Ω ρ p.2 y) → P.bears goal x (M.height ρ))
    (pay : ∀ k D low high, LocalPrices (M.claim a Ω ρ H k) D H low high →
      Pricing P Q D H low high) :
    fee ≤ clip goal ⊥ (raise M.step (M.κ * ρ)) := by
  obtain ⟨ro,home,fr,law⟩ := offer
  obtain ⟨_,u⟩ := raw.frosted home fr
  obtain ⟨soft,earn⟩ := law fun x hx => (u.top x hx).trans bound
  have rh := rich.subset home
  refine (earn rh (fun k => u.earns g pos k H (pay _ _))).trans (clip_mono_left ?_ _ _)
  exact (rh.forms soft.soft).le fun x hx => (cover x (u.observed x hx)).down (u.top x hx)

end Program
end OAI.NumberTheory.Langlands.LatticeModifications.Catkin
