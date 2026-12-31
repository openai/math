module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing.Bullseye
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pass

/-!
# Fast targets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing

open Analysis.Langlands

open Logic.Langlands.Pulse Real
open scoped BigOperators

variable [Scope] [Clock]

variable {L : ∀ [Tick], Mill} {A : ∀ [Tick], Alphabet}
variable {r : ∀ [Tick], Recipe L A}
variable {t : ∀ [Tick], Side} {c : ∀ [Tick], Band} {P : ∀ [Tick], Finset Nat.Primes}


lemma tiny {x : ∀ [Tick], ℝ} (m : Negligible fuel (glim x)) :
    Often (x ≤ dial^4) := by
  have a := (m.mul_moderate (cap_moderate.pow 16)).infinitesimal
  have s : glim x * (glim cap)^16 ≤ 1 := (LtO.lt a zero_le_one).le
  pulse [s] with s
  rw [dial, ← pow_mul, inv_pow, ← one_div]
  exact (le_div_iff₀ (pow_pos cap_pos _)).mpr s

structure Sightline (r : ∀ [Tick], Recipe L A) (t : ∀ [Tick], Side) (c : ∀ [Tick], Band)
    (P : ∀ [Tick], Finset Nat.Primes) : Prop extends Setup r where
  station : Bench L t c
  fast (i : ∀ [Tick], r.row) : Fast L r.side t (r.band i) c P

namespace Sightline

variable (s : Sightline r t c P)
include s

lemma kit (i : ∀ [Tick], r.row) :
    Often (LensKit L.F (spray r.side P) ((r.band i).shape L.D r.side)
      (c.shape L.D t) ((r.band i).m * c.m) (poolErr r.side (r.band i) c)) :=
  (s.fast i).kit s.works (s.bench i) s.station

lemma err (i : ∀ [Tick], r.row) : Often (2*poolErr r.side (r.band i) c ≤ dial^4) := by
  apply tiny
  rw [glim_mul,glim_ofNat]
  exact (limited_ofNat _).moderate.mul_negligible ((s.fast i).err (s.bench i) s.station)

lemma apart (i : ∀ [Tick], r.row) :
    Often (((r.band i).shape L.D r.side).Apart (c.shape L.D t)) := by
  have neg := (s.fast i).gap (s.bench i) s.station
  have a : 2 * glim (exp (-(Band.gap r.side (r.band i) c))) ≤ 1 :=
    (LtO.lt ((limited_ofNat _).moderate.mul_negligible neg).infinitesimal zero_le_one).le
  pulse [a,(s.bench i).good,s.station.good] with a b c'
  have g : 1/10 < Band.gap r.side (r.band i) c := by
    linarith [Real.add_one_le_exp (-(Band.gap r.side (r.band i) c))]
  apply Band.apart
  refine Set.disjoint_left.mpr fun z ⟨l,r⟩ ⟨p,q⟩ => ?_
  unfold Band.gap at g
  split at g <;> linarith [b.ws,c'.ws]

lemma sight : Often (Sight r t c P) := by
  have k : Often (∀ i, LensKit L.F (spray r.side P) ((r.band i).shape L.D r.side)
      (c.shape L.D t) ((r.band i).m * c.m) (poolErr r.side (r.band i) c)) :=
    often_forall.mpr s.kit
  have e : Often (∀ i, 2*poolErr r.side (r.band i) c ≤ dial^4) := often_forall.mpr s.err
  have a : Often (∀ i, ((r.band i).shape L.D r.side).Apart (c.shape L.D t)) :=
    often_forall.mpr s.apart
  pulse [k,e,a] with k e a
  exact ⟨k,e,a⟩

lemma right : Negligible fuel (glim (c.other t / r.mass)) := by
  let i : ∀ [Tick], r.row := Classical.ofNonempty
  apply (s.fast i).right.mono
  apply leO_of_abs_le
  pulse [s.law, s.station.good] with h c
  rw [abs_of_pos (div_pos (c.other_pos _) h.mass_pos), h.good.mass]
  exact (div_le_div_of_nonneg_left (c.other_pos _).le h.mpos h.mass_ge).trans (le_abs_self _)

lemma left : Negligible fuel (glim (r.crest / c.m)) := by
  obtain ⟨i,hi⟩ := often_max (fun i => (r.band i).other r.side)
  have : glim (r.crest / c.m) = glim ((r.band i).other r.side / c.m) := by
    pulse [hi] with hi
    rw [show r.crest = _ from le_antisymm (Finset.sup'_le _ _ (fun j _ => hi j)) (crest_ge r i)]
  rw [this]
  exact (s.fast i).left

lemma target :
    Often ((plan r).Target dial (c.shape L.D t) (spray r.side P)) := by
  have p : Often (2 * (c.other t / r.mass) ≤ dial^4) := by
    apply tiny
    rw [glim_mul,glim_ofNat]
    exact (limited_ofNat _).moderate.mul_negligible s.right
  have e : Often ((c.shape L.D t).energy / c.vol t * (c.other t / r.mass) ≤ dial^4) := by
    apply tiny
    rw [glim_mul]
    exact (credit.moderate.trans s.station.energy).mul_negligible s.right
  have b : Often (reserve r * (r.crest / c.m) ≤ dial^4) := by
    apply tiny
    rw [glim_mul]
    exact s.reserve_small.mul_negligible s.left
  have f := s.fast Classical.ofNonempty
  pulse [s.law,s.sight,s.station.good,s.station.reg,f.opp,f.covers,fuel_pos,p,e,b]
    with h sight g reg opp cv fp p e b
  have m := h.mass_pos
  have n := g.mp
  have o := g.other_pos t
  apply aim h sight opp g reg (cv.spray _)
  · rw [← mul_div_assoc] at p
    exact (h.works.law.other g t).trans ((div_le_iff₀ m).mp p)
  · rw [mul_assoc, ← div_le_iff₀ (mul_pos m n)]
    exact le_trans (by unfold Band.vol; apply le_of_eq; field_simp) e
  · refine (budget h fp).trans ((div_le_self (tank_nn h fp) (by norm_num)).trans ?_)
    rw [mul_assoc, ← div_le_iff₀ (mul_pos m n)]
    refine le_trans ?_ b
    unfold tank
    apply le_of_eq
    field_simp

lemma den : Often (0 < r.mass * c.m) := by
  pulse [s.law,s.station.good] with h g
  exact mul_pos h.mass_pos g.mp

lemma free {B : ∀ [Tick], Alphabet} {y : ∀ [Tick], (L.slot t c).Flag B} (hy : Cheap y) :
    Free (r.mass * c.m) (L.fee t c) y := by
  apply hy.serves.free moderate_self s.den
  have : glim (c.vol t / (r.mass * c.m)) = glim (c.other t / r.mass) := by
    pulse [s.law,s.station.good] with h g
    have m := h.mass_pos
    have n := g.mp
    unfold Band.vol
    field_simp
  rw [this]
  exact credit.moderate.of_negligible s.right

lemma hit :
    ∃ d : ∀ [Tick], (plan r).Draw,
      Success d ∧ Often (d.Hit dial (c.shape L.D t) (spray r.side P)) := by
  have : Often (∃ d : (plan r).Draw,
      pass r d ∧ d.Hit dial (c.shape L.D t) (spray r.side P)) := by
    pulse [s.valid,s.works,s.target] with v w a
    obtain ⟨d,g,h⟩ := w.sampling.lens _ _ v _ _ a
    exact ⟨d, ⟨_, by linarith [v.pos], by linarith [v.lt], g⟩, h⟩
  obtain ⟨d,hd⟩ := often_exists.mp this
  refine ⟨d, ⟨s.toSetup,?_⟩, ?_⟩
  · pulse [hd] with h; exact h.1
  · pulse [hd] with h; exact h.2

end Sightline

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing
