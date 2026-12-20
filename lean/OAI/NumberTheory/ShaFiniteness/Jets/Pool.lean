module

public import OAI.NumberTheory.ShaFiniteness.Arch.Test
public import OAI.NumberTheory.ShaFiniteness.Gauge.Basic

/-!
# Spectator ports for switch matrices

A pool of fresh factors, one per term index, each for a grid and jets.
We always combine it with a common probe (series column).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits NSA Pas EC Growth

section
variable (u : Param)

def jStd (n : ℕ) (s : ℝ) (i : u.Index) := upDy (n * u.jScale s i)

def kStd (n : ℕ) (s : ℝ) := upDy (n * (s * u.L ^ 2))

abbrev Relay (n : ℕ) (s : ℝ) (i : u.Index) :=
  Coord (u.lvl i) (jStd u n s i)

abbrev PoolStd (n : ℕ) (s : ℝ) := ∀ i : u.Index, Relay u n s i

variable (n : ℕˢ) (s : ℝ)

abbrev Station (i : u.Index) := HCoord (u.lvl i) (u.j n s i)

abbrev Probe := HFin (u.k n s)

@[internal] def Pool : Obj := ★(PoolStd u n s)

open Classical in
instance : HIdx (Pool u n s) := ⟨★(inferInstance), ★(inferInstance)⟩

@[internal] def Pool.port (i : u.Index) : HP (Pool u n s) (Station u n s i) :=
  ★(Port.coord (Relay u n s) i)

lemma Pool.port_orth {i j : u.Index} (h : i ≠ j) :
    hpOrth (Pool.port u n s i) (Pool.port u n s j) := by
  standardize
  exact Port.coord_orth _ h

lemma station_small (hn : 1 ≺ (n : ℝˢ)) (hs : 0 < s) (i : u.Index) :
    SmallPort (Station u n s i) n := by
  exact SmallPort.prod (SmallPort.grid hn (u.lvl_dyadic i)) (u.j_sized hn hs i).small

@[internal] private def subCount (s' : Finset u.Index) : ℕˢ :=
  ★(∏ i ∈ s', Nat.card (Relay u n s i))

lemma pool_small (hn : 1 ≺ (n : ℝˢ)) (hs : 0 < s) : SmallPort (Pool u n s) n := by
  have H (t : Finset u.Index) : PowTwo (subCount u n s t) ∧
      ∃ k : ℕ, subCount u n s t ≤ n ^ k := by
    induction t using Finset.induction with
    | empty =>
      rw [show subCount u n s ∅ = 1 by standardize; simp]
      exact ⟨⟨0,by standardize; simp⟩, 0, (pow_zero _).ge⟩
    | @insert i t hi ih =>
      rw [show subCount u n s (insert i t) =
          hcard (Station u n s i) * subCount u n s t by
        standardize; exact Finset.prod_insert hi]
      obtain ⟨a,k,hk⟩ := station_small u n s hn hs i
      obtain ⟨b,l,hl⟩ := ih
      refine ⟨a.mul b, k + l, ?_⟩
      standardize with hk hl
      rw [pow_add]
      exact Nat.mul_le_mul hk hl
  specialize H Finset.univ
  rw [show subCount u n s Finset.univ = hcard (Pool u n s) by
    standardize; exact (Nat.card_pi ..).symm] at H
  exact ⟨H.1,H.2⟩

instance : Nonempty (Pool u n s) := by
  standardize
  have hj (i : u.Index) : NeZero (jStd u n s i) :=
    ⟨by
      obtain ⟨⟨k,hk⟩,_⟩ := (upDySpec (n * u.jScale s i)).2
      change jStd u n s i = _ at hk
      rw [hk]
      positivity⟩
  infer_instance

end

variable {E : Geo} {u : Param}

structure Workshop (D : ActData E u) (s : ℝ) where
  pos : 0 < s
  port : HP D.S (Pool u D.n s ×ᵢ Probe u D.n s)

namespace Workshop

variable {D : ActData E u} {s : ℝ} (W : Workshop D s)

def pool := hpSub W.port hpFst
def probe := hpSub W.port hpSnd
def station (i : u.Index) := hpSub W.pool (Pool.port u D.n s i)
def fl := hpSub (W.station none) hpSnd

lemma orth : hpOrth W.pool W.probe := hpFst_orth_snd.inside W.port
lemma orth_probe (i : u.Index) : hpOrth (W.station i) W.probe := W.orth.sub_left _
lemma orth_station {i j : u.Index} (h : i ≠ j) : hpOrth (W.station i) (W.station j) :=
  (Pool.port_orth u D.n s h).inside W.pool
lemma orth_fl : hpOrth W.fl W.probe := (W.orth_probe _).sub_left _

def both (i : u.Index) := hpPair (W.station i) W.probe (W.orth_probe i)

lemma orth_both {i j : u.Index} (h : i ≠ j) : hpOrth (W.station i) (W.both j) :=
  (W.orth_station h).pair (W.orth_probe i) _

lemma orth_fl_both (i : Fin u.cap) : hpOrth W.fl (W.both (some i)) :=
  (W.orth_both (by simp)).sub_left hpSnd

def gauge : Gauge D.script where
  theta := D.arena.theta
  unit := D.arena.theta_unit
  arch := D.arena.theta_arch
  J := u.k D.n s
  port := W.probe
  fits := (u.k_sized D.large W.pos).bdd

lemma nonempty (D : ActData E u) (hs : 0 < s) : Nonempty (Workshop D s) :=
  (D.room.port ((pool_small _ _ _ D.large hs).prod (u.k_sized D.large hs).small)).map
    fun p ↦ ⟨hs,p⟩

variable (J : ArchKit D.arena) {M : Type} (l : Layout u M)

def testF (β : M → ℤ) (t : u.Γ) : D.script.R :=
  Op.inflate (W.station none) (J.torTest (u.lvl none) _ t
    (gates D.arena l (u.lvl_dvd _) β))

def testO (i : Fin u.cap) (β : M → ℤ) : D.script.R :=
  Op.inflate (W.both (some i)) (J.formalTest (u.lvl (some i)) _ _
    (gates D.arena l (u.lvl_dvd _) β))

end Workshop
end OAI.NumberTheory.ShaFiniteness.Jets
