module
public import OAI.NumberTheory.ShaAV.SF.ActData

public import OAI.NumberTheory.ShaAV.SF.Arch.Test
public import OAI.NumberTheory.ShaFiniteness.Gauge.Basic

/- Modified from ShaFiniteness.Jets.Pool; see also credits in ShaFiniteness. -/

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
variable (u : ParamV)

def jStdV (n : ℕ) (s : ℝ) (i : u.Index) := upDy (n * u.jScale s i)

def kStdV (n : ℕ) (s : ℝ) := upDy (n * (s * u.L ^ 2))

abbrev RelayV (n : ℕ) (s : ℝ) (i : u.Index) :=
  CoordV u (u.lvl i) (jStdV u n s i)

abbrev PoolStdV (n : ℕ) (s : ℝ) := ∀ i : u.Index, RelayV u n s i

variable (n : ℕˢ) (s : ℝ)

abbrev StationV (i : u.Index) := HCoordV u (u.lvl i) (u.j n s i)

abbrev ProbeV := HFin (u.k n s)

@[internal] def PoolV : Obj := ★(PoolStdV u n s)

open Classical in
instance : HIdx (PoolV u n s) := ⟨★(inferInstance), ★(inferInstance)⟩

@[internal] def PoolV.port (i : u.Index) : HP (PoolV u n s) (StationV u n s i) :=
  ★(Port.coord (RelayV u n s) i)

lemma PoolV.port_orth {i j : u.Index} (h : i ≠ j) :
    hpOrth (PoolV.port u n s i) (PoolV.port u n s j) := by
  standardize
  exact Port.coord_orth _ h

lemma station_smallV (hn : 1 ≺ (n : ℝˢ)) (hs : 0 < s) (i : u.Index) :
    SmallPort (StationV u n s i) n := by
  exact SmallPort.prod (SmallPort.gridV u hn (u.lvl_dyadic i)) ((u.j_sized hn hs i).smallPadV _)

@[internal] private def subCountV (s' : Finset u.Index) : ℕˢ :=
  ★(∏ i ∈ s', Nat.card (RelayV u n s i))

lemma pool_smallV (hn : 1 ≺ (n : ℝˢ)) (hs : 0 < s) : SmallPort (PoolV u n s) n := by
  have H (t : Finset u.Index) : PowTwo (subCountV u n s t) ∧
      ∃ k : ℕ, subCountV u n s t ≤ n ^ k := by
    induction t using Finset.induction with
    | empty =>
      rw [show subCountV u n s ∅ = 1 by standardize; simp]
      exact ⟨⟨0,by standardize; simp⟩, 0, (pow_zero _).ge⟩
    | @insert i t hi ih =>
      rw [show subCountV u n s (insert i t) =
          hcard (StationV u n s i) * subCountV u n s t by
        standardize; exact Finset.prod_insert hi]
      obtain ⟨a,k,hk⟩ := station_smallV u n s hn hs i
      obtain ⟨b,l,hl⟩ := ih
      refine ⟨a.mul b, k + l, ?_⟩
      standardize with hk hl
      rw [pow_add _ k l]
      exact Nat.mul_le_mul hk hl
  specialize H Finset.univ
  rw [show subCountV u n s Finset.univ = hcard (PoolV u n s) by
    standardize; exact (Nat.card_pi ..).symm] at H
  exact ⟨H.1,H.2⟩

instance : Nonempty (PoolV u n s) := by
  standardize
  have hj (i : u.Index) : NeZero (jStdV u n s i) :=
    ⟨by
      obtain ⟨⟨k,hk⟩,_⟩ := (upDySpec (n * u.jScale s i)).2
      change jStdV u n s i = _ at hk
      rw [hk]
      positivity⟩
  infer_instance

end

variable {u : ParamV}

structure WorkshopV (D : ActDataV u) (s : ℝ) where
  pos : 0 < s
  port : HP D.S (PoolV u D.n s ×ᵢ ProbeV u D.n s)

namespace WorkshopV

variable {D : ActDataV u} {s : ℝ} (W : WorkshopV D s)

def pool := hpSub W.port hpFst
def probe := hpSub W.port hpSnd
def station (i : u.Index) := hpSub W.pool (PoolV.port u D.n s i)
def fl := hpSub (W.station none) (hpSub hpSnd hpSnd)

lemma orth : hpOrth W.pool W.probe := hpFst_orth_snd.inside W.port
lemma orth_probe (i : u.Index) : hpOrth (W.station i) W.probe := W.orth.sub_left _
lemma orth_station {i j : u.Index} (h : i ≠ j) : hpOrth (W.station i) (W.station j) :=
  (PoolV.port_orth u D.n s h).inside W.pool
lemma orth_fl : hpOrth W.fl W.probe := (W.orth_probe _).sub_left _

def both (i : u.Index) := hpPair (W.station i) W.probe (W.orth_probe i)

lemma orth_both {i j : u.Index} (h : i ≠ j) : hpOrth (W.station i) (W.both j) :=
  (W.orth_station h).pair (W.orth_probe i) _

lemma orth_fl_both (i : Fin u.cap) : hpOrth W.fl (W.both (some i)) :=
  (W.orth_both (by simp)).sub_left (hpSub hpSnd hpSnd)

def gauge : Gauge D.script where
  theta := D.arena.theta
  unit := D.arena.theta_unit
  arch := D.arena.theta_arch
  J := u.k D.n s
  port := W.probe
  fits := (u.k_sized D.large W.pos).bdd

lemma nonempty (D : ActDataV u) (hs : 0 < s) : Nonempty (WorkshopV D s) :=
  (D.room.port ((pool_smallV _ _ _ D.large hs).prod (u.k_sized D.large hs).small)).map
    fun p ↦ ⟨hs,p⟩

variable (J : ArchKitV D.arena) {M : Type} (l : LayoutV u M)

def testF (β : M → ℤ) (t : u.Γ) : D.script.R :=
  Op.inflate (W.station none) (J.torTest (u.lvl none) _ t
    (gatesV D.arena l (u.lvl_dvd _) β))

def testO (i : Fin u.cap) (β : M → ℤ) (e : Fin u.dim) : D.script.R :=
  Op.inflate (W.both (some i)) (J.formalTest (u.lvl (some i)) _ _ e
    (gatesV D.arena l (u.lvl_dvd _) β))

end WorkshopV
end OAI.NumberTheory.ShaFiniteness.Jets
