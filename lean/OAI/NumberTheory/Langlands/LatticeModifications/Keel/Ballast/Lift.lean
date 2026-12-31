module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.Ballast.Crest
public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.Ballast.Cruise
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Layers
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context

/-!
# Pivot tests in fog
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Keel.Ballast

open Supply PIT Course Filter
open scoped Ac Topology

section
open Cube

variable {I : Type} {M : Machine I} {J : UFrame ℕ} {s : Station I} {p : Lamps M}
variable {m : Year I → Marker}
variable {k : ℚ → Bool → Plate p} {v : ℕ → ℚ → Bool → Plate p} {a A : ℚ} {ε : ℕ → ℚ}
variable {n : ℕ} {t : ℕ → Stride M n} {w : Qty} {b : ℚ}
variable [Serre.Available.{0}]

variable (J s p) (m)

local notation "S" => station J s

omit [Serre.Available] in
lemma unit_pos (i) : 0 < (S).unit m i := (S).unit_pos m i

@[instance_reducible] def bay : Fog (Year I) where
  U := (S).U
  p i := (lamps p i).film
  u := (S).unit m
  pos := unit_pos J s m

variable (t)
local notation "T" => (Stride.flat t)
local notation "g" => bay J s p m

def fleet (D : Year I → Tokens) (i) : (lamps p i).C :=
  (lamps p i).eval ((machine M).V i (D i) ⊗ₒ (T).E i)

def strips (D) (P : ℕ → Plate p) (i) : Sb (fleet p t D i) :=
  (strip P).wr i (D i) ((T).E i)

def hull (D : Year I → Tokens) : (g).world :=
  (g).fuse.obj (fleet p t D)

def mark (D) (P : ℕ → Plate p) : Sb (hull J s p m t D) :=
  (g).fuse.cut (strips p t D P)

def tack (D D') (l : Fin n) : Mor (hull J s p m t D) (hull J s p m t D') :=
  (g).fuse.map fun i => ((T).op l).spin (lamps p) i (D i) (D' i)

def wind (D) (u v) (e : Edge u v) :=
  tack J s p m t (stop D T u) (stop D T v) e.step.choose

variable {J s p m t}
local notation "M₀" => mark J s p m t

def reach (t : ℕ → Stride M n) (D : Year I → Tokens) (l) (i) :=
  D i ∪ (Stride.flat t).Y l i

lemma sends {D l} {P Q : ℕ → Plate p} :
    Sends J s m D t l P Q ↔
    (tack J s p m t D (reach t D l) l).push (M₀ D P) ≤ M₀ (reach t D l) Q := by
  unfold tack mark hull
  erw [← (g).fuse.cut_push, (g).cut_le]
  exact Iff.rfl

lemma wind_push {D} {P Q : ℕ → Plate p} {u v} {e : Edge u v}
    (a : Sends J s m (stop D T u) t e.step.choose P Q) :
    (wind J s p m t D u v e).push (M₀ (stop D T u) P) ≤ M₀ (stop D T v) Q := by
  unfold wind
  rw [stop_step T e.step.choose_spec]
  exact sends.mp a

lemma pass {D} {P Q : Vtx n → ℕ → Plate p} :
    Pass J s m D t P Q ↔ ∀ k,
    demand _ (wind J s p m t D)
        (fun u => M₀ (stop D T u) (P u)) (fun u => M₀ (stop D T u) (Q u)) k ≤
      supply _ (wind J s p m t D)
        (fun u => M₀ (stop D T u) (P u)) (fun u => M₀ (stop D T u) (Q u)) k := by
  unfold Pass
  refine forall_congr' fun k => ?_
  let X i u := fleet p t (stop D T u) i
  let e i := spoke (lamps p) (T).op i (fun u => stop D T u i)
  let r (P : Vtx n → ℕ → Plate p) i u := strips p t (stop D T u) (P u) i
  exact ((g).gap_test X e (r P) (r Q) k).symm

namespace Cruise

variable {D : Year I → Tokens} {x : Qty}
variable (c : Cruise J s k v a A ε w b t)

include c

omit [Serre.Available.{0}] in
lemma good (i) : (lamps p i).Good := (c.L.base.furnished i.2).toGood

omit [Serre.Available.{0}] in
lemma fee (d : Dot J s m x D) {P Q : ℕ → Plate p} {r}
    (h : Floats J s x P Q r) :
    Tendsto ((g).cost fun i => (strips p t D P i).defect (strips p t D Q i)) (g).U.f
      (𝓝 r) := by
  let q (i : Year I) := plateQuote s (P i.1) (Q i.1) (row D i.1) (row m i.1) i.2
  have lim : Tendsto q (g).U.f (𝓝 r) := by
    obtain ⟨f, l, h⟩ := h
    intro s' hs'
    apply event
    filter_upwards [d, h, l.eventually (eventually_eventually_nhds.mpr hs')] with j a b w
      using (b _ _ a.spot).eventually w
  apply lim.congr'
  have r := (valid c.inflate c.ok).setup.rank
  apply r.mono
  intro i hi
  let ann (P : ℕ → Plate p) := (strip P).cut i (D i)
  let E := (T).E i
  let lamp := lamps p i
  change lamp.ν ((ann P).defect (ann Q)) / (S).unit m i =
    lamp.ν ((lamp.wr (ann P) E).defect (lamp.wr (ann Q) E)) / (S).unit m i
  rw [(c.good i).ν_defect_wr, hi, mul_one]

lemma crest (d : Dot J s m x D) :
    Crest («g» := bay J s p m) J s x (strips p t D) id where
  le h := ((g).cut_le ..).mpr (c.fee d ⟨fun _ => 0, tendsto_const_nhds, h⟩)
  fee := c.fee d
  sup P Q := congrArg _ (funext fun i => (c.good i).bright.wr_sup ..)
  inf P Q := congrArg _ (funext fun i => (c.good i).bright.wr_inf ..)
  depth P := by
    refine congrArg _ (funext fun i => ?_)
    let p := lamps p i
    let C := (strip P).cut i (D i)
    let E := (T).E i
    change p.wr ((p.τ.app _).push C) E = (p.τ.app _).push (p.wr C E)
    rw [(c.good i).bright.wr_push]
    exact congrArg (fun r => Mor.push r (p.wr C E)) ((c.good i).wr _ E).symm

lemma tide (d : Dot J s m x D) : Tide J s x (M₀ D) := (c.crest d).tide

/-! ## The pivot -/

variable {y : ℚ}

section Step

variable {l : Fin n} (d : Dot J s m x D) (f : Ready J s m D ((Stride.flat t).Y l))
  (hy : XP.Live s.F a x y)

include d f hy

lemma low : Sends J s m D t l (fun _ => k y true) (fun _ => k (y+b) true) := by
  let hs := c.tide d
  let ht := c.tide (c.next d f (hy.add c.live).white)
  rw [sends]
  unfold reach
  rw [hs.low c.L (.const (c.L.live hy)), ht.low c.L (.const (c.L.live (hy.add c.live)))]
  have z := XP.live_zero (c.L.pos.trans c.L.wide) hy.white
  exact (sends.mp <| c.vp_sends d f (Eventually.of_forall fun _ => z) true).trans <|
    ht.v_zero c.L (Eventually.of_forall fun _ => z.add (c.L.live c.live)) true

omit [Serre.Available] in
lemma sec : Sends J s m D t l
    (fun j => v j (y + stagger ε 2 j) false) (fun j => v j (y + b + stagger ε 2 j) false) := by
  have z := c.vp_sends d f (c.L.stagger hy (t := 2) (by norm_num)).live false
  simp only [stagger, add_right_comm y b]
  exact z

lemma transfer (i : Bool) :
    Sends J s m D t l (fun _ => k y i) (fun _ => k (y+b) i) := by
  cases i
  · exact sends.mpr <| ((c.tide d).hinge₂ c.L hy).push
      ((c.tide (c.next d f (hy.add c.live).white)).hinge₂ c.L (hy.add c.live))
      _ (sends.mp (c.low d f hy)) (sends.mp (c.sec d f hy))
  · exact c.low d f hy

end Step

lemma cube (d : Dot J s m x D) (f : Ready J s m D (full (T).Y))
    (hy : ∀ u : Vtx n, XP.Live s.F a (x + level u • w) (y + level u • b)) :
    Pass J s m D t (fun u _ => k (y + level u • b) false)
        (fun u _ => k (y + level u • b) true) := by
  have d' := c.stop_dot d f (fun u => (hy u).white)
  have hy' (u v : Vtx n) (e : Edge u v) :
      y + level v • b = y + level u • b + b := by
    rw [e.level, add_smul, one_smul, add_assoc]
  apply pass.mpr
  intro k
  apply Hinge.gap _ (fun u => (c.tide (d' u)).hinge₂ c.L (hy u))
  · intro u v e
    rw [hy' u v e]
    exact wind_push (c.low (d' u) (c.stop_ready f e.step.choose_spec.src) (hy u))
  · intro u v e
    rw [hy' u v e]
    exact wind_push (c.sec (d' u) (c.stop_ready f e.step.choose_spec.src) (hy u))
  · apply pass.mp
    simp only [add_right_comm y _ (stagger ε 1 _)]
    exact c.vp_pass d f fun u => by
      simp only [add_right_comm y (stagger ε 1 _)]
      exact (c.L.stagger (hy u) zero_le_one).live

end Cruise
end

theorem pivotLaw [Serre.Available.{0}] : PivotLaw where
  pivot L _ _ _ live t ok run := by
    have c : Cruise _ _ _ _ _ _ _ _ _ _ :=
      ⟨L, live, ok, (run.and ok).mono fun _ h => h.1.footlights h.2.quiet⟩
    exact c.verify c.transfer c.cube

end OAI.NumberTheory.Langlands.LatticeModifications.Keel.Ballast
