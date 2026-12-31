module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Retention.RetentionWeave
import Mathlib.RingTheory.Valuation.LocalSubring

/-! Retention: the coated shell -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Retention
open Bulb Wall AG Space _root_.CategoryTheory Filter Topology
open scoped Ultra

variable {G : Ground} {F : FieldOver G} {ι : Type} {d : ℕ}
    {D : Raw G ι (Fin d)} {P : Relay D} {α : Type} {U : UFrame α}


namespace Weave

open Polynomial

def coat (W : Weave F ι d) (P : Relay D) (r : ℝ) : Relay.Coat (ι:=ι) (d:=d) F := by
  classical
  exact {
    wing := fun i => W.w r i ^ P.q
    deck := {
      Ω := window d r
      eqn := W.draw r P.χ
      tests := {(X,1),(W.draw r P.F, W.draw r P.Fc)}
      degree := P.cost } }

variable {W : Weave F ι d} {r : ℝ} {x : D.R ⟶ F.ring}

abbrev Open (W : Weave F ι d) (P : Relay D) (r : ℝ) :=
  P.OpenWith (W.coat P r) (W.L.s ^ P.q)

abbrev valOf (P : Relay D) (x : D.R ⟶ F.ring) : Val F ι d := x.hom.comp P.base

@[simp]
lemma valOf_X (j) : valOf P x (MvPolynomial.X j) = x (P.coords j) := by
  rw [valOf,AlgHom.comp_apply,base_X]

lemma has_iff (a) : (W.coat P r).deck.Has a ↔
    InShell (window d r) a.y ∧ (W.draw r P.χ).val a = 0 ∧ ‖a.t‖ < 1 ∧
      ‖(W.draw r P.F).val a‖ < ‖(W.draw r P.Fc).val a‖ := by
  simp [Shell.Has, coat, InRoot.val, InRoot.fiber]

lemma at_open (h : P.Works) (hx : W.Open P r x) :
    W.At r (P.sprig x).y (valOf P x) := by
  constructor
  · rw [valOf_X]
    change x.hom P.t = _
    refine (power_bijective P).1 ?_
    dsimp only
    rw [← map_pow,h.pow_t]
    exact hx.2.1
  · intro i
    rw [valOf_X]
    change x.hom (P.w i) = _
    refine (power_bijective P).1 ?_
    dsimp only
    rw [← map_pow,h.pow_w]
    exact hx.2.2.1 i
  · intro i; rw [valOf_X]; rfl

lemma open_ready (h : P.Works) (hx : W.Open P r x) (hr : 0 < r) :
    Ready P W.L r x :=
  ⟨hx.1,(at_open h hx).fit hr hx.2.2.2⟩

lemma open_val (h : P.Works) (hx : W.Open P r x) (f) :
    (W.draw r f).val (P.sprig x) = inc (x.hom (read P f)) := by
  rw [read_eq]
  exact (at_open h hx).val _ _

lemma retains_iff (h : P.Works) (hx : W.Open P r x) :
    P.Retains (W.coat P r) x ↔ Pass P x := by
  rw [Relay.Retains, has_iff, open_val h hx, open_val h hx, open_val h hx]
  have sm := (ball_mem _).mp (hx.1 _ h.center)
  rw [read_zero h,map_zero,map_zero]
  exact ⟨fun e => e.2.2.2,fun e => ⟨hx.2.2.2,rfl,sm,e⟩⟩

lemma inc_ne {z : unitBall F.K} : inc z ≠ 0 ↔ z ≠ 0 :=
  (map_eq_zero_iff inc Subtype.val_injective).not

def Clear (W : Weave F ι d) (P : Relay D) (r : ℝ) : Prop :=
  ∀ v, W.L.Fit r v → v P.Δ ≠ 0

lemma sep (h : P.Works) (hr : 0 < r) (hc : W.Clear P r)
    (y) (hy : InShell (window d r) y) :
    ((W.coat P r).deck.eqn.fiber y).Separable := by
  obtain ⟨v,hv⟩ := W.val_exists hr hy
  change ((W.draw r P.χ).fiber y).Separable
  rw [hv.fiber]
  exact h.separable _ (inc_ne.mpr (hc v (hv.fit hr hy)))

lemma coord (h : P.Works) (hr : 0 < r) (hc : W.Clear P r) (i : Fin d) :
    ∃ g f : InRoot d F.K, ∀ x, W.Open P r x → P.Retains (W.coat P r) x →
      f.val (P.sprig x) ≠ 0 ∧
      inc (x (P.z i)) = g.val (P.sprig x) / f.val (P.sprig x) := by
  refine ⟨W.draw r (P.numer i),W.draw r (C P.Δ), fun x hx _ => ?_⟩
  have ne := inc_ne.mpr (hc _ (open_ready h hx hr).2)
  rw [open_val h hx,open_val h hx,read,map_C,eval_C]
  refine ⟨ne,(eq_div_iff ne).mpr ?_⟩
  change inc (x.hom _) * _ = _
  rw [AlgHom.comp_apply,mul_comm,← map_mul,← map_mul,h.rat]; rfl

lemma lift (h : P.Works) (hr : 0 < r) (hc : W.Clear P r)
    (a) (ha : (W.coat P r).deck.Has a) (v) (hv : W.At r a.y v) :
    ∃ x, W.Open P r x ∧ P.sprig x = a ∧ valOf P x = v := by
  have : IsIntegrallyClosed (unitBall F.K) :=
    inferInstanceAs (IsIntegrallyClosed (integers F.K))
  obtain ⟨y,H⟩ := a
  obtain ⟨hy,root,sm,-⟩ := (has_iff _).mp ha
  let z : unitBall F.K := ⟨H,sm.le⟩
  have fit := hv.fit hr hy
  have eq : (P.χ.map v.toRingHom).IsRoot z := by
    have ez := hv.val P.χ z
    exact (map_eq_zero_iff inc Subtype.val_injective).mp (ez.symm.trans root)
  obtain ⟨x₀,cl,base,hz⟩ := (h.lift v
    (fun j => (ball_mem _).mpr (fit.deep j).2)
    (hc v fit) z ((ball_mem _).mpr sm) eq).exists
  let x : D.R ⟶ F.ring := CommAlgCat.ofHom x₀
  have cx j : x₀ (P.coords j) = v (MvPolynomial.X j) := by
    rw [← base, AlgHom.comp_apply, base_X]
  have sprig : P.sprig x = ⟨y,H⟩ := by
    refine mk_eq ?_ (congrArg Subtype.val hz)
    exact funext fun i => (congrArg Subtype.val (cx _)).trans (hv.right i)
  refine ⟨x,⟨cl,?_,?_,sprig.symm ▸ hy⟩,sprig,base⟩
  · have : x₀ P.t = W.L.s := (cx none).trans hv.none
    change x₀ D.t = _
    rw [← h.pow_t, map_pow, this]
  · intro i
    have : x₀ (P.w i) = W.w r i := (cx _).trans (hv.left i)
    change x₀ (D.w i) = W.w r i ^ P.q
    rw [← h.pow_w,map_pow,this]
where
  mk_eq {a : Node d F.K} {y t} (e : a.y = y) (f : a.t = t) : a = ⟨y,t⟩ := by rw [← e, ← f]

lemma bound (h : P.Works) (hr : 0 < r) (hc : W.Clear P r)
    (no : ¬ Nonempty (Pack P W.L r (P.cost+1))) (y) (s : Finset F.K)
    (hs : ∀ t ∈ s, (W.coat P r).deck.Has ⟨y,t⟩) :
    s.card ≤ P.cost := by
  by_contra! many
  obtain ⟨e⟩ : Nonempty (Fin (P.cost+1) ↪ s) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,Fintype.card_coe]; exact many)
  have has i := hs _ (e i).property
  obtain ⟨v,hv⟩ := W.val_exists hr (has 0).1
  choose x hx sprig base using fun i => lift h hr hc _ (has i) v hv
  refine no ⟨⟨v,hv.fit hr (has 0).1,x,fun i => (hx i).1,base,?_,?_⟩⟩
  · intro i
    apply (retains_iff h (hx i)).mp
    rw [Relay.Retains, sprig]
    exact has i
  · intro i j hij
    have eq k : inc (x k P.h) = (e k).val := congrArg Node.t (sprig k)
    dsimp only at hij
    exact e.injective (Subtype.ext (by rw [← eq, ← eq,hij]))

lemma wears [Finite ι] (W : Weave F ι d) (h : P.Works) :
    P.Wears (W.coat P) (W.L.s ^ P.q) where
  good := by
    filter_upwards [self_mem_nhdsWithin,W.L.avoid h.ne,paid W.L h] with r hr hc no
    refine ⟨?_,rfl,⟨band_open _ _,h.monic.map _,sep h hr hc,?_⟩,rfl,?_,coord h hr hc⟩
    · intro i
      exact (small_pow ..).mpr (small_of_depth ((pow_pos hr _).trans (W.slot hr i).1)).2
    · intro y s hs
      change _ ≤ (P.cost : ℝ)
      exact_mod_cast bound h hr hc no y s hs
    · intro a ha
      obtain ⟨v,hv⟩ := W.val_exists hr ha.1
      obtain ⟨x,hx,e,-⟩ := lift h hr hc _ ha v hv
      exact ⟨x,hx,e⟩
  chirp {β U} T {r} hr x hx := by
    have ready : ∀ᶠ i in U.f, Ready P W.L (r i) (x i) := by
      filter_upwards [hx,hr.eventually self_mem_nhdsWithin] with i hi hp using open_ready h hi hp
    exact (eventually_congr (hx.mono fun _ hi => retains_iff h hi)).trans (select T h hr ready).1

end Weave
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Retention
