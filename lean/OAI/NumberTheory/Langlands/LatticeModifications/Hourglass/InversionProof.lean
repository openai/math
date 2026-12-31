module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Inversion
import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Registrar.Layer
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Postage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules
import OAI.NumberTheory.Langlands.ULPlan.Transfers.TotalTransfers

/-!
# Hourglass: proof of inversion

When looking through a family of vertices `P`, give ourselves room to form
all matrices and composites from them, still over batches of controlled
weight and terms. We work in the additive category of all such batches.
Then one `MX` presents a whole cube differential, and rank comparisons on
single rectangular matrices suffice.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

namespace Vault

open Filter Supply PIT
open scoped Ac Topology

set_option autoImplicit false

variable {I : Type} {M : Machine I}

/-! ## Matrix presentations -/

section
variable {J : Type} (P : J → Batch M.N)

/-- A batch within Tick tests, with a weight bound for each cap. -/
structure Tray where
  p : Batch M.N
  cap : ℝ → ℝ
  safe {i : I} {t : Tick M i} {c : ℝ} :
    (∀ j, t.Fits (P j i) ∧ weight M (P j) i ≤ c) →
    t.Fits (p i) ∧ wt M i (p i) ≤ cap c

private lemma wt_plus (i : I) (p r : Pkt (M.N i) Grade) :
    wt M i (p.plus r) = wt M i p + wt M i r :=
  Fintype.sum_sum_type _

@[implicit_reducible]
def nil : Tray P where
  p _ := Pkt.zero _ _
  cap _ := 0
  safe _ := by
    refine ⟨⟨(fun j => Empty.elim j), (fun j => Empty.elim j)⟩, ?_⟩
    apply le_of_eq
    exact Finset.sum_eq_zero (fun j => Empty.elim j)

@[implicit_reducible]
def combine (x y : Tray P) : Tray P where
  p := x.p.plus y.p
  cap c := x.cap c + y.cap c
  safe H := by
    obtain ⟨a, u⟩ := x.safe H
    obtain ⟨b, v⟩ := y.safe H
    refine ⟨⟨?_, ?_⟩, (wt_plus ..).trans_le (add_le_add u v)⟩
    · rintro (j | j)
      · exact a.dom j
      · exact b.dom j
    · rintro (j | j)
      · exact a.deg j
      · exact b.deg j

@[implicit_reducible]
def cat : Ac where
  Carrier := Tray P
  Hom x y := MX M x.p y.p
  id _ := MX.id _ _
  seq := MX.seq
  id_seq := MX.id_seq
  seq_id := MX.seq_id
  seq_assoc := MX.assoc
  add_seq := MX.add_seq
  seq_add := MX.seq_add
  zero := nil P
  id_zero := MX.ext fun _ _ => Mat.ext fun j => Empty.elim j
  plus := combine P
  fst := fun _ _ => Mat.fst _ _ _ _
  snd := fun _ _ => Mat.snd _ _ _ _
  inl := fun _ _ => Mat.inl _ _ _ _
  inr := fun _ _ => Mat.inr _ _ _ _
  inl_fst _ _ := MX.ext fun _ _ => Mat.inl_fst ..
  inl_snd _ _ := MX.ext fun _ _ => Mat.inl_snd ..
  inr_fst _ _ := MX.ext fun _ _ => Mat.inr_fst ..
  inr_snd _ _ := MX.ext fun _ _ => Mat.inr_snd ..
  total _ _ := MX.ext fun _ _ => Mat.plus_total ..

@[implicit_reducible]
def slot (j : J) : cat P := (⟨P j, id, fun H => H j⟩ : Tray P)

end

/-!
## Comparing ranks

The caps for the trays work at all precisions since they depend only on
the vertex cap, not on the yearly tick.
-/

open Shuttle

private theorem squeeze {f g : I → ℝ} {x y c k : ℝ} {l : Filter I} [l.NeBot]
    (F : Tendsto f l (𝓝 x)) (G : Tendsto g l (𝓝 y))
    (h : ∀ e, 0 < e → e ≤ 1 → ∀ᶠ i in l, |f i - g i| ≤ 100 * e * (c+1) * k) : x = y := by
  have h0 : Tendsto (fun e : ℝ => 100 * e * (c+1) * k) (𝓝[>] 0) (𝓝 0) := by
    have t : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((t.const_mul 100).mul_const (c+1)).mul_const k
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine ge_of_tendsto h0 ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with e he
  exact le_of_tendsto (F.sub G).abs (h e he.1 he.2)

variable [Sweep] {U : UFrame I} {v : Viewer M} {J : Type} {P : J → Batch M.N}
  {q : Bool → Batch M.N} (w : Winds U v P q)

include w in
theorem ok (a : Bool) (x : Tray P) : CardOK U v ((q a).mul x.p) := by
  obtain ⟨c, hc, h⟩ := w
  refine ⟨2 * (c+1) * x.cap c, ?_⟩
  filter_upwards [h 1 one_pos] with i ⟨t, h, H, A⟩
  have h0 : 0 ≤ c := zero_le_one.trans hc
  have r := (v.lamp i).eye.len_eval (M.value ((q a).mul x.p) i)
  rw [h.lamp.scale, one_mul] at r
  refine r.trans_le ?_
  have s := Sweep.ok hc one_pos le_rfl h A
  exact (s.bound a (x.safe H).1).trans (mul_le_mul_of_nonneg_left (x.safe H).2 (by positivity))

variable [Serre.Available.{0}]

abbrev room (U : UFrame I) (v : Viewer M) : Ac :=
  (U.ranked fun i => (v.lamp i).H.C).cat

/-- Reading in one of the contexts. -/
@[implicit_reducible]
def read (w : Winds U v P q) (a : Bool) : AF (cat P) (room U v) where
  obj x := card U v ((q a).mul (Tray.p x))
  map f := postmark U v (MX.wl (q a) f)
  map_aid x := by
    change postmark _ _ (MX.wl _ (MX.id _ _)) = _
    rw [MX.wl_id]
    exact postmark_id (ok w a x)
  map_seq {x y z} f g := by
    change postmark _ _ (MX.wl _ (MX.seq _ _)) = _
    erw [MX.wl_seq]
    exact postmark_seq (ok w a x) (ok w a y) (ok w a z) _ _
  map_add {x y} f g := by
    change MX M (Tray.p x) (Tray.p y) at f g
    change postmark _ _ (MX.wl _ (f + g)) = _
    rw [MX.wl_add]
    exact postmark_add ..

theorem turn {x y : cat P} (f : Mor x y) :
    (len _).rk ((read w false).map f) = (len _).rk ((read w true).map f) := by
  change Tray P at x y
  change MX M x.p y.p at f
  have tends (a : Bool) :
      Tendsto (fun i => (len _).rk (v.map (f.wl (q a)) i)) U.f
        (𝓝 ((len _).rk ((read w a).map (X := x) (Y := y) f))) :=
    (U.ranked_transfers _).totalMap _ _ (ok w a x) (ok w a y) _
  obtain ⟨c, hc, h⟩ := show Winds U v P q from w
  refine squeeze (c := c) (k := x.cap c + y.cap c) (tends false) (tends true) ?_
  intro e e0 e1
  filter_upwards [h e e0] with i ⟨t, h, H, A⟩
  have r := (Sweep.ok hc e0 e1 h A).diff (f.val i (v.mask i)) (x.safe H).1 (y.safe H).1
  simp only [Bench.Eye.cost, h.lamp.scale, div_one] at r
  have h0 : 0 ≤ c := zero_le_one.trans hc
  exact r.trans (mul_le_mul_of_nonneg_left (add_le_add (x.safe H).2 (y.safe H).2) (by positivity))

end Vault

open Vault

/-- Top of the hourglass: passing from rectangular-matrix comparisons at each
year to cube comparisons on the reading. -/
public theorem inversion [Sweep] : Inversion where
  test U v _ z X w := by
    let P := fun i => (X.obj i).box
    exact ⟨fun a i => ok w a (slot P i),
      forall_congr' fun k =>
        (Registrar.layer (slot P) (fun _ _ g => X.map g.le)
          (read w false) (read w true) (turn w) k).symm⟩
