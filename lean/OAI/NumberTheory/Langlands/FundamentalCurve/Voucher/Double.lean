module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Yield
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Readout
import OAI.NumberTheory.Langlands.Sq.SqLength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.TapeKoszul
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics

/-! # Two radices on the raw tape -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

section
variable {D : Ac} [Abel D]

private lemma pull_bound {A B C E : D} {i : Mor A B} {j : Mor A C}
    {a : Mor B E} {b : Mor C E}
    (h : ExactA (bip.lift i j) (bip.desc a (-b))) :
    a.pull b.range ≤ i.range := by
  rintro x ⟨y,hy⟩
  have hx : bip.pair x y ∈ (bip.lift i j).range := by
    rw [h.range]
    change (bip.desc a (-b)) (bip.pair x y) = 0
    simp [hy]
  obtain ⟨z,hz⟩ := hx
  exact ⟨z,by simpa using congrArg (fun u => bip.fst.act u) hz⟩

variable [Measured D]

private lemma mono_size {A B : D} {a : Mor A B} (h : a.Monic) (U) :
    rk (a.push U) = rk U := (len D).sb_push_monic h _

private lemma square_two {A B C E F H I : D}
    {p : Sq A E} {q : Sq B F} {r : Sq C H}
    {a : Mor A C} {b : Mor B C} {i : Mor E H} {j : Mor F H}
    (h : p.Square r a i) (g : q.Square r b j) (ma : a.Monic) (mb : b.Monic)
    {d : Mor I A} (md : d.Monic) (hd : a.pull b.range ≤ d.range) :
    len D H - rk (i.range ⊔ j.range) ≤
      rk r.hi - rk p.hi - rk q.hi + rk (d.pull p.hi) := by
  have e : a.push p.hi ⊔ b.push q.hi ≤ r.pull (i.range ⊔ j.range) := by
    rw [Sq.pull_sup, ← Mor.push_top, ← Mor.push_top, h.pull_push, g.pull_push]
    exact sup_le_sup le_sup_left le_sup_left
  have k : rk (a.push p.hi ⊓ b.push q.hi) ≤ rk (d.pull p.hi) := by
    rw [← Mor.push_inf_pull, mono_size ma, ← mono_size md (d.pull p.hi), Mor.push_pull]
    exact rk_mono (inf_le_inf le_rfl ((Mor.pull_mono _ (Mor.push_le_range ..)).trans hd))
  have l := rk_mono e
  rw [r.rk_pull] at l
  have u := rk_sup_add_rk_inf (a.push p.hi) (b.push q.hi)
  rw [mono_size ma,mono_size mb] at u
  linarith [r.rk_hi]

end

namespace Cert

open CategoryTheory.Langlands

variable {k : Kit l m}
variable {X Y : m.H.Bundle}
variable (q : Cert k X)
variable {w u v : ℝ} {f g : Profile G} {p : Nat.Primes}

abbrev hrad (p) (u w) := (q.paper u).map (q.paper w) (q.radT p u w)

private lemma arrow (hp : p ∈ t.uses) (hu : 0 ≤ u) (h : u ≤ w) :
    (q.roll u).gen.Square (q.roll w).gen (q.C.gen ◁ₐ t.radTG p u w) (q.hrad p u w) := by
  have j := (q.square_radT hp hu h).gen
  rw [fiberLeft] at j
  exact j

private lemma mono (hp : p ∈ t.uses) (hu : 0 ≤ u) (h : u ≤ w) :
    (q.C.gen ◁ₐ t.radTG p u w).Monic :=
  (tLeft_exact _).map_monic (k.tape.radTG_monic hp hu h)

lemma two {p'} (hp : p ∈ t.uses) (hp' : p' ∈ t.uses) (ne : p ≠ p') {b}
    (hb : 0 ≤ b) (hu : b ≤ u) (hv : b ≤ v) (e : u - b = w - v) :
    (q.paper w).rank - rk ((q.hrad p u w).range ⊔ (q.hrad p' v w).range) ≤
      q.here.M.dNeg (-b) := by
  have a : u ≤ w := by linarith
  have a' : v ≤ w := by linarith
  have h := pull_bound (k.tape.radT_koszul hp' hp ne.symm hb hu hv e).exact
  have h' := (t.T u).monotone_fiber h
  rw [(t.T u).fiber_pull (t.T w),(t.T v).fiber_range,(t.T b).fiber_range] at h'
  have hl := (tLeft q.C.gen).sub_mono h'
  rw [(tLeft_exact _).sub_pull,(tLeft_exact _).sub_range,(tLeft_exact _).sub_range] at hl
  have un := hb.trans hu
  have vn := hb.trans hv
  refine (square_two (q.arrow hp un a) (q.arrow hp' vn a')
    (q.mono hp un a) (q.mono hp' vn a') (q.mono hp' hb hu) hl).trans ?_
  have pull := q.radT_sec hp' hb hu ⊤
  rw [fiberLeft] at pull
  rw [q.roll_hi un,q.roll_hi vn,q.roll_hi (un.trans a),pull,q.rk_top hb,q.rk_top un,
    q.rk_top vn,q.rk_top (un.trans a)]
  have cap x := sub_eq_iff_eq_add.mp (q.here.M.capacity_sub_chi x)
  rw [cap,cap,cap,cap]
  have lin := congrArg (· * R.rk q.here.M.obj) e
  unfold Arith.chi
  linarith [q.here.M.dNeg_monotone (neg_le_neg a), q.here.M.dNeg_nonneg (-v)]

end Cert
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
