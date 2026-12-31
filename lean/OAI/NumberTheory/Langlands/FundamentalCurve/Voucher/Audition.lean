module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Session
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Pulse
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Double
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Loc

/-! # Testing tape radices, sharpness and periods -/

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

open Filter Topology
variable {I : Type} {U : UFrame I} {k : Kit l m} {B : Batch I k}
variable {T : Arith} {Q : PrimePlaces T} {a : Passage U (fun _ => R) T}

private lemma desc_iso {X Y Z : T.Bundle}
    (f : Mor X.obj Z.obj) (g : Mor Y.obj Z.obj)
    (size : X.rank + Y.rank = Z.rank)
    (deg : X.deg + Y.deg = Z.deg)
    (top : Z.rank - rk ((X.map Z f).range ⊔ (Y.map Z g).range) ≤ 0) :
    (bip.desc f g).IsIso := by
  have eq : (X.bip Y).rank = Z.rank := (T.rank_bip ..).trans size
  have e : ((X.bip Y).map Z (bip.desc f g)).Epic := by
    rw [Bundle.map_desc,Mor.epic_iff_range,bip.range_desc]
    apply eq_of_le_of_rk_ge le_top
    rw [Sb.rk_top]
    exact sub_nonpos.mp top
  apply T.isIso_of_deg
  · exact (Bundle.monic_map_iff (X.bip Y) Z _).mp
      ((len_faithful _).monic_of_rk (((len _).rk_epic e).trans eq.symm))
  · rw [Bundle.rank_eq_rk,Bundle.rank_eq_rk] at eq
    exact eq
  · rw [T.deg_bip]
    exact deg.ge

namespace Session

variable (s : Session B a Q)
variable {p q : Nat.Primes} {u v w : ℝ} {A C D : Box L}
variable [GoodModelAPI]

private lemma obs (p u w) :
    (s.road w).Cut (fun i => ((B.q i).hrad p (B.b i+u) (B.b i+w)).range)
      (s.tape.radTG p u w).range :=
  ((s.road u).GenMor_mor (s.road w) (fun i => (B.q i).radT p _ _)).range

lemma two (hp : p ∈ t.uses) (hq : q ∈ t.uses) (ne : p ≠ q)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : u + v = w) :
    (bip.desc (s.tape.radT p u w) (s.tape.radT q v w)).IsIso := by
  apply desc_iso (X := s.tape.T u) (Y := s.tape.T v) (Z := s.tape.T w)
  · rw [s.tape_size hu,s.tape_size hv,s.tape_size (w := w) (by linarith),hw]
  · rw [(s.tape_neutral _).deg,(s.tape_neutral _).deg,(s.tape_neutral _).deg,add_zero]
  apply le_of_tendsto_of_tendsto ((s.bare w).rank.sub
    (((s.obs p u w).sup (s.obs q v w)).tendsto_rk)) s.error
  filter_upwards [s.tall.eventually (eventually_ge_atTop 0)] with i hi
  exact (B.q i).two hp hq ne hi (by linarith) (by linarith) (by linarith)

/-- Period in kernel form. -/
lemma chime (hp : p ∈ t.uses) (c : Chime L p) (x y : ℝ) :
    c.s.inf (fun i => ((Q.reduce p x y).map (s.tape.ev (c.box i) c.span)).ker) = ⊥ := by
  have h := (s.bare c.span).signal_transfer (s.window p) x y c.s
    (fun i => s.shell (c.box i) c.span) _ _ (fun i => s.ev (c.box i) c.span)
  suffices width x y * c.span ≤
      signal c.s (fun i => (Q.reduce p x y).map (s.tape.ev (c.box i) c.span)) by
    apply Eq.symm (eq_of_le_of_rk_ge bot_le ?_)
    rw [signal_eq,Place.deg_reduce,s.places.weight hp,one_mul, ← Bundle.rank_eq_rk,
      s.tape_size c.span_pos.le] at this
    rw [rk_sb_bot]
    exact sub_nonneg.mp (by linarith)
  apply le_of_tendsto ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Iio c.span))).const_mul _)
  filter_upwards [Ioo_mem_nhdsLT c.span_pos] with u hu
  have i := (s.rank.sub (s.error.div_const (c.span-u))).const_mul (width x y * u)
  rw [zero_div,sub_zero,mul_one] at i
  refine le_of_tendsto_of_tendsto i h ?_
  filter_upwards [s.tall.eventually (eventually_ge_atTop 0)] with i hi
  exact (B.q i).audible c hp hi hu.1 hu.2 x y

lemma lower (A : Box L) (hp : p ∈ t.uses) (hu : u ≤ w) :
    (Q.place p).VanishesTo (s.tape.radS p A u w) (A.lowerDepth p (w-u)) := by
  apply (s.radS p A u w).vanishes (s.window p)
  apply Eventually.of_forall
  intro i
  rw [← add_sub_add_left_eq_sub w u (B.b i)]
  exact (B.q i).vanishes A hp (by linarith)

lemma sharp [HaveTapeDepth] (A : Box L) (hp : p ∈ t.uses) (hu : u ≤ w) :
    (Q.place p).Sharp (s.tape.radS p A u w) := by
  let d := A.upperDepth p (w-u)
  have hd : 0 ≤ d := A.upperDepth_nonneg p (sub_nonneg.mpr hu)
  have raw (i) : (B.wall A u i).rank = (B.wall A w i).rank :=
    (Cert.rank A _ k).trans (Cert.rank A _ k).symm
  constructor
  · have e := (s.radS p A u w).epic (Eventually.of_forall fun i =>
      (len_faithful _).epic_of_rk (((len _).rk_monic
        ((Bundle.monic_map_iff ..).mpr
          ((B.q i).rad_monic (k.box ..) hp (by linarith)))).trans (raw i)))
    have eq := (s.wall_size A u).trans (s.wall_size A w).symm
    have mo := (Bundle.monic_map_iff ..).mp
      ((len_faithful _).monic_of_rk (((len _).rk_epic e).trans eq.symm))
    have m' := T.exact.map_monic mo
    rw [Bundle.rank_eq_rk,Bundle.rank_eq_rk] at eq
    exact m'.isIso ((len_faithful _).epic_of_rk (((len _).rk_monic m').trans eq))
  · intro ε he
    refine ⟨0,d,hd, lt_add_of_le_of_pos ?_ he⟩
    refine (s.fair A hu).trans (le_of_tendsto_of_tendsto'
      ((s.wall_deg A w).sub (s.wall_deg A u))
      ((s.radS p A u w).loss (s.window p) 0 d) ?_)
    intro i
    have r := raw i
    rw [Bundle.rank_eq_rk,Bundle.rank_eq_rk] at r
    apply ge_of_eq
    apply Place.Backs.captures _ hd r
    dsimp [d]
    rw [← add_sub_add_left_eq_sub w u (B.b i)]
    exact (B.q i).backs A hp (by linarith)

end Session
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
