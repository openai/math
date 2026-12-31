module

public import OAI.NumberTheory.Langlands.PrimeBasic
public import OAI.NumberTheory.Langlands.Signal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Joint
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Kit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Cuff
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.Partition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PlacesGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab
import OAI.NumberTheory.Langlands.FundamentalCurve.SeedDegree
import OAI.NumberTheory.Langlands.Sb.BoxPlusRank

/-! # Period assemblies -/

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

lemma _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Joint.map_exact {C D : Ac} [Abel C] [Abel D] {F : AF C D}
    {ι : Type*} {s : Finset ι} {X : C} {Y : ι → C} {f : ∀ i, Mor X (Y i)}
    (h : Joint s f) (he : F.Exact) :
    Joint s (fun i => F.map (f i)) := by
  intro i hi
  obtain ⟨U,p,m⟩ := h i hi
  refine ⟨F.sub U, ?_, ?_⟩
  · rw [← he.sub_push,p,F.sub_top]
  · intro j hj ne
    rw [← he.sub_ker]
    exact F.sub_mono (m j hj ne)

omit [R.Ambient] in
private lemma tensor_rank (A B : R.Bundle) : (A.tensor B).rank = A.rank * B.rank :=
  R.rank_tensor ..

structure Chime (L : ℝ) (p : Nat.Primes) where
  s : Finset (FBand L)
  x : ℝ
  y : ℝ
  part : FBand.Partition s x y
  len : y - x = logPrime p
  h : ℝ
  pos : 0 < h

namespace Chime

open CategoryTheory.Langlands

variable {p : Nat.Primes} (c : Chime L p)

def span := c.h * logPrime p

lemma span_pos : 0 < c.span := mul_pos c.pos (logPrime_pos _)

def box (I : FBand L) : Box L := ⟨I,c.h,c.pos⟩

lemma sum_mass : ∑ I ∈ c.s, (c.box I).mass = c.span := by
  simp only [box,Box.mass, ← Finset.mul_sum,c.part.sum_len,c.len,span]

def resize {u : ℝ} (hu : 0 < u) : Chime L p :=
  { c with h := u / logPrime p, pos := div_pos hu (logPrime_pos _) }

lemma resize_span {u} (hu : 0 < u) : (c.resize hu).span = u :=
  div_mul_cancel₀ _ (logPrime_pos _).ne'

lemma resize_box {u} (hu : 0 < u) (h : u ≤ c.span) (I) :
    (c.resize hu).box I ≤ c.box I :=
  ⟨le_rfl,(div_le_iff₀ (logPrime_pos _)).mpr h⟩

def cloud : Profile G := Profile.slab c.x c.y c.h

lemma mass : (c.cloud (G := G)).mass = c.span := by
  rw [cloud,Profile.mass_slab,c.len,max_eq_left (logPrime_pos _).le,max_eq_left c.pos.le]
  exact mul_comm ..

omit [BorelSpace G] in
lemma le_cloud {I} (hi : I ∈ c.s) : (c.box I).profile ≤ c.cloud (G := G) := by
  rw [cloud, ← c.part.sup_slab c.pos]
  exact Finset.le_sup (f := fun i => (c.box i).profile (G := G)) hi

variable (t)

abbrev pulse (C : R.Bundle) (w a b) (I) :
    Mor (P.reduce p a b (C.tensor (t.T w)).obj)
      (P.reduce p a b (C.tensor (t.S (c.box I) w)).obj) :=
  (P.reduce p a b).map (C.obj ◁ₐ t.ev (c.box I) w)

variable {t}

variable (k : Kit l m)
include k
variable (hp : p ∈ t.uses) (C : R.Bundle) {w : ℝ} (hw : c.span ≤ w)
include hp hw

lemma joint (a b) : Joint c.s (c.pulse t C w a b) := by
  have h := k.tape.periodR_joint hp c.pos c.part c.len hw a b
  apply (h.map_exact (R.exact_left C.obj)).transport
    ((P.place p).linkIso a b C _).inv (fun i => ((P.place p).linkIso a b C _).inv)
    (fun _ _ => IsoA.inv_epic _)
  intro i _
  unfold pulse
  rw [← Place.link_map,Place.link]
  erw [← Mor.seq_assoc,IsoA.inv_hom,Mor.aid_seq]
  rfl

omit hw in
lemma size (a b) : R.deg (P.reduce p a b C.obj) = width a b * C.rank := by
  rw [← rk_sb_top,k.tape.places.rk_top hp,Sb.rk_top]
  rfl

lemma audible (a b) :
    signal c.s (c.pulse t C w a b) = width a b * (C.rank * c.span) := by
  have u := Joint.degree c.s (c.pulse t C w a b)
  rw [signal_eq,rk_sb,le_antisymm u.1 (u.2.mp (c.joint k hp C hw a b))]
  simp only [size k hp,tensor_rank,k.tape.rankS,k.mult,one_mul,← Finset.mul_sum,
    c.sum_mass]

local notation "D" => Port.D (Port.tape (L := L)) l w c.cloud C

omit hp in
lemma quiet :
    rk (⊤ : (C.tensor (t.T w)).Cut) - rk D ≤ C.rank * c.span := by
  have h := k.label.kernel_laws k.tape (c.span_pos.le.trans hw)
  have e := h.gap_le 0 c.cloud
  rw [h.zero,gap,top_inf_eq,Sb.rk_top,tsub_zero,mass,k.mult,one_mul] at e
  rw [Sb.rk_top,Port.D,Sb.rk_tLeft_sub]
  change (C.tensor _).rank - C.rank * _ ≤ _
  rw [tensor_rank,← mul_sub]
  exact mul_le_mul_of_nonneg_left e (R.rank_nonneg _)

lemma mute (a b) :
    P.sp p a b (C.tensor (t.T w)) D = c.s.inf fun i => (c.pulse t C w a b i).ker := by
  apply eq_of_le_of_rk_ge
  · apply Finset.le_inf
    intro i hi
    rw [← Mor.pull_bot,← Mor.push_le_iff,← k.tape.places.sp_bot hp]
    apply k.tape.places.push_sp_le hp
    rw [Mor.push_le_iff,Mor.pull_bot,fiberLeft]
    have h0 := c.span_pos.le.trans hw
    have h := (k.label.kernel_laws k.tape h0).anti (c.le_cloud hi)
    rw [k.label.kernel_profile k.tape h0] at h
    have z := (tLeft C.gen).sub_mono h
    rw [(tLeft_exact _).sub_ker] at z
    exact z
  · rw [← sub_le_sub_iff_left (rk (⊤ : Sb (P.reduce p a b (C.tensor (t.T w)).obj))),
      k.tape.places.codim_sp hp, rk_sb_top, ← signal_eq,c.audible k hp C hw]
    exact mul_le_mul_of_nonneg_left (c.quiet k C hw) (le_max_right ..)


lemma audible_part (Y : C.Cut) (hy : m.sample.Code C Y) {u} (hu : SlopeLower C Y u)
    (le : c.span ≤ w + u) (a b) :
    gap (P.sp p a b (C.tensor (t.T w)) ((jetSource l).sections m.sample w C Y))
      (c.s.inf fun i => (c.pulse t C w a b i).ker) =
      width a b * c.span * rk Y := by
  rw [← c.mute k hp C hw, gap_eq]
  have := k.tape.places.spec hp
  have fits : (Port.tape (L := L)).Fits w (c.cloud (G := G)) := by
    simpa only [Port.fits_tape,mass]
  have e := (k.spec.places fits hy.core (P.spec p)).eval hy hu (c.span_pos.le.trans hw)
    (by rwa [mass]) a b
  have ev : Port.tape.ev t w = aid _ := rfl
  rw [ev] at e
  erw [show C.obj ◁ₐ aid (t.T w).obj = aid _ from (tLeft C.obj).map_aid _,
    AF.map_aid,Mor.aid_push] at e
  erw [e]
  rw [k.tape.places.rk_sp hp,k.tape.places.rk_sp hp,(k.spec.lift fits).rank hy.core,
    k.mult,mass]
  ring

end Chime
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
