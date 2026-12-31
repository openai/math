module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Program
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.TapeSignal
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Sight
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Admit

/-!
# One step of recovery: the inner stripe

In an early matched batch of layouts, for one position in the passive frame.
Recover the corresponding passive line on the suffix, at the
base-orbit sheet.

-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

lemma sense_readKernel {P : Pad} {I : Tags} (R : Subpack P I) (n i) :
    scan (pack R) n i = readKernel (P.κ n) (R n i) := sense_coset ..

variable {S : Spindle} {d : Dial} {t : Tape S d} {b : Run}
variable {T : Tube.{0}}

namespace Program
variable (p : Program t b)

/-- Recovery data sequence for one passive frame index. -/
structure Key where
  target : ℕ → S.v → S.L
  recs (n) : (p.calls n).Recovery (t n).hi.tail p.k
    (S.c.base ^ (t n).p * Calls.slack (d.n n)) p.h S.v (target n)

namespace Key

open ArithmeticGeometry.Langlands

variable {p} (k : p.Key)

def base : b.High := fun n => (k.recs n).base
def side (j : Lines p.h) : b.High := fun n => (k.recs n).side j

abbrev I := b.O k.base
abbrev path (j) : Route (b.H (k.side j)) k.I :=
  fun n x => (k.recs n).link j (b.orb _ n x)

lemma arrow {X : Early T t.pad b} (hm : X.Matched) (j) :
    X.Arrow (X.high (k.side j)) (X.orbit k.base) (k.path j) :=
  hm _ _ (fun n => (k.recs n).critical j) (fun n => (k.recs n).critical_base)
    _ (fun n => (k.recs n).matching j)

def lane : Subpack t.pad k.I :=
  fun n o => (t n).lane ((k.recs n).u o)

def cog (n) (o : k.I n) : (t n).Cog p.h where
  a := p.proj k.base n o
  prim := (p.ok n).basic.primitive ..
  active := p.proj_active ..
  offset := (k.recs n).offset o
  D := (k.recs n).D o
  surj := (k.recs n).surjective o

lemma core_lane (n o) : (k.cog n o).core ≤ k.lane n o :=
  (k.cog n o).core_lane ((k.recs n).factors o)

lemma lane_base : pack k.lane ≤ blanket t.base :=
  fun n _ _ hx => (t n).lane_base _ hx

lemma cheap (j) : p.radius (k.side j) ≤ t.wide :=
  fun n => ((k.recs n).sharp j).trans ((t n).wide_le _)

lemma basis (n o) :
    ∃ g : Lines p.h → Lines p.h → S.L, ApproxBasis g p.k ∧
      ∀ j x, k.path j n x = o → ∃ y, Fits p.k (g j) (withOne y) ∧
        (k.cog n o).Match (p.row (k.side j) n x) y := by
  obtain ⟨g,hg,h⟩ := (k.recs n).approx o
  refine ⟨g,hg,fun j x hx => ?_⟩
  obtain ⟨y,hy,h⟩ := h j x hx
  refine ⟨y,hy,?_,h⟩
  rw [p.projected, ← hx]
  exact (k.recs n).same ..

abbrev stripe (n o) := (k.cog n o).stripe (d.κ n)

def full : Read t.paper k.I := fun n o => (k.stripe n o).full

lemma plays :
    ∃ L, Concert S.L .line k.path (signal t.base) k.full L ∧
      ∀ j, Hides (L j) (t.crate (p.row (k.side j)) t.wide ⊓ blanket t.base) := by
  choose g hg h using k.basis
  choose y hy hm using fun n j x => h n _ j x rfl
  refine ⟨fun j n x => (k.stripe n (k.path j n x)).line (withOne (y n j x)), ?_, fun j => ?_⟩
  · refine ⟨p.k, fun n => (t n).s, fun n => (p.ok n).suffix_depth, fun n o => ?_⟩
    refine ⟨k.stripe n o, (sense_readKernel (plain t.base) n o).symm,
      rfl, g n o, hg n o, ?_⟩
    rintro j x rfl
    exact ⟨_,hy n j x,rfl⟩
  · exact t.hides_of_seen fun n x => (k.cog n _).line_seen _ _ (hm n j x)

lemma plays_full :
    ∃ A, Hides k.full A ∧ A ≤ pack k.lane := by
  choose A ha h using fun n o => (k.cog n o).full_seen (d.n n) (d.κ n)
  exact ⟨A,t.hides_of_seen h, fun n o _ hx => k.core_lane _ _ (ha n o hx)⟩

lemma unlock {X : Early T t.pad b} (matchings : X.Matched)
    {z : Pt T} {a : ℕ} {ρ : H}
    (hz : (t.fee a).Funded (X.mid k.base) z ρ)
    (high : ∀ h, p.radius h ≤ t.wide → (t.fee a).Admits (X.hi h) z ρ
      (t.crate (p.row h) t.wide ⊓ blanket t.base) 1) :
    (t.fee a).Admits (X.mid k.base) z ρ (pack k.lane) p.recLines := by
  obtain ⟨L,hL,h⟩ := k.plays
  obtain ⟨A,hA,hle⟩ := k.plays_full
  have ha := Fee.listen (F := t.fee a) X.framed (k.arrow matchings) hz.bd hL hA
    (hle.trans k.lane_base) Nat.one_pos (fun j => ⟨_,h j,high _ (k.cheap j)⟩)
  rw [mul_one] at ha
  exact ha.larger hz hle (good_pack _) k.lane_base

end Key
end Program

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

end

/-!
# Issuing for the late phases

At critical matching:
* recover passive suffix information, so the inner kernel is admitted;
* thus box admissions persist when intersecting with the inner kernel;
* remove passive coordinates from the box tests;
* consequently coarsen from vertex sheets to orbit sheets.

For the recovery we used an inner stripe to read one passive line (Lockpick).
Now use the outer stripe to read all variables.

-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

variable {S : Spindle} {d : Dial} {t : Tape S d} {b : Run}
variable {T : Tube.{0}} {X : Early T t.pad b}
variable {p : Program t b} {z : Pt T} {a : ℕ} {ρ : H}

namespace Program

lemma ensemble (p : Program t b) :
    ∃ k : S.v → p.Key,
      Concert S.L .line (J := oneTag) (fun _ _ _ => ())
        (signal t.base) (signal t.inner) (fun i => scan (pack (k i).lane)) := by
  choose g hg h using fun n => (p.ok n).recover
  let k (i) : p.Key := ⟨fun n => g n i, fun n => (h n i).some⟩
  refine ⟨k,p.k,fun n => (t n).s,fun n => (p.ok n).suffix_depth,fun n j => ?_⟩
  refine ⟨(t n).outer (d.κ n), (sense_readKernel (plain t.base) n j).symm,
    ((t n).outer_full _).trans (sense_readKernel (plain t.inner) n j).symm,
    g n, hg n, fun i o _ => ?_⟩
  exact ⟨_, ((k i).recs n).fits o,
    ((t n).outer_line ..).trans (sense_readKernel (k i).lane n o).symm⟩

structure Sending (p : Program t b) (X : Early T t.pad b) (z : Pt T) (a : ℕ) (ρ : H) : Prop
    extends p.Ready X z where
  pay : ρ ≤ z ⬝ (t.fee a).due X.root

namespace Sending

variable (s : Sending p X z a ρ)
include s

lemma funded (h) : (t.fee a).Funded (X.hi h) z ρ where
  bd := s.bd
  pay := s.pay.trans_eq (((X.toRoot _).due _).pr' s.bd)
  safe := s.safe h

lemma funded_orbit (h) : (t.fee a).Funded (X.mid h) z ρ :=
  (s.funded h).coarser (X.finer (X.group h))

lemma funded_root : (t.fee a).Funded X.root z ρ :=
  (s.funded p.exists_high.some).coarser (X.toRoot _)

lemma high (h) {r} (hr : p.radius h ≤ r) :
    (t.fee a).Admits (X.hi h) z ρ (t.crate (p.row h) r ⊓ blanket t.base) 1 := by
  have hs := t.soft_crate (p.row h) ((p.radius_nonneg h).trans hr)
  refine ⟨(hs.inf (soft_blanket _)).good, inf_le_right, Nat.one_pos, ?_⟩
  erw [((t.fee a).test_inf (X.hi h) hs ((p.strong h).full _) Nat.one_pos).pr' s.bd,
    one_pt, Nat.cast_one, one_mul]
  exact ((s.funded h).pay.trans (le_add_of_nonneg_left (s.pass h r hr))).trans (pr_add ..)

lemma recover (hm : X.Matched) :
    (t.fee a).Admits X.root z ρ (blanket t.inner) p.coreCost := by
  cases isEmpty_or_nonempty S.v
  · have eq : t.inner = t.base := le_antisymm t.inner_base
      (fun n x hx => ((t n).inner_iff x).mpr ⟨hx,funext (fun i => isEmptyElim i)⟩)
    rw [eq]
    exact s.funded_root.blanket p.coreCost_pos
  · obtain ⟨k,h⟩ := p.ensemble
    have arrows := fun i => X.arrow_center (X.orbit (k i).base)
    have ha := Fee.listen (F := t.fee a) X.framed arrows s.bd h
      (good_blanket _).hides (blanket_mono t.inner_base) p.recLines_pos
      (fun i => ⟨_,(good_pack _).hides,(k i).unlock hm (s.funded_orbit _) (fun h => s.high h)⟩)
    exact ha.mono s.funded_root (le_max_right ..)

lemma orbit (hm : X.Matched) (h) :
    (t.fee a).Admits (X.mid h) z ρ (t.vault (p.shadow h)) p.cost := by
  have hh := s.high h le_rfl
  have hc : (t.fee a).Admits (X.hi h) z ρ (blanket t.inner) _ :=
    (s.recover hm).finer s.bd (X.toRoot (X.high h))
  have ha := hh.inf hc (s.funded h)
    ((t.soft_crate _ (p.radius_nonneg h)).inf (soft_blanket _))
    (soft_blanket _)
  rw [t.vault_base_eq, p.project] at ha
  exact ha.coarser s.bd (X.finer (X.group h))
    (t.soft_vault (p.soft_shadow h)).good (t.vault_base _)

end Sending
end Program

public theorem issuance : Issuance := by
  intro S d t b p T X hm z hz a ρ pay
  have s : p.Sending X z a ρ := ⟨hz,pay⟩
  exact ⟨s.funded_root, s.recover hm, fun h _ => s.funded_orbit h, fun h _ => s.orbit hm h⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
