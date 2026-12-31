module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.CadenceVoice
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio.Song
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Whisper
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Pairing
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Session.ReadRiseSession
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Seed.SeedBasic

/-!
# Proof of Cadence API

Compare any two programs at a good session by playing the masks against
an opposite reading program in localization.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cadence

open scoped Ac
open Oratorio Filter Topology

variable [Serre.Available.{0}] [BUP.Law] [ScopeAPI]
  {v : Venue} {s t : Format} (x : Player v s) (y : Player v t)
  {g : Session x.x y.x} {U : UFrame ℕ} {Q : Batteries v.S}
  {χ : x.base.cat → ℝ} {ψ : y.base.cat → ℝ}
  (h : g.Good) (u : U.f ≤ atTop)
  {p p' : Program x.x.box} {q : Program y.x.box}

public abbrev song (h : g.Good) (u : U.f ≤ atTop) : Song (over U x) (over U y) :=
  ⟨g.pad,g.err,fun n => (h.ok n).toDuplex,
    (Gauge.tends ..).mpr (h.zero.mono_left u)⟩

public abbrev mask (q : Program y.x.box) := fun i =>
  (batch fun _ => q).second ((song x y h u).U i t.box)

include h u

public lemma positive_second (b : Bounded U y ψ) (k : Speaks U g.swap Q ψ q) :
    (over U x).seed.Positive (mask x y h u q) := by
  obtain ⟨_,r,c⟩ := k
  let d := song x y h u
  refine (good _ _ _).positive_second (good _ _ _) (valid r b) d.U d.pos d.rev (fun i => ?_)
  apply r.closed.of_sameSb (c i)

  exact ((Gauge.one U).blur_detector.sub_inj ..).mp
    (((Gauge.one U).blur_sub (pack_coords _)).trans ((Gauge.one U).blur_sub (d.swaps _ _)).symm)

public abbrev length (x : Player v s) (y : Player v t) (g : Session x.x y.x)
    (U : UFrame ℕ) (p : Program x.x.box) (q : Program y.x.box) :=
  (Gauge.one U).bar fun n => p.read q (len v.S) (g.pad n).box

public lemma read (a : Bounded U x χ) (k : Speaks U g Q χ p) (e : Q.ok q.bat)
    {T f} (hf : (over U x).seed.Presents (T := T) (mask x y h u q) f) :
    val U x χ T = length x y g U p q := by
  obtain ⟨_,r,c⟩ := k
  let d := song x y h u
  refine ((valid r a).read (batch fun _ => q) (fun _ => e)
    (fun i => d.U i t.box) (c _) hf).trans ?_
  exact (Gauge.one U).quot
    (((d.coords s.box t.box).second (fun _ => q)).after (fun _ => p))

lemma compare (a : Bounded U x χ) (b : Bounded U y ψ)
    (k : Speaks U g Q χ p) (k' : Speaks U g Q χ p') (j : Speaks U g.swap Q ψ q) :
    length x y g U p q = length x y g U p' q := by
  obtain ⟨_,_,hf⟩ := positive_second x y h u b j
  obtain ⟨_,s,_⟩ := j
  exact (read x y h u a k s.battery hf).symm.trans (read x y h u a k' s.battery hf)


omit h u

omit [Serre.Available.{0}] [BUP.Law] [ScopeAPI] in
lemma length_swap (p : Program x.x.box) (q : Program y.x.box) :
    length x y g U p q = length y x g.swap U q p :=
  (Gauge.one U).congr (.of_forall fun _ => p.read_swap q _ _)

variable [QuantAPI]

lemma result (h : g.Good) : Cadential g where
  programs Q χ hp enough := by
    obtain ⟨_,hr,tr⟩ := h.keeps hp
    obtain ⟨_,b,hb⟩ := enough _ hr.battery
    exact ⟨_, fun U u => speaks_expand U Q (h.zero.mono_left u) hr tr b hb⟩
  anyLimit {Q χ ψ p q U} enough u px py k j := by
    refine h.of_cluster k.one j.one u ?_
    obtain ⟨r,hr,tr⟩ := h.keeps px
    obtain ⟨s,hs,ts⟩ := h.swap.keeps py
    obtain ⟨B,b,hb⟩ := enough _ hr.battery
    obtain ⟨C,c,hc⟩ := enough _ hs.battery
    have a := bounded U hr
    have a' := bounded U hs
    have k' := speaks_expand U Q (h.zero.mono_left u) hr tr b hb
    have j' := speaks_expand U Q (h.swap.zero.mono_left u) hs ts c hc
    suffices e : length x y g U p q = (Gauge.one U).u.std (g.pair χ ψ) by
      simpa [Gauge.one] using ((Gauge.one U).bar_tendsto ..).mp e
    rw [compare x y h u a a' k k' j, length_swap,
      compare y x h.swap u a' a j j' (by simpa using k'),
      ← length_swap x y]
    refine ((Gauge.one U).congr (.of_forall fun n =>
      r.p.expand_read _ (fun _ => by simp [b]) _ (fun _ => by simp [c]) _)).trans ?_

    apply ((Gauge.one U).bar_tendsto ..).mpr
    simpa [Gauge.one, Pad.read] using (h.read_tendsto hr tr hs ts).mono_left u

public theorem api : CadenceAPI where
  vocal := by
    rintro S _ _ _ _ ⟨D,w,i⟩ s x h
    obtain ⟨A,_,a⟩ := h.projects.enhanced
    change A.triCat = D at a
    subst D
    exact vocal (v := ⟨S⟩) ⟨A,w,i,x,h⟩
  cadential := by
    rintro S _ _ _ _ ⟨D,w,i⟩ ⟨E,z,j⟩ s t x y g h
    obtain ⟨A,_,a⟩ := h.left.projects.enhanced
    obtain ⟨B,_,b⟩ := h.right.projects.enhanced
    change A.triCat = D at a
    change B.triCat = E at b
    subst D
    subst E
    exact result (v := ⟨S⟩) ⟨A,w,i,x,h.left⟩ ⟨B,z,j,y,h.right⟩ h



/-! The actual cokernel reading of a speaking program. -/

include h u
local notation "X" => over U x
local notation "P" => song x y h u
local notation "G" => Gauge.one U

public abbrev wide (q : Program y.x.box) := fun i =>
  (batch fun _ => q).extendSecond ((P).U i t.box)

omit [QuantAPI] in
public lemma wide_positive (hb : Q.ok q.bat) :
    (X).seed.Positive (wide x y h u q) := by
  obtain ⟨T,_,hf⟩ := (P).pos t.box
  exact ⟨T, (good U x Q).extendSecond (batch fun _ => q) (fun _ => hb) hf⟩

omit [QuantAPI] in
public lemma shelf (hb : Q.ok q.bat)
    {Z f} (hf : (X).seed.Presents (T := Z) (mask x y h u q) f) :
    (G).mass (X).P ((X).C.unpack Z) ≤ (G).bar fun n => (g.pad n).size := by
  refine ((X).sound.mass hf.epi.target).trans ?_
  refine (mul_le_of_le_one_left (((G).cost _).nonneg _) (by norm_num)).trans ?_
  erw [← ((G).cost _).rk_epic (hf.epic s.box), Length.rk_eq_quot_ker,hf.ker]
  rw [((G).cost _).isIso ((X).good.exact.rightExact.quotComp_isIso _),(X).scale _]
  exact ((batch fun _ => q).second_le (σ := rhythm U Q) (fun _ => hb) _).trans_eq
    ((G).quot ((P).coords s.box t.box))

public lemma pair_value (enough : Q.Enough) (py : Powered g.bank y.x ψ)
    (j : Speaks U g.swap Q ψ q) (px : Powered g.bank x.x χ)
    {Z f} (t : (X).seed.Presents (T := Z) (mask x y h u q) f) :
    val U x χ Z = (G).u.std (g.pair χ ψ) := by
  obtain ⟨_,r,c⟩ := j
  obtain ⟨_,a,_⟩ := h.keeps px
  have v := result x y h
  obtain ⟨p,i⟩ := v.programs Q χ px enough
  rw [read x y h u (bounded U a) (i U u) r.battery t]
  apply ((G).bar_tendsto ..).mpr
  simpa [Gauge.one] using v.any enough u px py (i U u) ⟨_,r,c⟩

public theorem reading (enough : Q.Enough) (py : Powered g.bank y.x ψ)
    (j : Speaks U g.swap Q ψ q)
    {T f} (hf : (X).seed.Presents (T := T) (wide x y h u q) f) :
    ∃ Z, ∃ d : Mor T Z,
      (X).G.Coker ((X).seed.composite (batch fun _ => q) f) d ∧
      (X).seed.Presents (mask x y h u q) (f ≫ₐ d) ∧
      (G).mass (X).P ((X).C.unpack Z) ≤ (G).bar (fun n => (g.pad n).size) ∧
      ∀ χ, Powered g.bank x.x χ → val U x χ Z = (G).u.std (g.pair χ ψ) := by
  obtain ⟨_,r,c⟩ := j
  obtain ⟨_,b,_⟩ := h.swap.keeps py
  obtain ⟨Z,d,k,t⟩ := (good U x Q).composite_coker (good U y Q)
    (valid r (bounded U b)) (P).U (P).pos (P).rev (fun i => by
      apply r.closed.of_sameSb (c i)
      exact ((G).blur_detector.sub_inj ..).mp
        (((G).blur_sub (pack_coords _)).trans ((G).blur_sub ((P).swaps _ _)).symm)) hf
  refine ⟨Z,d,k,t,shelf x y h u r.battery t,fun χ px => ?_⟩
  exact pair_value x y h u enough py ⟨_,r,c⟩ px t

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cadence
