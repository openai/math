module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Air
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fog.Overlap
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Freight
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pocket
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DialLamp
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.Serre.Desc
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Comparing quotes by horizontal motion

Ordinary white widths. Prices at comparable markers differ infinitesimally.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open Filter Supply
open scoped Ac Topology

variable [Serre.Available.{0}]
variable {I : Type}

namespace Fog

private theorem cost_iso (g : Fog I) {X Y : g.sky} {f : Mor X Y}
    (h : (g.quo.F.map f).IsIso) :
    Tendsto (fun i => g.cost X i - g.cost Y i) g.U.f (𝓝 0) := by
  have k := (g.quo.map_monic_iff _).mp h.monic
  have l := (g.quo.map_epic_iff _).mp h.epic
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun i => -g.cost f.range.quot i) ?_ k ?_ ?_
  · simpa only [neg_zero] using Tendsto.neg l
  · exact fun i => neg_le_sub_iff_le_add.mpr (g.cost_exact f.exact_range i)
  · exact fun i => sub_le_iff_le_add.mpr (g.cost_exact f.exact_ker i)

theorem cost_together (g : Fog I) {X Y : g.sky}
    (h : Nonempty (IsoA (g.fuse.obj X) (g.fuse.obj Y))) :
    Tendsto (fun i => g.cost X i - g.cost Y i) g.U.f (𝓝 0) := by
  obtain ⟨a⟩ := h
  obtain ⟨W,s,k,hs,e⟩ := g.quo.right_roof (X := X) (Y := Y) a.hom
  have i := g.quo.map_isIso hs
  have v := i.seq a.hom_isIso
  rw [e] at v
  simpa using (cost_iso g v).sub (cost_iso g i)

end Fog

variable {M : Machine I} {s : Station I} {p : Lamps M} {P Q : Plate p} {x y : Qty}

theorem Tape.compare [OpenWater]
    {a b} (f : Tape M a b) (hp : Aboard s p) (sa : Swarm s x a) (sb : Swarm s x b)
    (k : f.Neutral s p ∧ ∀ P : Plate p, Squeeze s x x P P → f.Fills s P P)
    (high : Squeeze s x x P P) (low : Squeeze s x x Q Q)
    {u : Receipts M a} {v : Receipts M b} (hu : Receipts.Valid s.U u) (hv : Receipts.Valid s.U v) :
    Tendsto (fun i => feeQuote P Q u i - feeQuote P Q v i) s.U.f (𝓝 0) := by
  have n : (air s p).Overlap (f.map p) := (neutral_iff_air ..).mp k.1
  have cut (P) (h : Squeeze s x x P P) : n.Cut (P.claim u) (P.claim v) :=
    n.cut_iff.mpr (le_antisymm
      ((sends_iff_air ..).mp (hp.sail.tight h sa sb f) u v hu hv)
      ((fills_iff_air ..).mp (k.2 P h) u v hu hv))
  have t := (air s p).cost_together
    ⟨((cut P high).defect_iso (cut Q low)).some.trans
      ((air s p).fuse.defect_iso (P.claim v) (Q.claim v)).some.symm⟩
  simp only [air,haze.cost_eq] at t
  exact t

namespace Sack

variable {c : ℝ} {a b : Sack M} {d : Batch M.N}
  {Y : I → Tokens} {r : Region M} {G : Sack M → Prop}

omit [Serre.Available] in
private theorem ends (h : Windlass s x c Y r G a b) :
    a.Valid s x c ∧ a.Fit s Y ∧ b.Valid s x c ∧ b.Fit s Y := by
  induction h with
  | step => exact ⟨‹_›,‹_›,‹_›,‹_›⟩
  | symm _ ih => exact ⟨ih.2.2.1,ih.2.2.2,ih.1,ih.2.1⟩
  | trans _ _ ih ij => exact ⟨ih.1,ih.2.1,ij.2.2⟩

theorem Windlass.compare [OpenWater] (hp : Aboard s p)
    (h : Windlass s x c Y r G a b)
    (al : Allowed s.U s.K s.F Y) (sp : RoleSpare s.U Y)
    (l : Load s Y y d) (w : s.F.White (x+y))
    (high : Squeeze s (x+y) (x+y) P P) (low : Squeeze s (x+y) (x+y) Q Q)
    {u : Receipts M (a.box.mul d)} {v : Receipts M (b.box.mul d)}
    (hu : Receipts.Valid s.U u) (hv : Receipts.Valid s.U v) :
    Tendsto (fun i => feeQuote P Q u i - feeQuote P Q v i) s.U.f (𝓝 0) := by
  have sa {a : Sack M} (ha : a.Valid s x c) (k : a.Fit s Y) :
      Swarm s (x+y) (a.box.mul d) := by
    obtain ⟨_,yr,g⟩ := l.freight al sp
    have t := ha.sailed hp.pad
    exact (t.wr g (k.mono l.reserve) (t.near.plus_approach yr)).swarm w
  induction h with
  | step f ha ka _ hb kb _ k =>
    exact (f.wr d).compare hp (sa ha ka) (sa hb kb) (k.keeps hp l w) high low hu hv
  | symm _ ih => simpa using (ih hv hu).neg
  | trans _ h ih ij =>
    have z := (sa (ends h).1 (ends h).2.1).forms hp.toFoundation.wealth
    simpa using (ih hu z).add (ij z hv)

end Sack

namespace Pricing
open Sack

omit [Serre.Available] in
private theorem endpoint (hp : Aboard s p)
    {A m} (a : OrdMark s x A m) (sp : RoleSpare s.U A)
    (w : Approaches s.U s.F (fun i => (A i).width) x) (P Q : Plate p) :
    ∃ b : Sack M, b.Valid s x 1 ∧ b.FitsMono s (fun _ => ∅) m ∧
      ∃ u : Receipts M (b.box.mul (.text M (fun _ => ∅))), Receipts.Valid s.U u ∧
        feeQuote P Q u = plateQuote s P Q A m := by
  have pos i : 0 < s.unit m i := Scale.unit_pos ..
  choose X e using fun i => (M.bench i).has_rank _ (inv_nonneg.mpr (pos i).le)
  let b : Sack M := uniform (Batch.word A X) (fun i => (A i).width) m
  have h : Moment s b.box x b.year m 1 := by
    refine ⟨a.width,?_,?_,?_,?_⟩
    · filter_upwards [a.marked,a.gate] with i mark gate
      refine ⟨fun j => ?_,mark.2,gate⟩
      dsimp only [b,uniform]
      rw [Batch.word_term]
      exact ⟨rfl,mark.1,rfl⟩
    · simpa [b,uniform] using a.allowed
    · simpa [b,uniform]
    · exact tendsto_const_nhds.congr fun i => by simp [b,uniform,e,(pos i).ne']
  have sub := a.marked.mono fun _ g => g.1.subset
  have before i : (s.K i).Before ∅ (m i).word :=
    fun _ hw => (Finset.notMem_empty _ hw).elim
  refine ⟨b,h.sailed.valid w,⟨.of_forall fun i => ⟨disjoint_bot_right,fun _ => before i⟩,
    .of_forall (fun _ _ => rfl),
    (a.marked.and a.gate).mono fun i g => ⟨g.1.2,g.2,before i⟩,a.allowed.mono sub,sp.mono sub⟩,?_⟩
  let d := b.box.mul (.text M (fun _ => ∅))
  let u : Receipts M d := fun i _ => Slip.penny M i (A i)
  have degEq i j : deg (A i) = ((d i).term j).g := by
    change _ = deg (A i) + deg ∅
    simp
  refine ⟨u,a.plain.mono (fun i k j => ?_),funext fun i => ?_⟩
  · rw [word_of (degEq i j)]
    exact Slip.penny_valid k
  let J := (d i).idx
  let Y (_ : J) := X i ⊗ₒ tUnit _
  let dial : Dial M i (d i) (fun _ : J => A i) Y :=
    ⟨.refl _,fun j => ⟨degEq i j,.refl _⟩⟩
  let o := (hp.full i).runs.some
  have cut (P : Plate p) : (dial.seam o).Cut (fun _ => P.cut i (A i)) (P.claim u i) := by
    have s : P.signed i (A i) (Slip.penny M i (A i)) = P.cut i (A i) := by
      rw [Plate.signed,Slip.penny_map]
      dsimp [Slip.penny]
      rw [Bench.Eye.map_aid]
      exact Mor.aid_push ..
    rw [← s]
    exact dial.seam_cut o (hp.full i).bright P (u i)
  unfold feeQuote plateQuote
  refine ((p i).film.iso ((cut P).defect_iso (cut Q)).some).symm.trans ?_
  refine ((hp.full i).mix_ν o Y _).trans ?_
  let z : Unique J := ⟨⟨((),())⟩,fun _ => rfl⟩
  rw [Fintype.sum_unique]
  simp [Y,e,div_eq_mul_inv]

theorem compare [OpenWater] (hp : Aboard s p)
    (pad : s.pad = 0)
    (high : Squeeze s x x P P) (low : Squeeze s x x Q Q)
    {A B m n} (a : OrdMark s x A m) (b : OrdMark s x B n)
    (spa : RoleSpare s.U A) (spb : RoleSpare s.U B)
    (h : m = n ∨ (High s m ∧ (High s n ∨
      (∀ᶠ i in s.U.f, (s.K i).key (m i).addr < (s.K i).key (n i).addr)))) :
    Tendsto (fun i => plateQuote s P Q A m i - plateQuote s P Q B n i) s.U.f (𝓝 0) := by
  let E : I → Tokens := fun _ => ∅
  have k : s.Open E := ⟨.empty,.of_forall fun _ => Tokens.regular_empty⟩
  have d : Load s E 0 (.text M E) := by
    constructor
    · refine ⟨_,Approaches.const s.F.supports_zero,.of_forall fun i j => ?_⟩
      simp only [Batch.text,Batch.word_term]
      exact ⟨rfl,Tokens.width_empty⟩
    · rw [Batch.text,Batch.use_word]; exact .of_forall fun _ => le_rfl
    · exact ⟨1,.of_forall fun i => by simp [Batch.text]⟩
  obtain ⟨y,yv,yf,u,hu,qu⟩ := endpoint hp a spa (a.width.to_approach pad) P Q
  obtain ⟨z,zv,zf,v,hv,qv⟩ := endpoint hp b spb (b.width.to_approach pad) P Q
  rw [← qu,← qv]
  let r : Region M := fun _ => ⊤
  obtain ⟨c,g⟩ := hp.sail.horizontal E .empty k r
    (.of_forall fun i => (M.bench i).S.bank_top)
    y z yv zv m n yf zf
  have close {G} (w : Windlass s x 1 E r G y z) :=
    w.compare (P := P) (Q := Q) hp .empty k.spare d (by simpa using a.white) (by simpa using high)
      (by simpa using low) hu hv
  exact h.elim (fun e => close (c e)) (fun e => close (g e.1 e.2))

end Pricing

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
