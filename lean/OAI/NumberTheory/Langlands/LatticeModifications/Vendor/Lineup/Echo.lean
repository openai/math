module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Thread
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitted
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Step
public import OAI.NumberTheory.Langlands.BatchStorage
import OAI.NumberTheory.Langlands.LatticeModifications.Denominator
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Echo batch of armored views

The target spokes for a lens are precisely threads (rank-bounded sequences)
because the scales are normalized to one. Evaluating these threads in the
heart step gives an echo porthole. Storage on the echo comes by components,
once fractions are available without support constraints.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vendor

open scoped Ac

open Filter

variable {I : Type}

/-- The family at a would-be lens target. -/
structure Lineup (U : UFrame I) where
  A : I → Armor
  v : ∀ i, (A i).View

namespace Lineup

variable {U : UFrame I} (R : Lineup U)

abbrev B (i) := (R.A i).B
abbrev S (i) := (R.B i).S
abbrev store := U.store R.S
abbrev s (i) := (R.A i).socket (R.v i)
abbrev e (i) := (R.s i).eye
abbrev H (i) := (R.s i).H
abbrev W := Bench.thread U R.B
abbrev P := Heart.plan U R.H

lemma len_eval (i) (X) : len _ ((R.e i).eval X) = (R.B i).rank X := by
  rw [Bench.Eye.len_eval, show (R.e i).scale = 1 from (R.A i).scale _, one_mul]

lemma ok_iff (X : ∀ i, (R.B i).N) :
    R.P.ok (fun i => (R.e i).eval (X i)) ↔ ∃ c, ∀ᶠ i in U.f, (R.B i).rank (X i) ≤ c := by
  change (∃ c, ∀ᶠ i in U.f, len _ ((R.e i).eval (X i)) ≤ c) ↔ _
  simp_rw [R.len_eval]

variable [Serre.Available.{0}]

@[instance_reducible] def batch :
    R.P.Batch (fun i => (R.B i).spoolData) where
  F i := (R.e i).eval
  ten i := (R.s i).port.ten
  transfers := U.ranked_transfers _
  len_cyl i _ Y p := by
    rw [Porthole.sz]
    change _ * (R.s i).port.rank Y = _
    rw [(R.s i).fit.rank]
    rfl
  ok X := (R.ok_iff _).mpr X.2

abbrev eval : AF R.W R.P.cat := R.batch.eval

lemma length (X) : len _ (R.eval X) = Bench.Thread.wt X :=
  tendsto_nhds_unique (R.batch.transfers (R.eval X)) ((Bench.Thread.tendsto X).congr fun i =>
    (R.len_eval i _).symm)

@[instance_reducible] def port : Porthole R.eval where
  ten := R.batch.echo
  W := 1
  pos := zero_lt_one
  unit := (R.length _).trans (Bench.weight U R.B).one
  sz p Y := by rw [div_one, R.length]; exact R.batch.echo_len _ Y p

abbrev Arr (X Y : R.W) := ∀ i, (R.B i).Arr (X.1 i) (Y.1 i)

/-- Mapping components of active arrows. -/
def map (X Y) (f : R.Arr X Y) : Mor (R.eval X) (R.eval Y) :=
  R.P.map _ _ (fun i => (R.e i).map (f i))

lemma denominator (X Y) (f : Mor (R.eval X) (R.eval Y)) :
    ∃ p g, (R.map X X p).IsIso ∧ R.map X X p ≫ₐ f = R.map X Y g :=
  Echo.denominator (U := U) (e := R.e)
    ⟨X.1, R.batch.ok _⟩ ⟨Y.1, R.batch.ok _⟩ (fun i => (R.A i).rich _) f

lemma fractions : R.batch.Fractions := by
  intro X Y f
  obtain ⟨p, g, h⟩ := R.denominator X Y f
  exact ⟨fun i => (R.e i).map (p i), fun i => (R.e i).map (g i), h⟩

@[instance_reducible] def ctrl : R.port.ten.Controller R.store :=
  R.batch.controller (fun i => (R.s i).ctrl) R.fractions

abbrev d := R.ctrl.stored

variable (X Y Z : R.W)

lemma map_seq (f : R.Arr X Y) (g : R.Arr Y Z) :
    R.map X Z (fun i => f i ≫ₐ g i) = R.map X Y f ≫ₐ R.map Y Z g := by
  rw [map, map, map, ← R.P.map_seq]
  exact R.P.map_congr _ _ (fun i => (R.e i).map_seq _ _)

lemma map_wr (f : R.Arr X Y) :
    R.map (X ⊗ₒ Z) (Y ⊗ₒ Z) (fun i => (R.B i).A.wr (f i) _) =
      R.port.active.wr (R.map X Y f) Z :=
  Eq.trans (R.P.map_congr _ _ (fun i => (R.s i).fit.map_wr _ _))
    (R.batch.wr_map X Y Z _).symm

lemma map_move (m : ∀ i, (R.S i).Move) (f : R.Arr X Y) :
    R.map X Y (fun i => (R.B i).s.move (m i) (f i)) =
      R.d.move (U.cls m) (R.map X Y f) :=
  Eq.trans (R.P.map_congr _ _ (fun i => (R.s i).fit.map_move _ _))
    (R.batch.move_map _ m R.fractions X Y _).symm

lemma supports_sub (p : ∀ i, Sb ((R.e i).eval (X.1 i))) (d : ∀ i, (R.S i).Region)
    (hp : ∀ᶠ i in U.f, (R.s i).ctrl.Supports (d i) (p i)) :
    R.ctrl.Supports (U.cls d) (R.P.sub (R.eval X) p) := by
  intro m n h
  obtain ⟨m, rfl⟩ := U.cls_surjective m
  obtain ⟨n, rfl⟩ := U.cls_surjective n
  refine (R.batch.run_cls_sub (fun i => (R.s i).ctrl) m X p).trans
    ((R.P.sub_congr_ae (R.eval X) ?_).trans
    (R.batch.run_cls_sub (fun i => (R.s i).ctrl) n X p).symm)
  filter_upwards [hp, (U.store_agree R.S ..).mp h] with i hi ha
  exact hi ha

/-- Issuance in banks. -/
lemma issue (d : ∀ i, (R.S i).Region) (hb : ∀ᶠ i in U.f, (R.S i).Bank (d i))
    (f : Mor (R.eval X) (R.eval Y)) (hf : R.d.Supports (U.cls d) f) :
    ∃ p g, (R.map X X p).IsIso ∧ R.map X X p ≫ₐ f = R.map X Y g ∧
      (∀ i, (R.B i).s.Supports (d i) (p i)) ∧
      (∀ i, (R.B i).s.Supports (d i) (g i)) := by
  obtain ⟨p, g, hp, hg⟩ := R.denominator X Y f
  obtain ⟨r, hr, hrd, hf⟩ := hf.shrink
  obtain ⟨m, hm, hmd, -⟩ := ((U.store_bank R.S d).mpr hb).fresh hr
  obtain ⟨m, rfl⟩ := U.cls_surjective m
  have hme : ∀ᶠ i in U.f, (R.S i).act (m i) ⊤ ≤ d i :=
    hmd.trans (sup_le hrd le_rfl)
  have slide (Z) (g : R.Arr X Z) : ∃ g',
      R.map X Z g' = R.d.move (U.cls m) (R.map X Z g) ∧
      ∀ i, (R.B i).s.Supports (d i) (g' i) := by
    classical
    use fun i => if (R.S i).act (m i) ⊤ ≤ d i then (R.B i).s.move (m i) (g i) else 0
    constructor
    · rw [← R.map_move]
      apply R.P.map_congr_ae
      filter_upwards [hme] with i hi
      rw [ite_eq_left hi]
    · intro i
      split
      · exact ((R.B i).s.supports_move _ _).mono ‹_›
      · exact (R.B i).s.supports_zero ..
  obtain ⟨p', hp', hp's⟩ := slide X p
  obtain ⟨g', hg', hg's⟩ := slide Y g
  refine ⟨p', g', ?_, ?_, hp's, hg's⟩
  · rw [hp']
    exact (R.d.moveIso _ hp.iso).hom_isIso
  · rw [hp', hg', ← hg, Stored.move_seq, hf.fix hm]

/-- Lift passive arrows componentwise. -/
def passive (f : Mor X Y) : R.Arr X Y :=
  fun i => (R.B i).F.map ((Bench.fiber U R.B i).map f)

lemma map_passive (f : Mor X Y) : R.map X Y (R.passive X Y f) = R.eval.map f :=
  (R.batch.eval_map X Y f).symm

lemma issue₂ (d : ∀ i, (R.S i).Region) (hb : ∀ᶠ i in U.f, (R.S i).Bank (d i))
    (f : Mor (R.eval X) (R.eval Y)) (g : Mor (R.eval X) (R.eval Z))
    (hf : R.d.Supports (U.cls d) f) (hg : R.d.Supports (U.cls d) g) :
    ∃ p u v, (R.map X X p).IsIso ∧ R.map X X p ≫ₐ f = R.map X Y u ∧
      R.map X X p ≫ₐ g = R.map X Z v ∧ ∀ i,
      (R.B i).s.Supports (d i) (p i) ∧ (R.B i).s.Supports (d i) (u i) ∧
        (R.B i).s.Supports (d i) (v i) := by
  let k : Mor (R.eval X) (R.eval (bip Y Z)) :=
    f ≫ₐ R.eval.map bip.inl + g ≫ₐ R.eval.map bip.inr
  have hk : R.d.Supports (U.cls d) k :=
    (hf.seq (R.d.supports_passive ..)).add (hg.seq (R.d.supports_passive ..))
  obtain ⟨p, l, hp, hl, hps, hls⟩ := R.issue X (bip Y Z) d hb k hk
  refine ⟨p, fun i => l i ≫ₐ R.passive _ _ bip.fst i,
    fun i => l i ≫ₐ R.passive _ _ bip.snd i, hp, ?_, ?_, fun i => ⟨hps i,
    (hls i).seq ((R.B i).s.supports_passive ..),
    (hls i).seq ((R.B i).s.supports_passive ..)⟩⟩
  · rw [R.map_seq X (bip Y Z), R.map_passive, ← hl, Mor.seq_assoc]
    simp [k, Mor.add_seq, Mor.seq_assoc, ← AF.map_seq]
  · rw [R.map_seq X (bip Y Z), R.map_passive, ← hl, Mor.seq_assoc]
    simp [k, Mor.add_seq, Mor.seq_assoc, ← AF.map_seq]

end Lineup
end OAI.NumberTheory.Langlands.LatticeModifications.Vendor
