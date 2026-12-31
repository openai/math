module

public import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.Flicker
public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Buoy
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.High
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Invariance at isomorphic readings of equal width and mass -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceConstellation

open _root_.CategoryTheory DG Lab Probe Filter Supply PIT Emission XP Oriel EyeYear Stern
open scoped Ac

set_option autoImplicit false

-- Control projection defeq cost on nested categories
set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {c : Seal.Mode}
  {w v : (x.scene U F m).seed.Obj}

/-- A high reading (specified width and mass). -/
def Report (e : Eyed U F m c w) (q : Qty) (d : ℝ) : Prop :=
  e.qty = q ∧
  Swarm (m.station U F) q (port U F m w e.p).box ∧
  AtOre (m.station U F) (port U F m w e.p).box d

variable (U F m c) in
def Stable (P : Paint x m) : Prop :=
  ∀ᶠ q in upper F,
    ∀ {w v d} {e : Eyed U F m c w} {e' : Eyed U F m c v},
      Report e q d → Report e' q d →
      ∀ f, (rail e.ok e'.ok f).IsIso →
        (rail e.ok e'.ok f).push (e.claim P) = e'.claim P

namespace Stable

variable (b : ∀ w, Buoy (x := x) U F m c w) {P Q : Paint x m}
include b

lemma top : Stable (x := x) U F m c ⊤ :=
  .of_forall fun _ {_ _ _ e e'} _ _ _ i => by
    rw [((b _).rates e).top, ((b _).rates e').top, Mor.push_top, i.epic.range]

lemma inf (h : Stable U F m c P) (k : Stable U F m c Q) : Stable U F m c (P ⊓ Q) := by
  filter_upwards [h,k] with _ hp hq _ _ _ e e' s s' f i
  rw [((b _).rates e).inf, ((b _).rates e').inf, i.monic.push_inf, hp s s' _ i, hq s s' _ i]

lemma twin (h : Stable U F m c P) (k : Twin (m.station U F) Q P) : Stable U F m c Q := by
  filter_upwards [h,k.1,k.2] with q hp l r _ _ d e e' s s' f i
  have eq {w} (e : Eyed U F m c w) (s : Report e q d) : e.claim Q = e.claim P :=
    le_antisymm (((b _).rates e).le (s.1.symm ▸ l)) (((b _).rates e).le (s.1.symm ▸ r))
  rw [eq e s, eq e' s']
  exact hp s s' _ i

lemma push (h : Stable U F m c P) {τ : Scalars (x.lamp m)} (k : Compat (m.station U F) τ) :
    Stable U F m c (P.push τ) := by
  filter_upwards [h] with q hp _ _ d e e' s s' f i
  have sq : e.scalar τ ≫ₐ rail e.ok e'.ok f = rail e.ok e'.ok f ≫ₐ e'.scalar τ := by
    unfold Eyed.scalar rail
    rw [← (step x U).map_seq, ← (step x U).map_seq]
    congr 1
    funext j
    exact ((τ j).natural _).symm
  rw [((b _).rates e).push _ k, ((b _).rates e').push _ k, ← Mor.seq_push, sq,
    Mor.seq_push, hp s s' _ i]

omit b

variable {t : Narrow x} {a y : ℚ}

private lemma assay (k : Assay t U F a m y) {q} (live : Live F a q y)
    {d} {e : Eyed U F m c w} {e' : Eyed U F m c v}
    (s : Report e q d) (s' : Report e' q d)
    (f) (i : (rail e.ok e'.ok f).Monic) :
    (rail e.ok e'.ok f).push (cut t U F a m y e.ok e.rcp) = cut t U F a m y e'.ok e'.rcp := by
  apply (len_faithful _).sb_eq (k.sends live s.2.1 s'.2.1 le_rfl e.valid e'.valid f)
  rw [Length.sb_push_monic _ i, k.grade live s.2.1 s.2.2 e.valid, k.grade live s'.2.1 s'.2.2 e'.valid]

lemma brow [Atlas] {bs ns} (h : t.Backed U F a m bs ns) (hy : 0 ≤ y) :
    Stable U F m c ((t.duo F a m).hi y) := by
  have r := h.choose_spec
  obtain ⟨k⟩ := (Atlas.paid h).ore y
  filter_upwards [upper_live r.age.nonempty r.lit.pos hy] with q live _ _ _ _ _ s s' f i
  exact assay k live s s' f i.monic

end Stable

end OAI.NumberTheory.Langlands.LatticeModifications.TraceConstellation
