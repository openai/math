module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Reins
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Probe
import OAI.NumberTheory.Langlands.AG.SchemeFpqc

/-!
# A relation descended to pull a low screen
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S S' : Shape R}
  {A : Space R.k} {G : GD A} {n : ℕ}
  {r : Reed S} {D : Setting R} {p : Scan D r}
  {ι : Type}

structure Curtain (C : Channel G r S' n) (dot : Bows S S')
    (p : Scan D r) (P : ι → Probe S' D) (Z : Screen D S') where
  le : (Z.level : ℕ∞) ≤ n
  test (i) : Z.toLayer.reed.Map (P i).r
  reads (i) : (test i).Reads Z.reading.scan (P i).scan
  hoist (i) : Hoist C dot p (P i).scan

namespace Curtain

variable {C : Channel G r S' n} {dot : Bows S S'}
  {P : ι → Probe S' D} {Z : Screen D S'} (c : Curtain C dot p P Z) {B : R.Alg}

abbrev gap := C.lo ≫ S'.forget c.le
abbrev room := pb c.gap Z.toLayer.reed.base

def eyelet : Subsp c.room where
  mem x := ∀ i, (c.hoist i).f.app x.1.1 = (c.test i).f.app x.1.2
  map {B E} g {x} h i := by
    change (c.hoist i).f.app (A.map _ _) = (c.test i).f.app (Z.sp.map _ _)
    rw [(c.hoist i).f.naturality, h i]
    exact ((c.test i).f.naturality ..).symm

abbrev hang := c.eyelet.ι ≫ pb.fst _ _
abbrev hem := c.eyelet.ι ≫ pb.snd _ _

/-- Pairs of selectors give a matched point. -/
lemma pair {K : Type} [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    (x : A (CommAlgCat.of R.k K)) (i j d) (m : Meets dot i j)
    (h : C.hi.app x = p.pick i d)
    (e : C.lo.app x = (S'.forget le_top).app j.x) :
    ∃ w, c.hang.app w = x ∧ c.hem.app w = Z.reading.pick j d := by
  refine ⟨⟨⟨(x,Z.reading.pick j d), ?_⟩, ?_⟩, rfl, rfl⟩
  · rw [gap, comp_app, e, forget_forget]
    exact (Z.reading.base j d).symm
  · intro a
    exact ((c.hoist a).takes x i j d m h e).trans (c.reads a j d).symm

lemma base_pair (w : c.room B) (i) :
    (P i).r.base.app ((c.hoist i).f.app w.1.1) =
      (P i).r.base.app ((c.test i).f.app w.1.2) := by
  rw [← comp_app, (c.hoist i).base, comp_app, (c.test i).base,
    ← w.2]
  exact (forget_forget ..).symm

def pull (g : G.arr B) (z : Z.sp B) :=
  Z.spAct.act (Actor.lower c.le (C.lower.arr.app g).actor) z
    ((C.lower.arr.app g).fits.lower _)

lemma pull_map {l : Reed S'} (m : Z.toLayer.reed.Map l) (g : G.arr B) (z : Z.sp B) :
    m.f.app (c.pull g z) =
      l.act.act (Actor.lower (m.eqv.le.trans c.le) (C.lower.arr.app g).actor)
        (m.f.app z) ((C.lower.arr.app g).fits.lower _) :=
  (m.eqv.action ..).trans (l.act.act_congr (Actor.lower_lower ..) rfl)

/-- The matching locus is stable under the action. -/
lemma pull_mem (g : G.arr B) (w : c.eyelet.space B)
    (h : c.hang.app w = G.src.app g) :
    ∃ v, c.hang.app v = G.tgt.app g ∧ c.hem.app v = c.pull g (c.hem.app w) := by
  refine ⟨⟨⟨(G.tgt.app g, c.pull g (c.hem.app w)), ?_⟩, ?_⟩, rfl,rfl⟩
  · let f := C.lower.trans (S'.forgetMap c.le)
    have eq : (f.arr.app g).src = Z.toLayer.reed.base.app (c.hem.app w) :=
      (f.src g).trans ((congrArg c.gap.app h.symm).trans w.1.2)
    refine (f.tgt g).symm.trans (Eq.trans ?_ (Z.toLayer.reed.e.action ..).symm)
    exact (S'.atlasAct _).act_congr (Actor.lower_refl _).symm eq
  · intro i
    refine ((c.hoist i).equivariant g).symm.trans
      (Eq.trans ?_ (c.pull_map (c.test i) g (c.hem.app w)).symm)
    exact (P i).r.act.act_congr rfl ((congrArg (c.hoist i).f.app h.symm).trans (w.2 i))

variable {l : Reed S'} (m : Z.toLayer.reed.Map l)

def Distinguishes :=
  ∀ ⦃B⦄ (x y : Z.sp B),
    Z.spBase.app x = Z.spBase.app y →
    (∀ i, (c.test i).f.app x = (c.test i).f.app y) →
      m.f.app x = m.f.app y

lemma agree (k : c.Distinguishes m) (w v : c.eyelet.space B)
    (e : c.hang.app w = c.hang.app v) :
    m.f.app (c.hem.app w) = m.f.app (c.hem.app v) :=
  k _ _
    (w.1.2.symm.trans ((congrArg c.gap.app e).trans v.1.2))
    (fun i => (w.2 i).symm.trans ((congrArg (c.hoist i).f.app e).trans (v.2 i)))

lemma descend {q : Scan D l} (v : l.Valid)
    [FpqcSheaf (S'.atlas l.level)]
    (k : c.Distinguishes m) (reads : m.Reads Z.reading.scan q)
    (s : FpqcSurj c.hang) :
    Nonempty (Hoist C dot p q) := by
  have := v.chart.fpqcSheaf
  obtain ⟨f,d⟩ := s.joint.exists_desc (fun _ => c.hem ≫ m.f)
    (fun _ _ _ => c.agree m k)
  have eval {B} (w : c.eyelet.space B) :
      f.app (c.hang.app w) = m.f.app (c.hem.app w) :=
    congrArg (fun g => g.app w) (d ())
  have le := m.eqv.le.trans c.le
  have eqv : C.Equivariant le f := by
    intro B g
    apply FpqcSheaf.eq
    refine (s (G.src.app g)).mono ?_
    intro E φ h
    erw [l.act.map_act, ← f.naturality, ← f.naturality, ← G.tgt.naturality]
    obtain ⟨w,hw⟩ := h
    obtain ⟨u,e,e'⟩ := c.pull_mem (G.arr.map φ g) w (hw.trans (G.src.naturality ..).symm)
    rw [← hw, ← e, eval, eval, e', c.pull_map]
    refine l.act.act_congr ?_ rfl
    rw [C.lower.arr.naturality]
    exact (Actor.lower_map ..).symm
  refine ⟨⟨le, f, Channel.map eqv, ?_, fun _ => rfl, ?_⟩⟩
  · refine s.joint.hom_ext fun _ => hom_ext ?_
    intro B w
    change l.base.app (f.app (c.hang.app w)) = (S'.forget le).app _
    have e : Z.toLayer.reed.base.app (c.hem.app w) = c.gap.app (c.hang.app w) := w.1.2.symm
    rw [eval, m.base, e, gap, comp_app, forget_forget]
  · intro _ _ _ _ _ x i j d mee a b
    obtain ⟨w,e,g⟩ := c.pair x i j d mee a b
    rw [← e, eval, g]
    exact reads j d

end Curtain
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
