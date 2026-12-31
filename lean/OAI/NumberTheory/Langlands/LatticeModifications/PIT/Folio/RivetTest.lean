module
public import OAI.NumberTheory.Langlands.LatticeModifications.Scan
import OAI.NumberTheory.Langlands.AF.ScalesBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rivet
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open scoped Ac

open DG Filter Bench
variable {I D : Type} {M : Machine I} [AddCommGroup D]

namespace Folio
variable {ι : Type} (F : Folio M D ι)

open Bench.Thread

variable {F} [Serre.Available.{0}] [Rollout.Tools] {s : F.Setting} {l : F.Liner s}
local notation "σ" => Grove.shoot (Hedge.grove F.hedge) F.eff
local notation "S" => Shoot.Same F.hedge.st.U

namespace Liner
variable (l : F.Liner s) (p : F.Token)

private abbrev ink {x y} (e : F.seeds.edge x y) hx hy :=
  l.read hx hy (F.stroke e p)

private abbrev nib {x y} (e : F.seeds.edge x y) hx hy :
    Arr (l.wire x p hx) (l.wire y p hy) :=
  fun i =>
    Rollout.edge M i (F.stamp.batch i) ((σ e).val i) (p.val.box i)

omit [Rollout.Tools] in
private lemma same {x y} (e d : F.seeds.edge x y) (h : S (σ e) (σ d)) hx hy :
    l.ink p e hx hy = l.ink p d hx hy :=
  s.same (f := l.nib p e hx hy) (g := l.nib p d hx hy)
    (h.mono fun i hi => congrArg (fun t => Rollout.edge M i _ t _) hi)

private lemma refl {x} (e : F.seeds.edge x x) (h : S (σ e) (.id _ _)) hx :
    l.ink p e hx hx = aid _ := by
  rw [← s.see.map_aid, ← s.passive]
  refine s.same (f := l.nib p e hx hx) (h.mono fun i hi => ?_)
  exact (congrArg (fun t => Rollout.edge M i _ t _) hi).trans
    (((Rollout.Tools.facts M i _).id _ _).trans ((M.bench i).F.map_aid _).symm)

private lemma seq {x y z} (e : F.seeds.edge x y) (d : F.seeds.edge y z)
    (g : F.seeds.edge x z) (h : S ((σ e).seq (σ d)) (σ g)) hx hy hz :
    l.ink p e hx hy ≫ₐ l.ink p d hy hz = l.ink p g hx hz := by
  refine (s.seq (l.nib p e hx hy) (l.nib p d hy hz)).symm.trans
    (s.same (g := l.nib p g hx hz) (h.mono fun i hi => ?_))
  exact ((Rollout.Tools.facts M i _).seq _ _ _).symm.trans
    (congrArg (fun t => Rollout.edge M i _ t _) hi)

open _root_.CategoryTheory
variable {l} (t : l.Tracks)
  {C : Type*} [Category* C] [Preadditive C]
  {y : F.seeds.Rep C} {r : Scan y F.roll} {hi}

omit [Rollout.Tools] [Serre.Available] in
private lemma cancel {A : Ac} {X Y Z : A} {m : Mor Y Z} {f g : Mor X Y}
    (h : m.SplitMono) (e : f ≫ₐ m = g ≫ₐ m) : f = g := by
  obtain ⟨u, h⟩ := h
  simpa [Mor.seq_assoc, h] using congrArg (· ≫ₐ u) e

include t in
lemma rivet (a : r.Detects hi) : Rivet y where
  same {x z e d} h := by
    refine a.eq ?_
    filter_upwards [a.live x, a.live z] with p hx hz
    have u : F.roll.stroke e p = F.roll.stroke d p := by
      apply t.scale.faithful_one
      apply cancel (t.split z p hz)
      rw [t.stroke e p hx hz, t.stroke d p hx hz]
      exact congrArg (_ ≫ₐ ·) (l.same p _ _ h hx hz)
    exact ⟨_, a.stroke e hx hz, u.symm ▸ a.stroke d hx hz⟩
  refl {x e} h := by
    refine a.eq ?_
    filter_upwards [a.live x] with p hx
    have u : F.roll.stroke e p = aid _ := by
      apply t.scale.faithful_one
      apply cancel (t.split x p hx)
      rw [t.stroke e p hx hx, l.view.map_aid, Mor.aid_seq]
      exact (congrArg (_ ≫ₐ ·) (l.refl p e h hx)).trans (Mor.seq_aid _)
    exact ⟨_, a.stroke e hx hx, u.symm ▸ a.refl hx⟩

  seq {x z w e d g} h := by
    refine a.eq ?_
    filter_upwards [a.live x, a.live z, a.live w] with p hx hz hw
    have u : F.roll.stroke e p ≫ₐ F.roll.stroke d p = F.roll.stroke g p := by
      apply t.scale.faithful_one
      apply cancel (t.split w p hw)
      rw [l.view.map_seq, Mor.seq_assoc, t.stroke d p hz hw,
        ← Mor.seq_assoc, t.stroke e p hx hz, Mor.seq_assoc, t.stroke g p hx hw]
      exact congrArg (_ ≫ₐ ·) (l.seq p _ _ _ h hx hz hw)
    replace u : F.roll.stroke e p ≫ F.roll.stroke d p = _ := u
    exact ⟨_, a.seq (a.stroke e hx hz) (a.stroke d hz hw), u.symm ▸ a.stroke g hx hw⟩

end Liner
end Folio
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
