module

public import OAI.NumberTheory.Langlands.WireSys.Pull
public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Solves.SolutionObs
public import OAI.NumberTheory.Langlands.LatticeModifications.ChartKit
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.ChartBasic

/-!
# A bright chart solves all signed equations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac

open Supply Dust

variable {K N : Ac.{0}} [Tensor K] [Tensor N] {H : TFun K N} {T : WireSys N}
  {X Y Z : N}

variable {m m' : Mill K Badge} {B A : Badges} {c : Cell Badge}

structure Shine (T : WireSys N) (g : Chart m H) (B : Badges) : Prop where
  valid0 : m.Valid B
  sep : m.b.Separates B
  light : m.Light (T.pull H).mass B
  strict : (weight T).Strict
  qt : g.Quotient B
  indep : g.Independent B T.mass

structure Bright (T : WireSys N) (g : Chart m H) (B : Badges) : Prop
    extends Shine T g B where
  solves {c : Cell Badge} : c.Fits B → Solves T (g.col c) (g.test c) (g.signed c)

namespace Bright

variable {g : Chart m H} (b : Bright T g B)
include b

theorem col (f : c.Fits B) : (g.col c).Split := b.qt.col f.sub

theorem proj_test (f : c.Fits B) : (g.col c).proj ≫ₐ g.test c = g.test c := by
  unfold Slice.proj
  erw [b.qt.test f, Mor.seq_assoc, ← Mor.seq_assoc (g.col c).up, b.col f, Mor.aid_seq]

theorem obs_idem (f : c.Fits B) :
    obs (g.col c) (g.signed c) ≫ₐ obs (g.col c) (g.signed c) =
      obs (g.col c) (g.signed c) :=
  (b.solves f).obs_idem b.strict (b.col f)

theorem obs_null (f : c.Fits B) :
    T.pre (obs (g.col c) (g.signed c)) ⊥ = T.pre (g.test c) ⊥ :=
  (b.solves f).obs_null b.strict (b.col f) (b.proj_test f)

theorem splits (f : c.Fits B) : g.Splits c where
  split := by rw [← Mor.seq_assoc, (b.solves f).qp b.strict (b.col f), (b.solves f).split]
  cycle := (b.solves f).cycle b.strict

theorem sharp : g.Sharp B (weight T) :=
  fun _ f => (b.solves f).size (b.col f) (b.proj_test f)

variable [ChartKit]

theorem valid : g.Valid B :=
  let law := ChartKit.law g B
  law.valid b.valid0 b.qt (fun _ => b.splits)
    (law.separates b.sep b.qt b.strict b.indep) b.strict b.sharp

theorem firm : g.weave.Firm B (weight T) :=
  let law := ChartKit.law g B
  let u := b.strict.toMeter
  ChartKit.firmLaw.sharp u (law.mill b.valid0 b.qt) b.light
    ((law.sharp b.qt u).mpr b.sharp)

end Bright

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric
