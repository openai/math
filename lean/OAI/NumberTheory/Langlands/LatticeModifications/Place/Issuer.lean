module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Print
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Bullet
public import OAI.NumberTheory.Langlands.Low.Door.Spec
import OAI.NumberTheory.Langlands.ObsBasic
import OAI.CategoryTheory.Langlands.GenRedGap
import OAI.NumberTheory.Langlands.Low.Door.Basic
import OAI.NumberTheory.Langlands.Porthole.TagMetric

/-!
# Door issue policy
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter
open scoped _root_.Topology Ac

def pullSpec {K L : Ac.{0}} [Tensor K] [Tensor L]
    {S T : WireSys L} (f : S.Spec T) (F : TFun K L) :
    (S.pull F).Spec (T.pull F) where
  sp := f.sp
  sp_bot := f.sp_bot
  sp_top := f.sp_top
  inc g _ _ := f.inc (F.map g)
  rk_sp p := f.rk_sp p
  sp_cyl Y X p := by
    change f.sp (S.map (F.mul X Y).hom _) = T.map _ _
    exact (f.toSpMap.sp_map_iso ..).trans (congrArg _ (f.sp_cyl (F Y) p))

open ArithmeticShtukas.Showroom EN
variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} {p : Nat.Primes}

structure Issuer (d : Podium B) where
  sys : WireSys B.N
  filed : sys.Emb d.w

abbrev Podium.issuer (d : Podium B) : Issuer d where
  sys := d.w
  filed := .id _

def Podium.fullIssuer (d : Podium B) (h : d.R.Full) : Issuer d where
  sys := d.ambient
  filed :=
    let u := d.R.door.genSub
    let g := u.lift (.id _) fun _ _ he => h he _
    (g.pull d.emb).comp d.toThrough

abbrev Issuer.bullet {d : Podium B} (t : Issuer d) : Bullet B where
  C := d.R.C
  cast := d.cast
  sys := t.sys
  showIn := d.openW.comp t.filed

lemma Actual.bullet_eq (m : Actual B p) (h : m.R.Full) :
    (m.toPodium.fullIssuer h).bullet = Bullet.actual m.outpost := rfl


namespace Issuer

open CategoryTheory.Langlands

variable {d : Podium B} (t : Issuer d) {w : ℝ}

/-- Prefix specializing a printed cut to ordinary passive width. -/
def pass (hw : 0 < w) : t.sys.Spec ((d.R.door.sub hw).sys.pull d.emb) :=
  (pullSpec (d.R.door.subSpec hw) d.emb).comp t.filed.spec

/-- Issue a printed cut to active width. -/
def issue (hw : 0 < w) : t.sys.Spec ((d.A.R.port hw).sys.pull d.emb) :=
  ((d.R.door.openEmb hw).pull d.emb).spec.comp (t.pass hw)

lemma pair (hw : 0 < w) {X : B.N} (p : t.sys.pred X) :
    d.R.door.Pair hw (genRed w (t.bullet.onto X p)) ((t.issue hw).sp p) :=
  d.R.door.pair_openSpec hw (X := d.emb X) (t.filed p)

lemma tendsto_issue_dist {I : Type*} {F : Filter I}
    (w : I → ℝ) (h : Tendsto w F atTop) (hp : ∀ i, 0 < w i)
    {X : B.N} (p q : t.sys.pred X) :
    Tendsto (fun i => dist ((t.issue (hp i)).sp p) ((t.issue (hp i)).sp q)) F
      (𝓝 (dist p q)) := by
  let a := t.bullet.onto X p
  let b := t.bullet.onto X q
  have e : dist a b = dist p q := t.bullet.showIn.dist_app p q
  rw [← e]
  refine ((tendsto_rdist_genRed a b).comp h).congr' ?_
  refine Eventually.of_forall fun i => Eq.symm ?_
  let x : Sb (d.A.W.eval (w i) (d.emb X)) := (t.issue (hp i)).sp p
  let y : Sb (d.A.W.eval (w i) (d.emb X)) := (t.issue (hp i)).sp q
  exact ((d.A.R.port (hp i)).dist_tag x y).trans
    (congrArg (· / w i) ((t.pair (hp i) p).dist (t.pair (hp i) q)))

end Issuer
end OAI.NumberTheory.Langlands.LatticeModifications.Place
