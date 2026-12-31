module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sun
public import OAI.NumberTheory.Langlands.LatticeModifications.ScalarMat
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MX

/-! Lift passive scalar to packets. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sun

variable {I : Type} {M : Machine I} (c : Sun M)

/-- Action of the sun on a packet. -/
def glimmer (p : Batch M.N) : MX M p p :=
  fun i j => Mat.glimmer _ _ (c.act i j) _

lemma glimmer_nat {p q} (f : MX M p q) :
    (c.glimmer p).seq f = f.seq (c.glimmer q) :=
  MX.ext fun _ _ => Mat.glimmer_nat ..

lemma wl_glimmer (p q) :
    (c.glimmer q).wl p = c.glimmer (p.mul q) :=
  MX.ext fun _ _ => Mat.wl_glimmer ..

lemma wr_glimmer (p q) :
    (c.glimmer p).wr q = c.glimmer (p.mul q) :=
  MX.ext fun _ _ => Mat.wr_glimmer ..

lemma glimmer_unit : c.glimmer (Batch.unit M.N) = c.shot := by
  apply MX.ext
  intro i j
  funext k l
  cases k
  cases l
  let p := Batch.unit M.N i
  let u : p.idx := ()
  change (Mat.glimmer _ _ (c.act i j) p).at u u = _
  rw [Mat.glimmer_same]
  change Ent.ofEq (x := p.term u) (y := p.term u) _ _ rfl
    ((M.bench i).F.map (tScalar (c.act i j) (tUnit _))) = _
  rw [tScalar_unit]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sun
