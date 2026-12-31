module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Slipstream.Pitch
public import OAI.NumberTheory.Langlands.LatticeModifications.BoltStep

/-!
# The bolt comparison: passing to clipped sleeves

Wrapping the sleeve gives the sleeve of an amplified point up to visible isomorphism.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat.Sleeve
open scoped Ac

private theorem lift {C : Ac} [Abel C] {X Y X' Y' : C} (q : Sq X Y) (q' : Sq X' Y')
    (f : IsoA X X') (lo : f.hom.push q.lo = q'.lo) (hi : f.hom.push q.hi = q'.hi) :
    ∃ g : IsoA Y Y', q.Square q' f.hom g.hom ∧ q'.Square q f.inv g.inv := by
  have a : q.Carries q' f.hom := ⟨lo.le,hi.le⟩
  have b : q'.Carries q f.inv := by
    constructor <;>
      (first | rw [← lo] | rw [← hi]) <;>
      rw [← Mor.seq_push,f.hom_inv,Mor.aid_push]
  refine ⟨⟨a.map,b.map,?_,?_⟩,a.square,b.square⟩
  · exact (a.square.seq b.square).unique (by rw [f.hom_inv]; exact q.square_aid)
  · exact (b.square.seq a.square).unique (by rw [f.inv_hom]; exact q'.square_aid)

variable {I : Type} {U : UFrame I}
variable {b : I → Bench} {H : I → Heart}
variable {e : ∀ i, (b i).Eye (H i)}
variable {G : Type} [AddCommGroup G] {R : ∀ i, Graded (b i).N G}
variable {m : Air U H} (p : Paper R)
variable (w : ∀ i, (e i).Power) (E : ∀ i, (b i).N)

@[instance_reducible]
def bolt (x : Sleeve e m) : Sleeve e m where
  base i := Mount.bolt (w i) (E i) (x.base i)
  tip i := ((w i).T.right (E i)) (x.tip i)
  clip i := ((w i).scales _).exact.sq (x.clip i)

theorem bolt_strip (x : Sleeve e m) (i) :
    ((x.bolt w E).strip i).q = (Mount.bolt (w i) (E i) (x.strip i)).q := by
  simp only [strip,bolt,Mount.clip,Mount.bolt, AF.Exact.sq_seq,Sq.seq_assoc]

abbrev Bolted (x y : Sleeve e m) (f : x.Cells y) :
    (x.bolt w E).Cells (y.bolt w E) :=
  fun i => ((w i).T.right (E i)).map (f i)

variable [Serre.Available.{0}] (x y : Sleeve e m)

def Couple (f : ∀ i, IsoA (x.base i).obj (y.base i).obj) :=
  ∃ g : IsoA x.obj y.obj, x.Reads y p (fun i => (f i).hom) g.hom ∧
    y.Reads x p (fun i => (f i).inv) g.inv

theorem couple (f : ∀ i, IsoA (x.base i).obj (y.base i).obj)
    (v : ∀ i, (p.ink i).Visible (x.base i) (y.base i) (f i).hom ∧
      (p.ink i).Visible (y.base i) (x.base i) (f i).inv)
    (lo : ∀ i, (f i).hom.push (x.clip i).lo = (y.clip i).lo)
    (hi : ∀ i, (f i).hom.push (x.clip i).hi = (y.clip i).hi) :
    Couple p x y f := by
  choose g a t using fun i => lift _ _ (f i) (lo i) (hi i)
  exact ⟨m.plan.iso _ _ g, reads (.of_forall fun i => (v i).1) (.of_forall a),
    reads (.of_forall fun i => (v i).2) (.of_forall t)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Coat.Sleeve

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Slipstream

variable [Serre.Available.{0}]
variable {I D : Type} {M : Machine I} {o : Office M D}
variable {P : Coat.Paper M.R} (d : P.Storage)
variable {ι T : Type} [AddCommGroup D] [CategoryTheory.SmallCategory T]
    {B : Playbill M D ι} {G : DG.Graph}
    {X : Punch B G T}

variable {E : Battery M} {r : ℝ} (p : Slipstream B.edict.st o.toViewer E r)

theorem coupled (x : X.Dot) (a : Stamp M) (hr : 0 < r)
    (h : o.Tight B.edict.st (x.plate a)) (h' : o.Tight B.edict.st (x.plate (a.overdrive E))) :
    Coat.Sleeve.Couple P (((o.kiosk B.edict.st d).sleeve (x.plate a)).bolt p.power E)
      ((o.kiosk B.edict.st d).sleeve (x.plate (a.overdrive E))) (p.pulse (x.crank a E)) := by
  let q : Pair M E (x.plate a) (x.plate (a.overdrive E)) :=
    ⟨x.crank a E, fun i => Knot.step_rewinds M i (Punch.Dot.needle a i)
      (x.patch i) (x.right.box i) (E i), rfl⟩
  let u := o.pin B.edict.st (x.plate a)
  let v := o.pin B.edict.st (x.plate (a.overdrive E))
  refine Coat.Sleeve.couple _ _ _ _ (fun i => x.bolt a p i (d i)) (fun i => ?_) (fun i => ?_)
  · change (p.pulse q.via i).hom.push
      (((p.power i).scales (E i)).exact.sq (u i).clip).lo = (v i).clip.lo
    erw [AF.Exact.sq_lo,(u i).lo,(v i).lo]
    exact p.wraps q i h h' hr true
  · change (p.pulse q.via i).hom.push
      (((p.power i).scales (E i)).exact.sq (u i).clip).hi = (v i).clip.hi
    erw [AF.Exact.sq_hi,(u i).hi,(v i).hi]
    exact p.wraps q i h h' hr false

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Slipstream
