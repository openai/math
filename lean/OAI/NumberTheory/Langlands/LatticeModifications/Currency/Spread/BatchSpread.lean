module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Spread
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal.BatchDeal

/-!
# Viewer comparisons pass to formal batches

Given `Spread` (a comparison of the views, in possibly varying wire gauges)
on each axis, we get one on batches for the same functors.
And if the comparisons intertwine the deals, so do the new ones:
batch wires are biproducts; kernels are defined as intersections of
pullbacks along projections. We can pass this computation through
realization since it is exact, and the projections respect our gauge changes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Spread

open Pair
open scoped Ac
set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

universe u u'

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Abel E]
    {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A}
    {I : Type} [Finite I]

section Swivel

variable {X X' Y Y' : S}
    {α : IsoA (F X) (F X')} {β : IsoA (F Y) (F Y')}

omit [Abel S] in
private lemma form {U : Sb (F (X ⊗ₒ Y))} {V : Sb (F (X' ⊗ₒ Y'))} :
    Swivel d α β U V ↔ ∀ m n : T.Move,
        (A.map (d.move m α.hom) (d.move n β.hom)).pull V = U := by
  constructor
  · intro h m n
    rw [← h.push m n]
    exact (A.mapIso (d.moveIso m α) (d.moveIso n β)).hom_monic.pull_push _
  · intro h
    refine ⟨fun m n _ => ?_⟩
    rw [← h m n]
    exact (A.mapIso (d.moveIso m α) (d.moveIso n β)).hom_epic.push_pull _

private lemma test_meet (ex : F.Exact)
    {U : I → Sb (X ⊗ₒ Y)} {V : I → Sb (X' ⊗ₒ Y')}
    (h : ∀ i, Swivel d α β (F.sub (U i)) (F.sub (V i))) :
    Swivel d α β (F.sub (meet U)) (F.sub (meet V)) := by
  rw [sub_meet ex, sub_meet ex, form]
  intro m n
  rw [pull_meet]
  exact congrArg meet (funext fun i => form.mp (h i) m n)

private lemma test_pull (ex : F.Exact)
    {U : Sb (X ⊗ₒ Y)} {V : Sb (X' ⊗ₒ Y')}
    (h : Swivel d α β (F.sub U) (F.sub V))
    {x x' y y' : S} {a : IsoA (F x) (F x')} {b : IsoA (F y) (F y')}
    {f : Mor x X} {g : Mor y Y} {f' : Mor x' X'} {g' : Mor y' Y'}
    (ha : a.hom ≫ₐ F.map f' = F.map f ≫ₐ α.hom)
    (hb : b.hom ≫ₐ F.map g' = F.map g ≫ₐ β.hom) :
    Swivel d a b (F.sub ((f ⊗ₐ g).pull U)) (F.sub ((f' ⊗ₐ g').pull V)) := by
  rw [form, ex.sub_pull, ex.sub_pull]
  intro m n
  replace ha := congrArg (d.move m) ha
  replace hb := congrArg (d.move n) hb
  simp only [d.move_seq, d.move_passive] at ha hb
  rw [← form.mp h m n, ← Mor.seq_pull, ← Mor.seq_pull]
  rw [← A.map_passive, ← A.map_passive, ← A.map_seq, ← A.map_seq, ha, hb]
  · exact Active.Commute.passive_right ..
  · exact Active.Commute.passive_left ..

end Swivel

variable [Measured S] [Measured E] {r : T.Region}
  {v w : Venue.{u} d r} {go : AF v.cat.ac w.cat.ac}
  (p : Spread v w go)

section

variable (k : I → w.ix)

def sumGauge : IsoA (F (bipro (fun i => w.hall.wire (k i))))
    (F (bipro (fun i => v.hall.wire (p.pick (k i))))) :=
  (F.biproIso _).trans ((bipro.iso (fun i => p.gauge (k i))).trans (F.biproIso _).symm)

lemma sumGauge_proj (i) : (p.sumGauge k).hom ≫ₐ F.map (bipro.proj _ i) =
    F.map (bipro.proj _ i) ≫ₐ (p.gauge (k i)).hom := by
  change ((F.biproIso _).hom ≫ₐ bipro.map _ ≫ₐ (F.biproIso _).inv) ≫ₐ _ = _
  rw [Mor.seq_assoc, Mor.seq_assoc, AF.biproIso_inv_proj, bipro.map_proj,
    AF.biproIso_hom_proj_seq]

def sumRead : AI (afSum (fun i => v.hall.view (p.pick (k i))))
    (go.seq (afSum (fun i => w.hall.view (k i)))) :=
  sumAI (fun i => p.read (k i))

lemma sum_spectate (a : S) :
    A.wr (p.sumGauge k).hom a ≫ₐ (Atom.weigh (fun i => v.hall.atom (p.pick (k i))) a).hom ≫ₐ
      bipro.map (fun i => ((p.read (k i)).app (v.hall.w a)).hom) ≫ₐ
      bipro.map (fun i => (w.hall.view (k i)).map (p.seed.app a).hom) =
    (Atom.weigh (fun i => w.hall.atom (k i)) a).hom := by
  refine bipro.ext_in fun i => ?_
  erw [bipro.map_seq_map, Mor.seq_assoc, Mor.seq_assoc, bipro.map_proj,
    ← Mor.seq_assoc (Atom.weigh (fun i => v.hall.atom (p.pick (k i))) a).hom,
    Atom.weigh_proj (fun i => v.hall.atom (p.pick (k i))),
    Atom.weigh_proj (fun i => w.hall.atom (k i)), Mor.seq_assoc]
  erw [← Mor.seq_assoc, ← A.wr_passive, ← A.wr_seq, sumGauge_proj,
    A.wr_seq, A.wr_passive, Mor.seq_assoc]
  exact congrArg (_ ≫ₐ ·) (p.spectate (k i) a)

end

def pickBatch : Batch w.hall → Batch v.hall
  | .unit i => .unit (p.pick i)
  | @Batch.sum _ _ _ _ _ _ _ k => .sum (p.pick ∘ k)

def batch : Spread v.batch w.batch go where
  pick := p.pickBatch
  gauge
    | Batch.unit i => p.gauge i
    | @Batch.sum _ _ _ _ _ _ _ k => p.sumGauge k
  seed := p.seed
  read
    | Batch.unit i => p.read i
    | @Batch.sum _ _ _ _ _ _ _ k => p.sumRead k
  spectate i a := by
    cases i with
    | unit i => exact p.spectate i a
    | sum k => exact p.sum_spectate k a

variable {p}
  {v' w' : Venue.{u'} d r} {go' : AF v'.cat.ac w'.cat.ac}
  {q : Spread v' w' go'} {M : Type}
  {c : Deal v.hall v'.hall M} {b : Deal w.hall w'.hall M}

lemma Paired.batchL (h : p.Paired q c b) (ex : F.Exact) :
    p.batch.Paired q c.batchL b.batchL where
  test i j ω := by
    cases i with
    | unit i => exact h.test i j ω
    | sum k =>
      change Swivel d (p.sumGauge k) (q.gauge j) (F.sub (meet _)) (F.sub (meet _))
      refine test_meet ex fun i => ?_
      exact test_pull ex (h.test (k i) j ω) (p.sumGauge_proj k i) (by simp)
  mass i j := by
    cases i with
    | unit i => exact h.mass i j
    | sum k =>
      ext ω
      exact finsum_congr (fun i => congrFun (h.mass (k i) j) ω)

lemma Paired.batchR (h : p.Paired q c b) (ex : F.Exact) :
    p.Paired q.batch c.batchR b.batchR where
  test i j ω := by
    cases j with
    | unit j => exact h.test i j ω
    | sum k =>
      change Swivel d (p.gauge i) (q.sumGauge k) (F.sub (meet _)) (F.sub (meet _))
      refine test_meet ex fun j => ?_
      exact test_pull ex (h.test i (k j) ω) (by simp) (q.sumGauge_proj k j)
  mass i j := by
    cases j with
    | unit j => exact h.mass i j
    | sum k =>
      ext ω
      exact finsum_congr (fun j => congrFun (h.mass i (k j)) ω)

lemma Paired.batch (h : p.Paired q c b) (ex : F.Exact) :
    p.batch.Paired q.batch c.batch b.batch :=
  (h.batchR ex).batchL ex

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Spread
