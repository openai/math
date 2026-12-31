module

public import OAI.NumberTheory.Langlands.LatticeModifications.Guilloche.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway.Nexus

/-!
# Family comparison of economic vouchers

In moving along a clear angle with a contest of Years, the economic vouchers
of the source and target are matched across this very physical comparison.

A related lemma on tags of signed-page kernels: `Tailor.Cursor.reads_signs`.
Here the criterion is on the vouchers directly, jointly for economic
single and pair recipes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Guilloche
open scoped Ac
open Supply Dust

open Couture WireSys

variable {I : Type} {V : UFrame I}

section
variable {K : Ac.{0}} [Tensor K] {S : WireSys K} {T : I → WireSys K} {A B : K}

structure Mirror (j : S.Junction T) (x : Voucher S A) (y : ∀ i, Voucher (T i) A) : Prop where
  ink : j.rel x.ink (fun i => (y i).ink)
  nil : j.rel x.nil (fun i => (y i).nil)

lemma Mirror.pair {j : S.Junction T} (ok : j.Valid V)
    {x : Voucher S A} {x' : Voucher S B} {y y'}
    (h : Mirror j x y) (h' : Mirror j x' y') :
    Mirror j (x.pair x') (fun i => (y i).pair (y' i)) where
  ink := ok.inf (ok.sup (ok.cyl _ h.ink) (ok.map _ (ok.cyl _ h'.nil)))
                (ok.sup (ok.cyl _ h.nil) (ok.map _ (ok.cyl _ h'.ink)))
  nil := ok.sup (ok.cyl _ h.nil) (ok.map _ (ok.cyl _ h'.nil))

end

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {g : Foundry B S} {X Y : WireSys B.N}
  {r : (B.script S X).Record}
  {b : I → (B.script S Y).Record}

lemma passive_mirror {k : X.Junction (fun _ : I => Y)} (ok : k.Valid V)
    (names : r.tray.Names)
    (plan : ∀ w, w ⊆ r.tray.sigils → k.rel (r.plan w) (fun i => (b i).plan w))
    {A} (ha : A ⊆ r.tray.kit.tokens) :
    Mirror k.op (passive g r A)
      (fun i => passive g { b i with tray := r.tray } A) := by
  let c := r.tray.cell A
  have fit : c.Fits r.tray.badges := names.fits ha
  have null {ι : Type} [Fintype ι] (d : ι → Badges) (sub : ∀ i, d i ⊆ r.tray.badges) :
      k.op.rel (g.nulls X r c.G d) (fun i => g.nulls Y { b i with tray := r.tray } c.G d) := by
    unfold Foundry.nulls Foundry.raw
    apply ok.op.finset_inf
    intro z _
    exact ok.op.pre _ (ok.op.cyl _ (ok.op.cyl _
      (Junction.op_rel.mpr (plan _ (Badges.withZoom_mono (sub z))))))
  exact ⟨ok.op.pre _ (null _ (fun i =>
          Finset.union_subset fit.sub (Finset.mem_powerset.mp (fit.grains i.mates.mem)))),
    null _ (fun _ => fit.sub)⟩

variable {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op} [Reamp.{0}]

/-- Angle comparison, at any admitted records. Physical facet sees both
single and pair vouchers; in particular compatibility through cylinders on
all spectators, by validity. The target family uses the common tray in this
formula (agrees almost everywhere with target tray by `Admits.reaches`). -/
theorem angle [RankQuotients.{0}]
    (h : Hallway M g) (d : RankDress X.op M) (w : I → Look M Y) (p : I → X.Spec Y)
    (clear : Crystal V (fun i => (w i).special.comp (p i).op))
    (adm : (h.tour d V w p).Admits V r b) :
    let j := facet V (fun i => (w i).leg d (p i))
    let x := h.look d
    let L := slip g x.y x.v r
    let R i := slip g (w i).y (w i).v { b i with tray := r.tray }
    j.Valid V ∧
      (∀ A, A ⊆ r.tray.kit.tokens →
        Mirror (facet V p).op (passive g r A) (fun i => passive g { b i with tray := r.tray } A)) ∧
      (∀ A, A ⊆ r.tray.kit.tokens → Mirror j (L A) (fun i => R i A)) ∧
      (∀ A D, A ⊆ r.tray.kit.tokens → D ⊆ r.tray.kit.tokens →
        Mirror j ((L A).pair (L D)) (fun i => (R i A).pair (R i D))) := by
  intro j x L R
  have cursor := d.course_cursor h.seed h.test h.shop V (fun i => (w i).y)
    (fun i => (w i).v) (fun i => (w i).shine) p
  have ok : j.Valid V :=
    Crystal.valid (d.crystal_ascent V (fun i => (w i).y) (fun i => (w i).v)
      (fun i => (w i).shine) p clear)
  have pass (A) (ha : A ⊆ r.tray.kit.tokens) :
      Mirror (facet V p).op (passive g r A) (fun i => passive g { b i with tray := r.tray } A) :=
    passive_mirror (Crystal.valid (Crystal.of_op clear.of_comp)) adm.sound.names adm.runs ha
  have mir (A) (ha : A ⊆ r.tray.kit.tokens) : Mirror j (L A) (fun i => R i A) :=
    ⟨(h.tour_tracks d w p).mp (cursor.tracks (pass A ha).ink),
     (h.tour_tracks d w p).mp (cursor.tracks (pass A ha).nil)⟩
  exact ⟨ok,pass,mir,fun A D ha hd => Mirror.pair ok (mir A ha) (mir D hd)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Guilloche
