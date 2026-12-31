module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool.Cast
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool.Playbill
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool.Offer
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.DuetPoints
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome

/-! A direct forward comparison in the Finale; cf. `../Author/Album/Spool/Bridge`, Passage. -/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade

open CategoryTheory.Langlands

open Wall Emission
open _root_.CategoryTheory DG
open Supply Lander Author Album Snap _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}
  {b : Album x U} {border : Legend.Patch l}
  {a a' : b.Snap} {f g : Face} {r : ℝ} {c : Seal.Mode}
  {J : Type} {V : UFrame J} {s₀ : Spool x U V}
  [Serre.Available.{0}]
  [LocalCore C] [SemTensor C] [TailTensor C]
  [DayLaw] [BookLaw] [SealLaw] [AlbumLaw] [Price.InitialAPI] [PrintLaw]
  [TillLaw] [Collapse.RateTheorem]

theorem finale_pan (h : s₀.OnStage border) {u : a.Photo} {v : a'.Photo} {k : S.Jog}
    (l : u.Admitted border) (m : v.Admitted border) (jog : k.Runs u.g a.t a'.t u.j)
    (d : a.d ⊆ a'.d)
    (e : Theme.Records.Augment U u.g a.m v.g a'.m r)
    (adm : s₀.stage.Admits c u.g v.g (s₀.records a'))
    {X Y} (i : (s₀.enter u.g a v.g a' c).obj X ≅ Y) :
    Matinee.Pan (u.compare v k) (u.g.extendTo v.g) r
      (s₀.showing u c X) (fun _ => s₀.showing v c Y) :=
  let t := h.sale l.lane m.lane e c
  let y := h.playbill m c
  (((h.offer l m e c jog d).delivers t.source.ready t.source.staffed t.target.staffed
    y.pays.toStable (Theme.Show.Admission.points ⟨t,adm⟩)).paysToward
    y.pays.toStable e.pos.ne' i).pan ((h.playbill l c).valid X) y.valid

end OAI.NumberTheory.Langlands.LatticeModifications.Parade
