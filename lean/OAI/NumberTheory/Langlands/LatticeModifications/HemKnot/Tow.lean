module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stored
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Hook
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar

/-!
# At the storage knot: Tacks on a sale via the smaller embeddings
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Dust Supply Emission PIT
open scoped Ac

namespace HemKnot
open _root_.CategoryTheory DG ArithmeticShtukas Ketch

variable {I : Type} {K : Ac.{0}} [Tensor K]
  {E : Costumer K} {S T : Theme I}

private theorem peg_onto (x : Rod K Grade) (c : Atom K Grade) :
    Function.Surjective (x.pure c) := by
  intro e
  let f := Car.regrade e (sub_self _)
  let w := x.gear.eta (x.atom c).aux
  refine ⟨f.arr ≫ₐ x.B.F.map w.inv, ?_⟩
  unfold Rod.pure Ent.ofEq
  have h : Car.pure x.gear x.B.A (f.arr ≫ₐ x.B.F.map w.inv) = f := by
    apply Car.ext
    erw [Car.arr_pure, Mor.seq_assoc, ← AF.map_seq, w.inv_hom, AF.map_aid, Mor.seq_aid]
  erw [h]
  simp [f]

variable (k : HemKnot E S T) (U : UFrame I)

@[instance_reducible] def source : Ketch.Deck E S U where
  actor := k.lhs
  view := k.view
  recs := k.m

@[instance_reducible] def target : Ketch.Deck E T U where
  actor := k.rhs
  view := k.view
  recs := k.n

def helix : Helix (k.source U) (.id U) (k.target U) where
  twist i := fixedTwist _ i

theorem helix_valid : (k.helix U).Valid where
  blow := .of_forall (fun i => fixedTwist_valid _ i)
  trays := .of_forall fun _ => show _ = _ from rfl

structure Fitting : Prop where
  hem : k.Hemmed U
  sound : ∀ᶠ i in U.f, (k.m i).Sound
  fresh : ∀ᶠ i in U.f, (k.n i).Sound
  shine : ∀ᶠ i in U.f, ∃ g : E.Glaze, (k.lhs i).Shiny g ∧ (k.rhs i).Shiny g

variable {k U}

private theorem Fitting.loads [ChartKit] (h : k.Fitting U)
    {c d : I → Atom K Grade} (p : ∀ i, ((k.source U).rod i).peg (c i))
    (f : ∀ i, ((k.source U).rod i).entry (c i) (d i))
    (q : ∀ i, ((k.target U).rod i).peg (c i))
    (qp : ∀ᶠ i in U.f, q i = p i) :
    (k.helix U).Loads c d p f q (fun i => (k.seam i).ent (f i)) := by
  filter_upwards [qp, h.hem, h.sound, h.fresh, h.shine] with i ep he sm sn hs
  obtain ⟨g, hx, hy⟩ := hs
  show _ = _
  beta_reduce
  erw [((UFrame.Branch.id U).slice_base _ _ i), ((UFrame.Branch.id U).slice_base _ _ i)]
  erw [ep]
  unfold Deck.tag
  erw [he.lift hx hy sm sn (f i)]
  rfl

variable [Serre.Available.{0}] (k U) (F : Face)

abbrev L₁ := (k.source U).lot F
abbrev L₂ := (k.target U).lot F

variable {k U F}

def send {c d} (f : (k.L₁ U F).Arrow c d) : (k.L₂ U F).Arrow c d where
  shoot := k.seam.shoot f.shoot
  legal := k.seam.legal f.legal

omit [Serre.Available] in
private lemma on_arrow {M : Machine I} {H : Hedge M} {c d} {f g : H.Arrow c d}
    (e : f.shoot = g.shoot) : f = g := by cases f; cases g; cases e; rfl

private lemma Fitting.ticket [ChartKit] (h : k.Fitting U) {c d} (s : Ticket (k.L₁ U F) c d) :
    ∃ t : Ticket (k.L₂ U F) c d,
      t.den = send s.den ∧ t.num = send s.num ∧
      ((k.helix U).manifest F).sends c d s.peg s.num t.peg t.num := by
  have step (i) : ∃ p,
      ((k.L₂ U F).rod i).pure _ p = (send s.den).shoot.val i ∧
      ((k.seam i).Law → p = s.peg i) := by
    by_cases e : (k.seam i).Law
    · exact ⟨s.peg i,(e.ent_ofEq _ rfl _).symm, fun _ => rfl⟩
    obtain ⟨p,hp⟩ := peg_onto ((k.L₂ U F).rod i) (c.atom i) ((send s.den).shoot.val i)
    exact ⟨p,hp,fun b => (e b).elim⟩
  choose q hq qe using step
  have eq : (k.L₂ U F).pure q = (send s.den).shoot := funext hq
  have l := eq.symm ▸ (send s.den).legal
  refine ⟨⟨q,l,send s.num⟩, on_arrow eq, rfl, h.loads _ _ _ ?_⟩
  filter_upwards [h.sound, h.hem] with i sm he
  exact qe i (he.law sm.names)

open Graph

omit [Serre.Available] in
private lemma natural {C : Type} [Category* C] {G : Graph} {x y : G.Rep C}
    (z : x ≅ y) {i j} (e : G.edge i j) :
    Fraction (x.map e) (Rep.isoAt z i) (Rep.isoAt z j) (𝟙 _) (y.map e) := by
  unfold Fraction
  rw [Category.id_comp]
  change _ ≫ x.map e ≫ z.hom.app j = _
  rw [z.hom.naturality]
  exact Iso.inv_hom_id_assoc _ _

variable (k U F)

abbrev morning := k.old.scene U F k.m
abbrev evening := k.fresh.scene U F k.n

abbrev seeds : (k.morning U F).seed.Map (k.evening U F).seed :=
  k.seam.seeds (k.L₁ U F).hedge F.plainHead.eff

theorem shift : Shifted (k.L₁ U F) ((UFrame.Branch.id U).base) (k.L₂ U F) where
  grown c := ⟨c.property.usage, c.property.width, c.property.bound⟩

variable {k U F} [ChartKit]

private lemma Fitting.tacks (h : k.Fitting U)
    {C : Type} [Category* C] {x : (k.morning U F).seed.Rep C}
    {y : (k.evening U F).seed.Rep C} (z : x ≅ y.pre (k.seeds U F)) :
    Nonempty (Tacks ((k.helix U).manifest F)
      (x.pre ((k.L₁ U F).take F.plainHead.eff)) (y.pre ((k.L₂ U F).take F.plainHead.eff))) := by
  let f := (k.L₁ U F).take F.plainHead.eff
  refine ⟨{
    shift := k.shift U F
    iso := fun c a => Rep.isoAt z (f.obj (c,a))
    vertical := fun c _ _ e => ?_
    shunt := ?_ }⟩
  · exact natural z (f.map (.vertical c e))
  intro c d s
  obtain ⟨t,te,tn,a⟩ := h.ticket s
  refine ⟨t,a,fun r => ⟨𝟙 _, inferInstance, ?_, ?_⟩⟩
  · erw [te]
    exact natural z (f.map (.horizontal (G := (k.L₁ U F).core.graph)
      (H := relief F.plainHead.eff) (x := c) (y := c) s.den r))
  · erw [tn]
    exact natural z (f.map (.horizontal (G := (k.L₁ U F).core.graph)
      (H := relief F.plainHead.eff) (x := c) (y := d) s.num r))

lemma Fitting.pulls (h : k.Fitting U)
    {σ : Seal.Mode} {G : ((k.source U).venue σ F).C ⟶ ((k.target U).venue σ F).C}
    (z : ((k.morning U F).gen σ).post G.h ≅
      ((k.evening U F).gen σ).pre (k.seeds U F)) :
    (k.helix U).Pulls σ F G :=
  ⟨k.helix_valid U, h.tacks (y := ((k.evening U F).gen σ)) z⟩

end HemKnot
end OAI.NumberTheory.Langlands.LatticeModifications
