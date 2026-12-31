module
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Settles
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Program.PackTest
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Push

/-!
# Prefix legacy import
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Legacy.Link
open _root_.CategoryTheory DG PIT Cube

variable {I : Type} {B : Machine I} {D D' : Type} [AddCommGroup D] [AddCommGroup D']
  {R : Turret} {l : Legacy R B D D'}
  {ι ι' : Type} {e : Edict B D ι} {E : Edict (R.machine B) D' ι'}
  {h : l.Link e E} {w : E.Packet}

namespace Fits
variable (p : h.Fits w)

/-- Import and attach a static prefix w. -/
@[instance_reducible]
def act (p : h.Fits w) : e.Packet ⥤ E.Packet :=
  Program.acted h.inc p

set_option backward.isDefEq.respectTransparency.types false in
instance : p.act.Additive := by unfold act; infer_instance

lemma arrow {a b : e.Packet} {f} (go : e.program.Go false a.val b.val f) :
    p.act.map (e.program.arrow a b f) =
      E.program.arrow (h.prepend p a) (h.prepend p b) ((l.act f).wl w.val.box) := by
  unfold act Program.acted
  dsimp only
  erw [h.map_arrow go, Program.whisk_arrow _ _ (h.go go b.ok)]
  rfl


private lemma act_rel {C : Type} [SmallCategory C]
    (F G : C ⥤ E.Packet) (he : F = G)
    (d : ∀ y, Program.Compatible w (F.obj y)) :
    ∃ d' : ∀ y, Program.Compatible w (G.obj y),
      Program.acted F d = Program.acted G d' := by subst he; exact ⟨d,rfl⟩

@[instance_reducible]
def morphism (p : h.Fits w) :
    e.program.test.Morphism E.program.test where
  f := p.act
  add := inferInstanceAs p.act.Additive
  preserves := by
    rintro _ ⟨n,X,r,t,rfl⟩
    rw [map_tot]
    have m := h.runs r
    obtain ⟨d,eq⟩ := act_rel _ _ (h.cube_inc r) (fun s => p _)
    change r.cube ⋙ p.act = _ at eq
    rw [eq, ← Program.Runs.cube_wl]
    exact ((h.tile t).wl m w.ok).rel _


@[instance_reducible]
def up (p : h.Fits w) :
    e.program.test.Up E.program.test where
  f := p.act
  add := inferInstanceAs p.act.Additive
  preserves _ t := E.program.test.null_of_rel (p.morphism.preserves _ t)

/-- Prefix legacy, as an enhanced functor. -/
def front (p : h.Fits w) :=
  p.up.lift

variable [Test.PushLaw]

lemma front_gen :
    Nonempty (e.program.test.gen ⋙ p.front.h ≅ p.act ⋙ E.program.test.gen) :=
  p.up.lift_gen

omit [Test.PushLaw] in
private lemma on_object {A B C D : Type} [SmallCategory A] [SmallCategory B]
    [SmallCategory C] [SmallCategory D] {g : A ⥤ C} {F : C ⥤ D} {m : A ⥤ B} {d : B ⥤ D}
    (j : g ⋙ F ≅ m ⋙ d) {t : A → B} (h : m.obj = t) :
    ∃ i : ∀ a, F.obj (g.obj a) ≅ d.obj (t a),
      ∀ a b (f : a ⟶ b) (k : t a ⟶ t b), HEq (m.map f) k →
      F.map (g.map f) ≫ (i b).hom = (i a).hom ≫ d.map k := by
  subst t
  exact ⟨j.app, fun a b f _ h => by rw [← eq_of_heq h]; exact j.hom.naturality f⟩

lemma over : h.Over w p.front := by
  obtain ⟨j⟩ := p.front_gen
  obtain ⟨i,r⟩ := on_object j (t := h.prepend p) rfl
  exact ⟨p,i,fun a b f g => r _ _ _ _ (heq_of_eq (p.arrow g))⟩

end Fits

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Legacy.Link


namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Duo

open PIT Supply Wall

variable {r : Roster} {S : Wall.Shape r}
  {I : Type} {B : Machine I} {x y : Pod S B} {v : Arena S B}
  {p : Duo x y v} {a : v.Bids}
  (h : p.Links a)

/-- Legacy packet of passive test, retagged for aperture contribution.
The width and wire are unchanged. -/
@[instance_reducible]
def cap (h : p.Links a) (j : ℚ) (b : x.edict.Packet) :
    (v.edict a).Packet :=
  let t := h.left.packet b
  let d := v.m.climb (Sway.const v.U j)
  ⟨⟨t.val.box, { t.val.tag with yaw := d + t.val.tag.yaw }⟩, by
    have u := t.ok
    exact ⟨⟨⟨u.approaches, u.allowed, u.term⟩, u.usage, u.bound⟩, trivial⟩⟩

lemma rank_cap (j) (b) :
    (v.test a).rank (cap h j b) = x.test.rank b :=
  h.left.rank_packet b

lemma label_cap (j : ℚ) (b : x.edict.Packet) (a₀ w : ℚ)
    (wid : b.val.tag.width = w • x.F.extend x.H)
    (yaw : b.val.tag.yaw = 0) :
    (v.test a).label (cap h j b) = v.target x a₀ j (w + a₀) := by
  change v.head.label b.val.tag.width (v.m.climb (Sway.const v.U j) +
    (v.legacy p.left).yaw b.val.tag.yaw) = _
  rw [yaw,map_zero,add_zero,wid]
  simpa only [Sway.limit_const, add_sub_cancel_right] using
    (v.m.label_target x.H a₀ (w + a₀) (Sway.const v.U j))

lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Rees.slot_disjoint
    {F G : Face} (dj : Disjoint F.slots G.slots)
    {A C : Tokens} (u : A.Fits F) (v : C.Fits G) :
    Disjoint A C :=
  Finset.disjoint_left.mpr fun _ s t =>
    Finset.disjoint_left.mp dj (u.1 _ s) (v.1 _ t)

open Filter
lemma cap_fits (dj : Disjoint x.F.slots y.F.slots) (j) (b) :
    h.right.Fits (cap h j b) := by
  intro c
  refine ⟨(cap h j b).ok.toParcel.mul (h.right.packet c).ok.toParcel ?_, trivial⟩
  have eq₁ : (cap h j b).val.box.use = b.val.box.use ∘ Prod.snd := rfl
  have eq₂ : (h.right.packet c).val.box.use = c.val.box.use ∘ Prod.snd := rfl
  unfold Fresh
  rw [eq₁,eq₂]
  exact ((h.left.tendsto.eventually b.ok.allowed.fits).and
    (h.right.tendsto.eventually c.ok.allowed.fits)).mono fun _ z =>
      Rees.slot_disjoint dj z.1 z.2


lemma Links.swap (h : p.Links a) : p.flip.Links a :=
  ⟨h.right,h.left⟩

variable [Test.PushLaw]

lemma asked (dj : Disjoint x.F.slots y.F.slots)
    (j : ℚ) (jp : 0 < j) (b : x.edict.Packet) (a₀ w : ℚ)
    (wid : b.val.tag.width = w • x.F.extend x.H)
    (yaw : b.val.tag.yaw = 0)
    (rank : x.test.rank b = 1) :
    Asked h.right (v.target x a₀) j (w+a₀)
      (cap h j b) (cap_fits h dj j b).front :=
  ⟨jp, label_cap h j b a₀ w wid yaw, (rank_cap ..).trans rank, (cap_fits h dj j b).over⟩

lemma canAsk (dj : Disjoint x.F.slots y.F.slots)
    (u : x.test.Ranked) (sat : ℚ) :
    CanAsk h.right (v.target x sat) := by
  intro j w jp
  obtain ⟨b,lab,rank⟩ :=
    u.realize (x.P.ledger.label ((w-sat) • x.F.extend x.H) 0) 1 zero_le_one
  change x.P.ledger.label b.val.tag.width b.val.tag.yaw = _ at lab
  rw [← sub_add_cancel w sat]
  refine ⟨_, _, asked h dj j jp b sat _ ?_ ?_ rank⟩
  · have wid := congrArg x.P.ledger.width lab
    have sw : x.F.supports ((w-sat) • x.F.extend x.H) := by
      rw [← map_smul]
      exact x.F.supports_extend _
    rwa [Ledger.width_label _ b.ok.approaches.supports, Ledger.width_label _ sw] at wid
  · simpa only [Ledger.yaw_label] using congrArg x.P.ledger.yaw lab


lemma Links.askable (dj : Disjoint x.F.slots y.F.slots)
    (u : x.test.Ranked) (t : y.test.Ranked) (sat : ℚ) :
    Askable h sat :=
  ⟨canAsk h.swap dj.symm t sat, canAsk h dj u sat⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Duo
