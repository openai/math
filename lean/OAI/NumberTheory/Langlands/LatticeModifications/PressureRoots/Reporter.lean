module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Prize
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Word.Newsstand
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Transcript
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.TailAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.VitalOne
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Postscript
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Payment
import OAI.NumberTheory.Langlands.LatticeModifications.Census.Radiant.Warrant
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Relay.Press
import OAI.NumberTheory.Langlands.LatticeModifications.Census.Shines.SeatPlate
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Plate
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Watcher.Arrival

/-!
# Reporting trial estimates

We compare the price statement to the ward of Beat.
To prove rank, fix a sheet and work first at Home.
Settlement pays the section estimate from a plaque-extension rig.
The tab equality (`Beat.collapse`) transports this bound
to the chosen bank. Finally the relay brings it through to the assay.
Note the measurements (including heights) don't depend on the
plaque extension.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
open Filter Campaign Wall

variable [GenericKit.{0}] [Serre.Available.{0}]
  {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {Λ : Lab S p}
  {f : Fleet R p} {c : Census}

omit [GenericKit] [Serre.Available] in
open AG in
private lemma cost_shift {R : Roster} {S : Shape R} {A : Ordnance S} {X : A.Rig}
    (C : Column X) (d e : VDivR X.farm.param) (u : ℝ) (d')
    (shift : d' - e = Column.trigger X d e u) :
    C.bill d e u = C.σ * ∑ i, if (C.C.row i).eval e < (C.C.row i).eval d'
      then C.C.load (C.polar d) i else 0 := by
  simp only [Column.bill, ← C.positive_trigger, ← shift, map_sub, sub_pos,
    Column.mass, Finset.mul_sum, mul_ite, mul_zero]

open Program in
private lemma difference_nonneg
    {I : Type} {U : UFrame I} [U.CI]
    {y : ℕ → S.QuakeShape}
    {j : Program f U l y} {Ω : Type} [MeasurableSpace Ω]
    {A : Assay j.poses Ω} {s : Ω → f.Single} [Nonempty f.Single]
    (rel : Relay j A s)
    {hv : j.Valid} {b c : j.price} {h g : j.sky → ℝ}
    (hh : Plays hv b h) (hg : Plays hv c g)
    (r : I → Reading Ω) :
    0 ≤ A.difference U.f r b c 0 := by
  rw [Assay.difference]
  unfold Assay.mixed
  simp only [sub_zero]
  refine sub_nonneg.mpr (sub_nonpos.mp (rel.fee_sub_le r hg (hg.max hh) ?_))
  intro e
  unfold value env
  rw [((hg.forms e).max (hh.forms e)).env]
  exact sub_nonpos.mpr (rk_mono le_sup_left)


public structure Reporter (w : Word l) (Λ : Lab S p)
    (f : Fleet R p) (c : Census) (ok : l.Quake → Prop) : Prop where
  drum (b) : Drum b f l c
  radiant : c.Radiant
  vital : f.VitalOne.{0} l
  shelf : f.ShelfLaw l ok
  files : Files l ok c
  season : ∀ z ∈ w.a.slots, ok (w.v.quake z)
  transcript : Transcript f Λ w
  color : w.rise.split (w.guard.fresco w.s w.x ⊤ w.a) = w.printColor

namespace Reporter
variable {w : Word l} {D : Diadem w.rise} {k : Crown D}
  {ok : l.Quake → Prop}
  (h : Reporter w Λ f c ok) (hk : c.accept k)
  (fit : D.Fits w.tags)
  {X : D.Rig} (hx : k.on X)
  (a : Lab.Trial Λ w)

private abbrev ward (hx : k.on X) (a : Lab.Trial Λ w) :=
  k.ward X hx w.guard a.r.station a.U w.a ⊤ (w.guard.views_iff.mpr rfl)

include h in
private lemma L : (ward hx a).L = (w.column k hx).L :=
  congrArg (k.price X hx) h.color

include h hk fit

section
attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul

private lemma repr (d) :
    ∀ᶠ i in a.U.f, let z := w.guard.tags (a.r.v i)
      ∀ x : w.rise.Sites z, ∀ f : (w.rise.scene w.rise.base z).Framed,
        f.strings = Rise.strings w.rise.base x →
        w.height D X d x = w.measure D X x f d := by
  obtain ⟨r,reg⟩ := (h.radiant.toShines.proper hk fit X).regular d
  let v := w.guard.views_iff.mpr rfl
  filter_upwards [(w.guard.watcher a.r.v).close v a.valid.station.v
    (w.guard.sees w.v) r] with i hi z x f₀ he
  change (w.rise.scene w.rise.base z).TagsNear
    (w.rise.scene w.rise.base w.tags) r at hi
  let u := Rise.strings w.rise.base x
  let y := Scene.rep _ (w.rise.scene w.rise.base w.tags) u
  have aux (e) (eq : Scene.Framed.strings e = u) :
      w.measure D X x e d = X.M.read X.r D.stamp.t y (w.rise.stone _ x) d := by
    apply (k.cal fit X).plate d hi.symm
    · intro z hz; exact reg.plateau _ le_rfl _ _ _ hz
    · rw [eq]; exact (hi.rep_cross u).symm
  exact (aux _ (Scene.costume_strings ..)).trans (aux f₀ he).symm
end

private lemma shadow (d) :
    Shadows a.U (a.b.tier a.r.station w.a) (w.costs D X a.r d)
      ((ward hx a).fee d) := by
  have eq : (ward hx a).fee d = voice (w.costs D X a.r d) :=
    h.radiant.toShines.fee hk X hx w.guard _ fit a.valid.station ⊤ d
  have air : Airworthy (w.costs D X a.r d) :=
    (w.bounded k X d).imp fun _ bd _ => bd _ _
  refine ⟨fun _ => ?_, fun x _ => eq.symm ▸ air.tendsto x⟩
  obtain ⟨B,bd⟩ := air
  exact ⟨B,.of_forall fun x _ => le_trans (le_abs_self _) (bd x)⟩

private lemma beat {v : Viewport a.U} (width : ∀ i, v.width i = 1) :
    Beat (a.program f v) (ward hx a) := by
  have := h.transcript.single
  have := a.valid.ci
  exact h.drum a.b a.r.station a.valid.station width w.guard hk fit X hx _

omit hk fit in
private lemma cost :
    w.volume = (ward hx a).σ * (ward hx a).C.gross (ward hx a).L := by
  rw [h.L]
  exact w.gross k hx

private lemma price : w.volume = w.s.wage w.x ⊤ w.a := by
  obtain ⟨X,hx⟩ := k.nonempty
  obtain ⟨a⟩ := Λ.trial_nonempty w
  obtain ⟨_,_,rel⟩ := h.transcript a
  exact (h.cost hx a).trans (h.beat hk fit hx a rel.width).price

open AG in
public theorem edition [HaveLandings] [HaveLayout]
    (auction : Statute.Auction X (k.lamp X w.tags)) :
    w.Edition D X (w.column k hx) Λ where
  calibrated := k.cal fit X
  repr a := h.repr hk fit a
  bounded := w.bounded k X
  honest := k.crop_honest X
  degree := w.gross_sum k hx
  forecast a r cloud := by
    obtain ⟨v,s,rel⟩ := h.transcript a
    have := h.transcript.single
    have := a.valid.ci
    have b := h.beat hk fit hx a rel.width
    have sh := h.shadow hk fit hx a
    apply Column.Report.story
    refine
      { honest := k.crop_honest X
        sign := (w.s.sigma_pos w.a).le
        bounded := fun d => (w.bounded k X d).imp fun _ bound _ => bound _ _
        nonneg := fun d e => difference_nonneg rel (b.gavel.plays (sh d)) (b.gavel.plays (sh e)) r
        relative := fun d e => rel.relative_of r b.gavel (sh d) (sh e)
        rank := fun d e u _ open_ => ?_ }
    -- Reduce to the shifted tail estimate at Home.
    refine rel.rank_of r b.gavel (sh d) (sh e) (fun i => ?_)
    rw [b.collapse, b.collapse]
    have hot :=
      h.vital a.r.station (fun j => (i j).D) (fun j => (i j).has) v ⊤
        a.valid.station (b.valid i)
        ((funext rel.width).symm ▸ tendsto_const_nhds)
    have war := h.radiant.warrant hk X hx w.guard w.guard.views fit hot
    -- Translate to the auction at d' (d minus u), e.
    let W := ward hx a
    let C := w.column k hx
    let d' := d + (-u / W.depth) • VDivR.scalar _
    have shift : d' - e = Column.trigger X d e u := by
      dsimp only [d', Column.trigger]
      rw [neg_div, neg_smul]
      rfl
    let J := W.L - X.farm.cl d'
    have pol : J = C.polar d := by
      dsimp only [J, W, d', C, Column.polar]
      rw [h.L, map_add, map_smul, Farm.cl_scalar, smul_zero, add_zero]
    have ask := auction cloud W.L d' e (by
      change OpenWall _ (d' - e) J
      rw [shift, pol]
      exact open_)
    change TailLE _ _ (C.bill d e u)
    have cost : C.bill d e u = W.bill J d' e := by
      rw [Ward.bill, pol]
      exact cost_shift C d e u d' shift
    rw [cost]
    exact war.tail_ask ((w.guard.watcher _).home _ _ _ _) ask

omit hk fit in
public theorem bulletin : Λ.Bulletin w := by
  obtain ⟨_,k,hk,fit⟩ := h.files w.rise w.tags
    (fun i => (w.gallery i i.prop).legal)
    (fun i => (w.gallery i i.prop).tags)
    (fun i => h.season i i.prop)
  obtain ⟨X,hx⟩ := k.nonempty
  have := h.transcript.single
  refine
    { sound := fun a => ?_
      absolute := fun a r => ?_
      saturation := fun a r _ => ?_
      growing := fun q _ r _ hr b => h.transcript.uniform q r hr b (fun U hv => ?_) }
  · obtain ⟨_,_,rel⟩ := h.transcript a
    have := a.valid.ci
    exact rel.sound
  · obtain ⟨_,_,rel⟩ := h.transcript a
    have := a.valid.ci
    have b := h.beat hk fit hx a rel.width
    rw [h.cost hx a]
    refine rel.upper_of r b.gavel b.weak ?_
    rw [sub_self]
    exact X.farm.special.gd.weak.zero_mem
  · obtain ⟨_,_,rel⟩ := h.transcript a
    have := a.valid.ci
    have b := h.beat hk fit hx a rel.width
    rw [h.price hk fit]
    exact rel.saturates_of r b.gavel (b.shelf h.shelf a.valid.station h.season rel.width)
  have := hv.ci
  obtain ⟨v,width⟩ := viewport U
  rw [h.price hk fit]
  exact ⟨v,width,growth h.shelf h.files (h.drum b) hv.station h.season width⟩

end Reporter
end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
