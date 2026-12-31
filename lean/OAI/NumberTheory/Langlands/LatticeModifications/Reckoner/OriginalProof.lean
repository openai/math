module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Original
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Race
import OAI.NumberTheory.Langlands.LatticeModifications.TreeRootRecord
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.CategoryTheory.Langlands.ReductionTensor
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Kernel
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.StampCost

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open CategoryTheory.Langlands

open scoped Ac WindowOp
open Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place

set_option autoImplicit false

private theorem mapSurj {C D : Ac.{0}} (u : AF C D) {X Y : C} {f : Mor X Y}
    (e : f.SplitEpi) : (u.map f).SplitEpi := by
  obtain ⟨g,h⟩ := e
  exact ⟨u.map g, by rw [← u.map_seq, h, u.map_aid]⟩

private theorem volEq {C : Ac.{0}} [Abel C] [Measured C] {X Y : C} {f : Mor X Y}
    (e : f.SplitEpi) : len C Y = len C f.ker.quot := by
  obtain ⟨g,h⟩ := e
  have epi : f.Epic := Mor.Epic.of_seq (f := g) (by rw [h]; exact (IsoA.refl _).hom_epic)
  rw [← (len C).rk_epic epi, Length.rk_eq_quot_ker]

private theorem separatesMap {C D : Ac.{0}} [Tensor C] [Tensor D] (u : TFun C D)
    {b : Book C Badge} {A} (h : b.Separates A) : (b.map u).Separates A := by
  intro X Y Z e z disj
  exact (u.mul _ _).hom_isIso.seq (u.map_isIso (h e z disj))

private theorem doubleMap {C D E : Ac.{0}} [Tensor C] [Tensor D] [Tensor E]
    (b : Book C Badge) (u : TFun C D) (v : TFun D E) :
    (b.map u).map v = b.map (u.seq v) := by
  simp only [Book.map, TFun.seq, STFun.seq, AF.seq, IsoA.trans, AF.iso,
    AF.map_seq, Mor.seq_assoc]

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {g : Foundry B S} {s : g.Shop} {l : S.Scope p} {H : Fleet B.rates p}
variable {m : Actual B p} (h : m.Warranty s l H) (r : (m.script S).Record)

attribute [local instance] Podium.minusQ

private abbrev seal' {w : ℝ} (hw : 0 < w) (A) :=
  m.toPodium.stamp h.polished.back h.tuned hw (shade r A)

private theorem factor_eq {w : ℝ} (hw : 0 < w) (A) : (seal' h r hw A).factor = factor r A :=
  m.toPodium.stamp_factor _ _ _ _

private theorem via {w : ℝ} (hw : 0 < w) (A) (E : Sb (win w (course r A))) :
    orthogonal h r A E = (seal' h r hw A).sp E :=
  (m.toPodium.sp_eq _ _ _ _ _).symm

omit [Wires.ExtensionKit] [VelocityKit] in
private theorem rawPairAux {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
    [LocalCore C] [SemTensor C] [TailTensor C] [LengthComplete C] [TensorMeasured (FG C)]
    {N : Ac.{0}} [Tensor N] (f : TFun N (FB C)) {X Y Z : N} (a : Mor (X ⊗ₒ Y) Z)
    (hi : ((f.mul _ _).hom ≫ₐ f.map a).IsIso)
    (x : Sb (gen C (f X))) (y : Sb (gen C (f Y))) (w : ℝ) :
    genRed w ((f.seq (genT C)).wireSys.map a
      ((f.seq (genT C)).wireSys.ten.rect x y)) =
    ((win w).map ((f.mul _ _).hom ≫ₐ f.map a)).push
      ((genRed w x).tensor (genRed w y)) := by
  rw [← genRed_tensor, ← genRed_push hi.strictMono]
  rw [TFun.wireSys_rect]
  change genRed w (((gen C).map (f.map a)).push
    ((aid _ ≫ₐ (gen C).map (f.mul X Y).hom).push _)) = _
  rw [Mor.aid_seq, AF.map_seq, Mor.seq_push]

private abbrev rawPair (A D J : Badges) : Sb (gen m.R.C (course r J)) :=
  m.outpost.sys.map ((B.lib S).mul (shade r A) (shade r D) (shade r J))
    (m.outpost.sys.ten.rect (seed r A) (seed r D))

variable (sound : r.Sound)
include sound

private theorem authorized :
    (h.plate.actor.chart r).Valid r.tray.badges :=
  (h.charter.key (m.issuer h.polished)).shiny.valid r sound

private theorem epi {A} (ha : A ⊆ r.tray.badges) : (claim h r A).SplitEpi :=
  mapSurj _ ⟨_, (authorized h r sound).quotient.split ha⟩

private theorem kernel {A} {w : ℝ} (hw : 0 < w) (ha : A ⊆ r.tray.badges) :
    ((win w).map (claim h r A)).ker = (seal' h r hw A).red (seed r A) :=
  (m.issuer h.polished).kernel h.charter sound ha h.polished.back hw

theorem original : Original h r where
  library := h.ready.library
  ribbon := h.ready.ribbon
  positive A := (seal' h r one_pos A).pos.trans_eq (factor_eq h r one_pos A)
  ribbon_rank A := h.tuned _
  ambient := by
    rw [m.toPodium.flip_cast h.polished.back]
    exact doubleMap ..
  zoom e := e.zoom_in _
  products := Book.Valid.map _ (authorized h r sound).signed.book
  splits := separatesMap _ (authorized h r sound).separates
  epi _ := epi h r sound
  juxtaposition := Book.IsHom.map _ ⟨rfl, fun e => (authorized h r sound).quotient.mul e⟩
  dual _ _ ha hw := (kernel h r sound hw ha).trans (via h r hw _ _).symm
  rank _ w hw := by rw [rk_genRed, max_eq_left hw.le]
  volume A w ha hw := by
    have ne := volEq (mapSurj (win w) (epi h r sound ha))
    rw [kernel h r sound hw ha] at ne
    rw [ne, ← factor_eq h r hw]
    exact (seal' h r hw A).len_quot _
  adjust A _ _ _ hw := by
    rw [via h r hw, via h r hw, ← factor_eq h r hw]
    exact (seal' h r hw A).gap_sp ..
  swap A _ _ _ hw := by
    rw [via h r hw, via h r hw, via h r hw]
    exact (seal' h r hw A).sp_sup ..
  empty A _ hw := (via h r hw _ _).trans (seal' h r hw A).sp_bot
  pre {A D J} e j := by
    have hb := h.ready.library
    have on := (Ordinary.role_iff ..).mp sound.on_tray
    have c : CatWords (shade r A) (shade r D) (shade r J) := e.zoom_in _
    have q : shade r J ⊆ r.tray.sigils := Badges.withZoom_mono j
    have u : (stack r A D J).IsIso :=
      (m.toPodium.cast.mul _ _).hom_isIso.seq
        (m.toPodium.cast.map_isIso ((hb _).mul_iso c q))
    refine ⟨u, ?_⟩
    have aux w : combined r A D J w = genRed w (rawPair r A D J) :=
      (rawPairAux m.toPodium.cast _ u (seed r A) (seed r D) w).symm
    simp_rw [aux]
    constructor
    · intro w
      refine genRed_mono w ((le_inf (on.span hb c.left q) (on.span hb c.right q)).trans_eq ?_)
      exact Book.spanCut_inf_eq _ hb c _ _
    · intro sep w
      exact congrArg (genRed w) (on.assemble hb c
        (by simpa only [shade, Badges.forget_withZoom] using sep) q)
  width w hw := by
    change (Cloud.normalize w).val = _
    simp [Cloud.normalize, hw]
  seed_spark _ _ := rfl
  factor_spark _ w := factor_eq h r (Cloud.normalize w).property _
  stamp _ w _ := (via h r (Cloud.normalize w).property _ _).symm
  send _ _ := rfl

omit sound

section Epoch

open Filter Lander

variable {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}
variable (a : Shooting h.tape U y)

/-- Yearly alignment, from any Booking. -/
theorem record {f : Face} (b : a.Booked f) :
    ∀ᶠ i in U.f, Recorded h a i ∧
      ∀ᶠ j in (a.year i).f, a.year j = a.year i ∧ a.mask j = a.mask i ∧ Recorded h a j := by
  have R : ∀ᶠ i in U.f, Recorded h a i := by
    refine ((b.ok.sound b.under.valid).and b.ok.tray).mono ?_
    rintro i ⟨hr,ht⟩
    have e := (b.back i).trans ht.symm
    refine ⟨hr, ht, ?_, original h _ hr, ?_⟩
    · change { a.m i with tray := (a.back i).tray } = _
      rw [e]
    · exact h.tape.wrap _ _ e.symm (fun _ k => HEq k (h.tape.spark _ _)) HEq.rfl
  refine R.and ?_
  filter_upwards [a.epoch.fixed, b.under.valid.sync, a.epoch.eventually_iff.mp R] with i u v w
  filter_upwards [u,v,w] with j u v w
  exact ⟨u, v.badges.symm, w⟩

end Epoch

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
