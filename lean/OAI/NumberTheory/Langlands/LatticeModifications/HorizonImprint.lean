module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tailor.Quotes
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Look
import OAI.NumberTheory.Langlands.CoutureCourse
import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress.Sew
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Guilloche.Spine

/-!
# Recovering the ordinary imprint in a rank model
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress

open scoped Ac

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {b : ChartBook Ω} {M : PackOn b B.N.op} [Reamp.{0}]
  {g : Foundry B S} {W : WireSys B.N} (d : RankDress W.op M)
  {r t : Ω.Region}

theorem reflectKernel {A} {Y} {f : Mor (d.expand A) Y} {p : W.op.pred A}
    (h : d.port.tag (X := A) (((d.armor.eye ()).eval.map f).ker) = d.special.sp p) :
    (d.m.wire.contract.map f).ker = d.m.cut p := by
  apply d.console.faithful.sub_injective
  rw [d.console.scales.exact.sub_ker]
  exact h.trans (d.special_sub _)

theorem imprint {m : (B.script S W).Record} {A : Badges} {Y}
    {f : Mor (d.expand ((g.mill m.tray).b.v A)) Y}
    (h : (d.tailor r t).Releases g m A f) :
    (d.m.wire.contract.map f).ker = d.m.cut (g.raw W m A) :=
  d.reflectKernel (h.ker ())

end OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress

namespace OAI.NumberTheory.Langlands.LatticeModifications.Horizon.QuoteTransfer

open Supply Couture
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  (g : Foundry B S) {X Y : WireSys B.N} (p : X.Spec Y)
  {x : (B.script S X).Plan} {y : (B.script S Y).Plan}
  {T : Tray} {A : Badges}

theorem passive (r t) (q : ∀ w, w ⊆ T.sigils → p.sp (x w) = y w)
    (h : A ⊆ T.badges) :
    p.op.sp (g.raw X ⟨T, x, r⟩ A) = g.raw Y ⟨T, y, t⟩ A := by
  let w := A.withZoom T.badgeZoom
  exact (p.op.sp_cyl (g.ribbon.v w) (X.toOp _ (x w))).trans <|
    congrArg (fun s => Y.op.ten.cyl (g.ribbon.v w) (Y.toOp _ s))
      (q w (Badges.withZoom_mono h))

variable {Ω : Store.{0}} {b : ChartBook Ω} {M : PackOn b B.N.op} [Reamp.{0}]
  (d : RankDress X.op M) (z : Look M Y)

theorem active (r t) (q : ∀ w, w ⊆ T.sigils → p.sp (x w) = y w)
    (h : A ⊆ T.badges) :
    (z.leg d p).sp (d.special.sp (g.raw X ⟨T, x, r⟩ A)) =
      z.special.sp (g.raw Y ⟨T, y, t⟩ A) :=
  (d.climb_special z.y z.v z.shine p _).trans
    (congrArg _ (passive g p _ _ q h))

end OAI.NumberTheory.Langlands.LatticeModifications.Horizon.QuoteTransfer

namespace OAI.NumberTheory.Langlands.LatticeModifications.Horizon.InputGate
/-!
Kernel on the input of ordinary multiplication. Shown for any two split epis;
specialization and sum-of-cylinders formula via the same spine lemma as E-Gear.
-/
open Guilloche
open scoped Ac
noncomputable section

variable {K : Ac.{0}} [Tensor K] {A B : K}
  {L C : Ac.{0}} [Tensor L] [Abel C] [Measured C] {F : AF L C}
  (p : Porthole F) (T : TFun K L)
  {X Y : L} (f : Mor (T A) X) (g : Mor (T B) Y)

abbrev knot : (p.pull T).sys.pred A := (p.pull T).tag (F.map f).ker

abbrev pair : Mor (T (A ⊗ₒ B)) (X ⊗ₒ Y) := (T.mul A B).inv ≫ₐ f ⊗ₐ g

private lemma pair_epi (i : f.SplitEpi) (j : g.SplitEpi) : (pair T f g).SplitEpi := by
  obtain ⟨u, hu⟩ := i
  obtain ⟨v, hv⟩ := j
  use u ⊗ₐ v ≫ₐ (T.mul _ _).hom
  simp [pair, tMap_seq_tMap, hu, hv]

@[expose] def sum (S : WireSys K) (a : S.pred A) (b : S.pred B) : S.pred (A ⊗ₒ B) :=
  S.ten.cyl B a ⊔ S.ten.lcyl A b

private theorem emb_sum {S S' : WireSys K} (e : S.Emb S') (a : S.pred A) (b : S.pred B) :
    e (sum S a b) = sum S' (e a) (e b) := by
  unfold sum TensorPP.lcyl
  rw [e.app_sup, e.app_cyl, e.app_map, e.app_cyl]

private abbrev core (h : f.SplitEpi) : Spine (T A) X :=
  ⟨X, f, h.choose, h.choose_spec, aid X, aid X, by simp⟩

private abbrev split : Voucher (p.pull T).sys A := ⟨⊤, knot p T f⟩

private lemma plain (h : f.SplitEpi) :
    (core T f h).voucher p T = split p T f := by
  apply Voucher.ext
  · change p.sys.pre f (p.sys.map (aid X) ⊤) = ⊤
    simp
  · exact (F.map f).pull_bot

private theorem knot_pair (i : f.SplitEpi) (j : g.SplitEpi) :
    knot p T (pair T f g) = sum (p.pull T).sys (knot p T f) (knot p T g) := by
  change _ = ((split p T f).pair (split p T g)).nil
  rw [← plain p T _ i, ← plain p T _ j, Spine.pair]
  exact (F.map (pair T f g)).pull_bot.symm

private lemma balanced (i : f.SplitEpi) (j : g.SplitEpi) :
    (split p T f).Balanced (split p T g) := by
  rw [← plain p T _ i, ← plain p T _ j]
  exact Spine.balanced ..

variable {L' C' : Ac.{0}} [Tensor L'] [Abel C'] [Measured C'] {F' : AF L' C'}
  (p' : Porthole F') (T' : TFun K L')
  {X' Y' : L'} (f' : Mor (T' A) X') (g' : Mor (T' B) Y')

private theorem specialize
    (i : f.SplitEpi) (j : g.SplitEpi) (i' : f'.SplitEpi) (j' : g'.SplitEpi)
    (s : (p.pull T).sys.Spec (p'.pull T').sys)
    (a : s.sp (knot p T f) = knot p' T' f')
    (b : s.sp (knot p T g) = knot p' T' g') :
    s.sp (knot p T (pair T f g)) = knot p' T' (pair T' f' g') := by
  rw [knot_pair _ _ _ _ i j, knot_pair _ _ _ _ i' j']
  exact (Voucher.Specializes.pair (s := s) ⟨s.sp_top, a⟩ ⟨s.sp_top, b⟩
    (balanced p T _ _ i j) (balanced p' T' _ _ i' j')).nil

end

open Couture

variable {B : Backdrop} {X Y : WireSys B.N}
  {Ω : Store.{0}} {b : ChartBook Ω} {M : PackOn b B.N.op} [Reamp.{0}]
  (d : RankDress X.op M) (z : Look M Y) (p : X.Spec Y)

/-- Compatible readings through quotient arrows on an ambient wire. -/
structure Origin {A : B.N.op} (N : X.op.pred A)
    {C D} (f : Mor (d.expand A) C) (g : Mor (z.y.wire A) D) : Prop where
  epiL : f.SplitEpi
  epiR : g.SplitEpi
  left  : knot (d.armor.port ()) d.expand f = d.special.sp N
  right : knot (z.y.a.port z.v) z.y.wire g = z.special.sp (p.op.sp N)

variable {d z p}

namespace Origin
variable {A A' : B.N.op} {N : X.op.pred A} {N' : X.op.pred A'}
  {C C' D D'} {f : Mor (d.expand A) C} {g : Mor (z.y.wire A) D}
  {f' : Mor (d.expand A') C'} {g' : Mor (z.y.wire A') D'}

theorem model (h : Origin d z p N f g) :
    (d.m.wire.contract.map f).ker = d.m.cut N :=
  d.reflectKernel h.left

theorem leg (h : Origin d z p N f g) :
    (z.leg d p).sp (knot _ _ f) = knot _ _ g := by
  rw [h.left, h.right]
  exact d.climb_special z.y z.v z.shine p _

theorem tensor (h : Origin d z p N f g) (h' : Origin d z p N' f' g') :
    Origin d z p (sum X.op N N') (pair d.expand f f') (pair z.y.wire g g') := by
  have k : knot _ _ (pair d.expand f f') = d.special.sp (sum X.op N N') := by
    rw [knot_pair _ _ _ _ h.epiL h'.epiL, h.left, h'.left]
    exact (emb_sum d.direct.base N N').symm
  refine ⟨pair_epi _ _ _ h.epiL h'.epiL, pair_epi _ _ _ h.epiR h'.epiR, k, ?_⟩
  rw [← specialize _ _ _ _ _ _ _ _ h.epiL h'.epiL h.epiR h'.epiR
    (z.leg d p) h.leg h'.leg, k]
  exact d.climb_special z.y z.v z.shine p _

end Origin

open Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {g : Foundry B S} {s : g.Shop}
  {x : (B.script S X).Plan} {y : (B.script S Y).Plan}
  {T : Tray} {A : Badges} {i j : Ω.Region} {r t : Scale}

/-- Apply also to pairs via `Origin.tensor`. -/
theorem origin
    (a : (d.tailor i j).Quotes s ⟨T, x, r⟩)
    (c : z.y.Quotes s ⟨T, y, t⟩)
    (q : ∀ w, w ⊆ T.sigils → p.sp (x w) = y w)
    (h : A ⊆ T.badges) :
    Origin d z p (g.raw X ⟨T, x, r⟩ A)
      ((s.chart (d.tailor i j) ⟨T, x, r⟩).π A) ((s.chart z.y ⟨T, y, t⟩).π A) := by
  refine ⟨(a.pi h).split, (c.pi h).split, (a.pi h).ker (), ?_⟩
  exact ((c.pi h).ker z.v).trans (congrArg _ (QuoteTransfer.passive g p r t q h).symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Horizon.InputGate
