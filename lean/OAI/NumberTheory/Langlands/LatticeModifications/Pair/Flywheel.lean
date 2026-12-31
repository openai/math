module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Montage
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.PowerAPI
public import OAI.NumberTheory.Langlands.UFrame.Moves
import OAI.NumberTheory.Langlands.ActionA.RestrictCoherent
public import OAI.NumberTheory.Langlands.ActionA.ModuleRestrict
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Flash to power

An accelerated view with a script implements the θ needed for
programming. The component engine is at the very same scene each
time, with its action restricted to the passive diagonal.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open CategoryTheory.Langlands
open ActionA
open scoped Ac

section
variable {S E : Ac.{0}} [Tensor S] {F : AF S E} {y : ActionA E S}
variable (q : (regular S).ModData y F)

/-- On the engine's cables we realize a wire by acting on F(unit). -/
def spun (a : S) : IsoA (F a) (y (F (tUnit S)) a) :=
  ((q.move (tUnit S) a).trans (F.iso (tLUnit a))).symm

lemma spun_nat {a b : S} (f : Mor a b) :
    F.map f ≫ₐ (spun q b).hom =
      (spun q a).hom ≫ₐ y.map (aid _) f := by
  suffices y.map (aid _) f ≫ₐ (spun q b).inv = (spun q a).inv ≫ₐ F.map f by
    apply (spun q b).inv_isIso.cancel_right.mp
    rw [Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid, Mor.seq_assoc, this, IsoA.hom_inv_seq]
  change _ ≫ₐ (q.move _ _).hom ≫ₐ F.map _ = ((q.move _ _).hom ≫ₐ F.map _) ≫ₐ _
  erw [← Mor.seq_assoc, ← F.map_aid, q.natural,
    Mor.seq_assoc, ← F.map_seq, tLUnit_nat, F.map_seq, Mor.seq_assoc]

lemma spun_inv_mul (a b : S) :
    (y.assoc _ _ _).hom ≫ₐ (spun q (a ⊗ₒ b)).inv =
      y.map (spun q a).inv (aid b) ≫ₐ (q.move a b).hom := by
  change _ ≫ₐ (q.move _ _).hom ≫ₐ F.map (tLUnit _).hom =
    (y.right b).map ((q.move _ _).hom ≫ₐ F.map (tLUnit a).hom) ≫ₐ _
  erw [← Mor.seq_assoc, ← q.assoc, Mor.seq_assoc, Mor.seq_assoc, ← F.map_seq, tAssoc_tLUnit]
  rw [AF.map_seq, Mor.seq_assoc]
  exact congrArg (_ ≫ₐ ·) (q.natural _ _).symm

lemma spun_mul (a b : S) :
    y.map (spun q a).hom (aid b) ≫ₐ (y.assoc _ _ _).hom =
      (q.move a b).hom ≫ₐ (spun q (a ⊗ₒ b)).hom := by
  apply (spun q (a ⊗ₒ b)).inv_isIso.cancel_right.mp
  erw [Mor.seq_assoc, spun_inv_mul, ← Mor.seq_assoc, ← y.map_seq, IsoA.hom_inv, Mor.aid_seq,
    y.map_aid, Mor.aid_seq, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]

end

open DG Pocket Recast Reel

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
    {H : Ac.{0}} [Tensor H] [Abel H] [Measured H] [TensorMeasured H]
    {E : Ac.{0}} [Abel E] [Measured E]
    {F : AF (world U H) E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
    {C : DGCat.{0}} [Stable C] {J : Type*} {v : Album F C.triCat J} {y : ActionA E (world U H)}
    {K : BUP U (fun _ => C)}


namespace Recast
variable (z : Recast F) (q : (regular _).ModData y F)

include z q
lemma line_ok (v : world U H) :
    (plan U E).ok (fun i => y (F (tUnit _)) (diagonal U (v.rep i))) :=
  (plan U E).ok_epic (fun _ => (spun q _).hom)
    (fun _ => (spun q _).hom_epic) (z.ok v)

abbrev line (v : world U H) := (plan U E).obj _ (z.line_ok q v)

def spoolup (v : world U H) : IsoA (z.lift v) (z.line q v) :=
  (plan U E).iso _ _ fun _ => spun q _

def signal (v : world U H) : IsoA (z.loc (F v)) (z.line q v) :=
  (z.push v).trans (z.spoolup q v)

lemma signal_nat (h : z.Legal r) (v w : world U H)
    (f : ∀ i, Mor (v.rep i) (w.rep i)) :
    z.loc.map (F.map ((plan U H).map v w f)) ≫ₐ (z.signal q w).hom =
      (z.signal q v).hom ≫ₐ (plan U E).map _ (z.line q w)
        (fun i => y.map (aid _) (diagonalMap U (f i))) := by
  unfold signal
  simp only [IsoA.trans_hom]
  rw [← Mor.seq_assoc, h.natural, Mor.seq_assoc, Mor.seq_assoc (z.push _).hom]
  refine congrArg (_ ≫ₐ ·) ?_
  change _ ≫ₐ (plan U E).map _ _ _ = (plan U E).map _ _ _ ≫ₐ _
  rw [← ULPlan.map_seq, ← ULPlan.map_seq]
  exact (plan U E).map_congr _ _ fun _ => spun_nat ..

/-- Box source after a spectator. -/
lemma reel_ok (X v : world U H) :
    (plan U E).ok (fun i => y (F (diagonal U (X.rep i))) (diagonal U (v.rep i))) :=
  (plan U E).ok_monic (fun _ => (q.move _ _).hom)
    (fun _ => (q.move _ _).hom_monic) (z.ok (X ⊗ₒ v))

abbrev reelSrc (X v : world U H) := (plan U E).obj _ (z.reel_ok q X v)

def glide (X v : world U H) : IsoA (z.reelSrc q X v) (z.lift (X ⊗ₒ v)) :=
  (plan U E).iso _ _ fun i => q.move (diagonal U (X.rep i)) (diagonal U (v.rep i))

end Recast

namespace Album.SetUp

variable {ι : Type} [Finite ι] {w : ι → ℕ} {g : Panel w}
  {q : (regular (world U H)).ModData y F}
  (s : v.SetUp q d r) (a : v.Band g) (b : Budget)

abbrev actives := fun i => a.tile (Panel.entry b .box i)
abbrev box := s.set (actives a b)
abbrev boxMod := s.asMod (actives a b)

def Linked {S E : Ac.{0}} [Tensor S] {y : ActionA E S} {F : AF S E}
    (A : Active F) (q : (regular S).ModData y F) : Prop :=
  ∀ {X Y} (p : Mor (F X) (F Y)) t,
    y.map p (aid t) ≫ₐ (q.move Y t).hom = (q.move X t).hom ≫ₐ A.wr p t

lemma render (link : Linked A q) (X : world U H)
    (p : Mor (F X) (F (s.box a b).wire)) (h : world U H) :
    y.map (p ≫ₐ (s.box a b).fb.naked.hom) (aid h) ≫ₐ
      ((s.boxMod a b).move v.seed h).hom =
      (q.move X h).hom ≫ₐ A.wr p h ≫ₐ ((s.box a b).fb.run.app (passive d r h)).hom := by
  change (y.right h).map _ ≫ₐ _ = _
  erw [AF.map_seq, Mor.seq_assoc, ← s.set_move (actives a b) h,
    ← Mor.seq_assoc, link p, Mor.seq_assoc]
  rfl

abbrev turn := s.x.restrict (U.rankedDiagT H)

variable (P : Price C.triCat)

abbrev motor : Device H (g.format b) C.triCat where
  price := P
  coeff := E
  action := s.turn
  coeffAction := y.restrict (U.rankedDiagT H)
  screen := a.raster.screen b
  boxData := ((s.boxMod a b).promote.restrict _).toModData
  seed := v.seed
  one := F (tUnit _)

abbrev station := (s.booth a b P).station

variable {s a b} {m : Reel s.player K} {z : Recast F}
  (t : Flash m z (s.box a b))

def fly : Accel (s.station a b P) K (fun _ => s.motor a b P) where
  acc := m.acc
  loc := z.loc
  box := t.via
  square := t.square
  ok := z.line_ok q
  wire := z.signal q

variable (p : Flash.Script (s.box a b))

def direction (i) : (s.motor a b P).engine.Theta ((s.station a b P).box.rep i) where
  src := F (diagonal U ((s.box a b).wire.rep i))
  left := (spun q _).hom
  right := p i ≫ₐ (s.box a b).fb.naked.hom

lemma inWire (i : I) (Y : H) :
    (direction P p i).inWire Y =
      (q.move (diagonal U ((s.box a b).wire.rep i)) (diagonal U Y)).hom ≫ₐ (spun q _).hom := by
  let X := (s.station a b P).box.rep i
  change y.map (spun q (diagonal U X)).hom ((U.rankedDiagT H).map (aid Y)) ≫ₐ
    (y.assoc _ _ _).hom ≫ₐ y.map (aid _) ((U.rankedDiagT H).mul X Y).hom = _
  erw [AF.map_aid, U.rankedDiagT_mul, IsoA.refl_hom, y.map_aid, Mor.seq_aid]
  exact spun_mul ..

lemma inBox (link : Linked A q) (i : I) (Y : H) :
    (direction P p i).inBox Y =
      (q.move (diagonal U ((s.box a b).wire.rep i)) (diagonal U Y)).hom ≫ₐ
        A.wr (p i) (diagonal U Y) ≫ₐ
        (Flash.lamp (a := s.box a b) _).hom := by
  change y.map _ ((U.rankedDiagT H).map (aid Y)) ≫ₐ _ = _
  rw [AF.map_aid]
  exact s.render a b link _ (p i) _

lemma fly_really (link : Linked A q) (reads : t.Reads p) :
    (fly P t).Realizes (direction P p) := by
  intro v₀
  obtain ⟨e,sound⟩ := reads v₀
  let X := (s.box a b).wire
  let Y := X ⊗ₒ v₀
  have h : Accel.Admissible (direction P p) v₀ := z.reel_ok q X v₀
  have bv := m.rowBulk v₀
  let l := z.glide q X v₀
  have ll : (fly P t).left (direction P p) h =
      l.hom ≫ₐ (z.spoolup q Y).hom := by
    change (plan U E).map _ _ _ = (plan U E).map _ _ _ ≫ₐ (plan U E).map _ _ _
    erw [← ULPlan.map_seq]
    exact (plan U E).map_congr _ _ fun _ => inWire P p _ _
  have rr : (fly P t).right (direction P p) h bv =
      l.hom ≫ₐ t.edited p v₀ := by
    change (plan U E).map _ _ _ = (plan U E).map _ _ _ ≫ₐ (plan U E).map _ _ _
    erw [← ULPlan.map_seq]
    exact (plan U E).map_congr _ _ fun _ => inBox P p link _ _
  refine ⟨h,bv,e, ?_, ?_⟩
  · rw [ll]; exact (l.trans (z.spoolup q Y)).hom_epic
  rw [ll, rr]
  change (l.hom ≫ₐ (z.spoolup q Y).hom) ≫ₐ
    ((z.spoolup q Y).inv ≫ₐ (z.push Y).inv) ≫ₐ (t.scene e).hom = _
  rw [sound, Mor.seq_assoc, Mor.seq_assoc (z.spoolup q Y).inv,
    IsoA.hom_inv_seq, IsoA.inv_hom_seq]

variable {p} {P}

lemma implemented (link : Linked A q) (leg : z.Legal r) (tune : m.TunesAll z)
    (up : t.Upright) :
    ∃ θ, (fly P t).Realizes θ := by
  obtain ⟨p,h⟩ := t.record leg up tune
  exact ⟨_,fly_really P t p link h⟩

open Filter
open scoped Topology

variable (s m z)

structure Ready : Prop where
  link : Linked A q
  co : s.x.Coherent
  coeff : y.Coherent
  real : (y.restrict (U.rankedDiagT H)).IsRealizable
  exact (X : H) : TriCat.Exact (s.turn.right X).untri
  current : Current H
  legal : z.Legal r
  tune : m.TunesAll z

structure Displays (P : Price C.triCat) : Prop where
  fits : K.MatchesNow (fun _ => P)
  acc : P.Display (K.nowPrice (fun _ => P) fits.priced) m.acc.untri

/-- Charge lit after winding up via repeated spark. -/
def Bright (P : Price C.triCat) (χ : C.triCat → ℝ) : Prop :=
  ∃ ψ : I → C.triCat → ℝ, (∀ i, Spark s.turn P (ψ i)) ∧
    ∀ Y (X : K.pre.Obj), Nonempty (CategoryTheory.Iso (m.acc.untri.obj Y) (K.ob X)) →
      Tendsto (fun i => ψ i (X.val i)) U.f (𝓝 (χ Y))

def Accelerated (a : v.Band g) : Prop :=
  ∀ i, ∃ f : Flash m z (s.eye (a.tile i)), f.Upright

variable {s m z}

lemma wind_good (h : s.Ready m z) (disp : s.Displays m P) :
    (fly P t).Good where
  fits := disp.fits
  display := disp.acc
  loc := h.legal.scale
  natural v w f := z.signal_nat q h.legal v w f

lemma motor_good (h : s.Ready m z) (fits : a.Fits b P) :
    (s.motor a b P).engine.Good where
  projects := fits.projects
  length := by
    change len E (F (tUnit _)) = _
    rw [s.shared.scale.len_eq, len_tUnit]
  coherent := h.co.restrict _
  coeffCoh := h.coeff.restrict _
  exact := h.exact
  real := h.real

lemma accelerate (leg : z.Legal r) (h : s.Accelerated m z a) :
    ∃ f : Flash m z (s.box a b), f.Upright := by
  choose t ht using h
  exact ⟨Flash.add (fun i => t _), Flash.upright_add _ leg (fun _ => ht _)⟩

theorem powered [PowerAPI] [U.CI]
    (h : s.Ready m z) (disp : s.Displays m P)
    (fits : a.Fits b P) (fast : s.Accelerated m z a)
    {χ : C.triCat → ℝ} (lit : s.Bright m P χ) :
    Powered (stepBank U (fun _ => H)) (s.booth a b P).station χ := by
  obtain ⟨ψ,l,r⟩ := lit
  obtain ⟨f,hf⟩ := accelerate (b := b) h.legal fast
  exact PowerAPI.powered (a := fly P f)
    ⟨wind_good _ h disp, implemented _ h.link h.legal h.tune hf,
      fun _ => motor_good h fits, fun _ => h.current⟩ l r

end Album.SetUp
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
