module
public import OAI.NumberTheory.Langlands.Keep
public import OAI.NumberTheory.Langlands.Stay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Crimson
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bowl
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Paint
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StoneFinal
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Cast
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fund
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GlassStone
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth

/-!
# Casting the EP readings

Roast, ratio matches and reader adequacy for all Story cases.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

theorem Keystone.lacquer [OpenWater] [HarborCore] {I D ι : Type} [AddCommGroup D]
    [Serre.Available.{0}]
    {M : Machine I} {e : Edict M D ι} {o : Office M D}
    (k : Keystone e o) (s : o.Sole) (h : Glacial e.st o.lamp) :
    o.Lacquer e := by
  have adj := k.aboard.toAdjusted
  refine Office.make_lacquer ?_ adj (fun _ v => v.valuable adj.pad k.basic.heading) k.laws
  exact Office.make_roasty s (fun hm _ auth => (h hm.subzero auth).2)

variable {I D ι : Type} [AddCommGroup D]
variable {M : Machine I} {e : Edict M D ι} {o : Office M D}

open Supply

lemma Keystone.quote_fitted (k : Keystone e o) (d : D) (b : Bool) (i : I)
    (f : (o.lamp i).eye.Fitted) (A : Tokens) (X : M.N i) :
    o.quoteAtom (some d) b i ⟨deg A,X⟩ =
    ((o.lamp i).attach f).lcyl X (o.quoteWord (some d) b i A) := by
  simp only [Office.quoteAtom, word, undeg_deg]
  exact Plate.atom_deg _ _ f (k.aboard.full i).rich _ _ _

lemma Keystone.file_mark (k : Keystone e o) {z A μ}
    (w : Mark e.st z A μ) : Auth e.st A (fun i => Office.file M i (A i)) :=
  k.aboard.wealth.file (w.width.le.mono fun _ h => w.white.nonneg.trans h)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
open Filter LatticeModifications Place Supply PIT
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable {D ι : Type}
variable {a : Arena x t s U f D ι}
variable [AddCommGroup D]

variable [VelocityKit.{0}]

theorem cast_vitrified [OpenWater] [HarborCore] (k : a.Manor) (h : a.Permafrost) :
    a.Vitrified where
  toLacquer := k.key.lacquer k.sole h.ice
  right c := (k.ep c).lacquer (k.soleEP c) (h.neve c)

theorem cast_ceramic (k : a.Manor) (h : a.Permafrost) : a.Ceramic := by
  refine make_ceramic k.key.aboard.toAdjusted ?_
  intro c w A μ mark _ b
  cases b
  · exact (h.frost c).hi mark.subzero
  · exact (h.frost c).lo mark.subzero

lemma Estate.season (k : a.Estate) (c : a.Trail) (d : D) (b : Bool) (i : I) :
    c.Seasoned (some d) b i := by
  apply Trail.season_of_cylinder
  · exact k.key.quote_fitted d b i ((c.foam i).D.socket _).fit
  · intro j
    exact (k.ep c).quote_fitted d b ⟨i,j⟩ ((c.foam i).A.socket _).fit

lemma Estate.reunion (k : a.Estate) (h : a.Burnished) (c : a.Trail)
    {z d A μ} (w : Mark a.old.st z A μ) (o : a.old.st.Open A) (l : a.old.head.live z d)
    (b : Bool) : c.Reunion (some d) b A μ :=
  h c w o l (k.key.file_mark w) ((k.ep c).file_mark (k.toGround.mark c w)) b

variable [JacketKit] [Module ℚ D] {Flt : Fleet B.rates p}
variable {μ : Mist l y t} {r : t.DayRights s l y Flt}

lemma cast_retail [Bare.Hand] (z : Story μ r a) (k : a.Estate) (v : a.Vitrified)
    (c : a.Trail) : Nonempty (c.office.Retail c.edict c.reader) := by
  cases z with
  | bare =>
    have dock : Bare.Dock c.edict.st c.office.lamp :=
      ⟨(k.ep c).aboard, fun _ _ => rfl, fun _ => rfl⟩
    have full := Bare.Hand.ready (v := c.office.toViewer) dock
    exact ⟨(v.right c).retailGlass dock.clearGlass (fun h => full.fullWindow h)⟩
  | paid => exact ⟨(v.right c).retail⟩

theorem cast_porcelain [Bare.Hand] (z : Story μ r a) (k : a.Estate)
    (h : a.Burnished) (v : a.Vitrified) (w : a.Ceramic) :
    a.Porcelain :=
  make_porcelain k.key.aboard.toAdjusted v w (cast_retail z k v)
    (fun c d b => .of_forall (k.season c d b)) (k.reunion h)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
