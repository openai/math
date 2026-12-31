module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Venue
import OAI.NumberTheory.Langlands.Cloud.CloudScalar
import OAI.NumberTheory.Langlands.LatticeModifications.Eval
import OAI.NumberTheory.Langlands.Wires.Lattice

/-!
# Division for annual parameters and packets

Factor a parameter with zero coefficient (at a given width) through
the depth scalar, as *through* arrows. Use `Reaches.factor`: the scalar
reaches the required depth, and there is no rank change.

Thus for a packet vanishing in its parameters at bare depth, we get a
quotient packet; the factorization survives at the viewing width. In
particular it works with a lamp for a paid season.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Cloud

open LatticeModifications Depths
open scoped Ac

variable (A : Cloud) [QLinear A.C] [A.Central] [Wires.ExtensionKit.{0,0}]
variable (w : {r : ℝ // 0 < r})

private lemma divide_parameter {X Y : A.armor.B.N} (f : A.armor.B.Arr X Y)
    (z : (A.armor.eye w).map f = 0) :
    ∃ g : A.armor.B.Arr X Y, g ≫ₐ A.armor.B.F.map (A.tick w Y) = f := by
  have z' : A.W.coeff (X := A.R.stored.orig X) (Y := A.R.stored.orig Y) f w = 0 := z
  have deep : A.W.Reaches (A.W.scalar w (A.R.stored.orig Y)) w := by
    intro d
    rw [Wires.coeff_scalar, tau_range]
  exact deep.factor (Z := A.R.stored.orig X) (g := f) rfl (by rw [z', Mor.range_zero]; exact bot_le)

variable {G : Type} [AddCommGroup G] {R : Graded A.armor.B.N G}

private lemma divide_ent {x y : Atom A.armor.B.N G} (f : Ent R A.armor.B.A x y)
    (z : (A.armor.eye w).map f.arr = 0) :
    ∃ g : Ent R A.armor.B.A x y,
      f.eval = g.eval ≫ₐ A.armor.B.F.map (A.tick w _) := by
  obtain ⟨g,e⟩ := divide_parameter A w f.arr z
  refine ⟨Car.mk g, ?_⟩
  unfold Ent.eval Car.act
  rw [← e, Active.wr_seq, Active.wr_passive, tick_wr, Mor.seq_assoc,
    tick_active, ← Mor.seq_assoc]
  rfl

lemma divide_packet {x y : Pkt A.armor.B.N G} (f : Mat R A.armor.B.A x y)
    (z : ∀ i j, (A.armor.eye w).map (f.at i j).arr = 0) :
    ∃ g : Mat R A.armor.B.A x y,
      f.eval = g.eval ≫ₐ A.armor.B.F.map (A.tick w _) := by
  choose g e using fun i j => divide_ent A w _ (z i j)
  let g' : Mat R A.armor.B.A x y := g
  refine ⟨g', f.eval_ext fun i j => ?_⟩
  rw [Mor.seq_assoc, tick_active, ← Mor.seq_assoc g'.eval, ← Mor.seq_assoc, Mat.eval_cell]
  exact (e i j).symm

end OAI.NumberTheory.Langlands.Cloud

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Supply
open scoped Ac

def Lamp.Division {b : Bench} (p : Lamp b) {H : Heart} (e : b.Eye H) : Prop :=
  ∀ {R : Graded b.N Grade} {x y} (f : Mat R b.A x y),
    (∀ i j, e.map (f.at i j).arr = 0) →
    ∃ g : Mat R b.A x y, p.eye.map f.eval = p.eye.map g.eval ≫ₐ p.τ.app _

variable {I : Type} {M : Machine I} (v : Viewer M) {H : I → Heart}
  {e : ∀ i, (M.bench i).Eye (H i)}

/-- The eventual form permits arbitrary off-filter data. -/
lemma Viewer.divide (h : ∀ i, (v.lamp i).Division (e i)) (U : UFrame I)
    {x y} (f : MX M x y)
    (z : ∀ᶠ i in U.f, ∀ k j l, (e i).map ((f.val i k).at j l).arr = 0) :
    ∃ g : MX M x y, ∀ᶠ i in U.f,
      v.map f i = v.map g i ≫ₐ (v.lamp i).τ.app _ := by
  choose! g hg using fun i k => h i (f.val i k)
  exact ⟨g, z.mono fun i hi => hg i (v.mask i) (hi _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.Cloud

open LatticeModifications PIT
open scoped Ac

variable (A : Cloud) [QLinear A.C] [A.Central] [Wires.ExtensionKit.{0,0}]

lemma lamp_division (p : Lamp A.armor.B) (w : {r : ℝ // 0 < r})
    (t : ∀ X, p.eye.eval.map (A.tick w X) = p.τ.app _) :
    p.Division (A.armor.eye w) := by
  intro R x y f z
  obtain ⟨g,e⟩ := A.divide_packet w f z
  refine ⟨g, ?_⟩
  rw [e, Bench.Eye.map_seq, Bench.Eye.map_passive, t]

end OAI.NumberTheory.Langlands.Cloud

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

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

omit [Serre.Available] [Brew] [Blend] [GenericKit] in
lemma Rise.Season.glow_division (j : x.Season) (d : Podium B) (i : I) :
    (j.glow d i).Division ((.bare : x.Season).glow d i).eye := by
  let := d.minusQ
  intro R x₀ y₀ f₀
  refine d.A.op.lamp_division (j.glow d i) (Cloud.normalize (x.W₀ i)) ?_ f₀
  cases j with
  | bare =>
    intro X
    let w := Cloud.normalize (x.W₀ i)
    exact (d.A.op.eval_tick w w X).trans (d.A.op.scalar_kill _ _)
  | paid H => intro X; exact d.A.op.eval_tick (Cloud.normalize (H i)) _ X

public lemma Arena.divide_packet (a : Arena x t s U f D ι)
    {b c} (u : MX a.engine b c)
    (z : ∀ᶠ i in U.f, ∀ k l j,
      ((.bare : x.Season).eyes t i).map ((u.val i k).at l j).arr = 0) :
    ∃ v : MX a.engine b c, ∀ᶠ i in U.f,
      a.office.map u i = a.office.map v i ≫ₐ (a.office.lamp i).τ.app _ :=
  a.office.toViewer.divide (e := _) (fun i => a.j.glow_division (t.here (x.host i)) i) U u z

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
