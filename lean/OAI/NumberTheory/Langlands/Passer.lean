module
public import OAI.NumberTheory.Langlands.Kiln
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Harbor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Bridge

/-!
# The EP bridge

Defines the exact EP bridge (at sleeve width, not guard width) and
the transport of actual packets back to the proposed parrots. The
refitting operation on motions is due to packet concordance only being
required almost everywhere.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

variable {I : Type} {M : Machine I}

namespace Machine
variable (M)

abbrev TileArrow (i : I) (a b : Pkt (M.N i) Grade) :=
  Mat (M.R i) (M.bench i).A a b

/-- Movement of a year arrow to new seats if they agree. -/
def rebill (i : I) {a b} (x y) (f : M.TileArrow i a b) : M.TileArrow i x y := by
  classical
  exact if h : a = x ∧ b = y then h.1 ▸ h.2 ▸ f else 0

lemma rebill_self (i) {a b} (f : M.TileArrow i a b) :
    M.rebill i a b f = f := by simp [rebill]

end Machine

def MX.resized {a b : Batch M.N} (x y : Batch M.N) (f : MX M a b) : MX M x y :=
  fun i j => M.rebill i _ _ (f.val i j)

lemma MX.resized_self {a b : Batch M.N} (f : MX M a b) :
    f.resized a b = f :=
  funext fun i => funext fun j => M.rebill_self i (f.val i j)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Bridge
open Filter LatticeModifications PIT

variable {I J : Type} {M : Machine I} {N : Machine J}
variable (B : Bridge M N)

abbrev RA (x : B.Ω) := ∀ k, Pkt (N.N (B.r x k)) Grade

private lemma move_right (x : B.Ω)
    (P : ∀ a b : B.RA x, (∀ k, N.TileArrow _ (a k) (b k)) → Prop)
    {a b a' b' : B.RA x} {g}
    (ha : a = a') (hb : b = b') (h : P a b g) :
    P a' b' (fun k => N.rebill _ _ _ (g k)) := by
  cases ha
  cases hb
  simpa only [Machine.rebill_self] using h

/-- All at once, the right layout agrees. -/
def Plump (a b : Batch N.N) :=
  ∀ᶠ x in B.f, (fun k => a (B.r x k)) = fun k => b (B.r x k)

variable {B}
variable {p q r₁ s : Batch M.N} {p' q' r' s' P Q R S : Batch N.N}

lemma Matched.resized {f : MX M p q} {g : MX N p' q'}
    (h : B.Matched f g) (hp : B.Plump p' P) (hq : B.Plump q' Q) :
    B.Matched f (g.resized P Q) := by
  filter_upwards [h, hp, hq] with x hx px qx
  exact B.move_right x (fun _ _ => (B.enamel x).Matched (f.val _ (B.maskL x))) px qx hx

lemma Cleared.resized {f : MX M p q} {g : MX N q' s'} {j : MX N p' r'} {k : MX M r₁ s}
    (h : B.Cleared f g j k)
    (hp : B.Plump p' P) (hq : B.Plump q' Q) (hr : B.Plump r' R) (hs : B.Plump s' S) :
    B.Cleared f (g.resized Q S) (j.resized P R) k := by
  filter_upwards [h,hp,hq,hr,hs] with x hx px qx rx sx
  let u := f.val _ (B.maskL x)
  let v := k.val _ (B.maskL x)
  have h₀ := B.move_right x (fun _ _ r =>
    (B.cove x).Cleared u r (fun i => j.val _ (B.maskR x i)) v) qx sx hx
  exact B.move_right x (fun _ _ s =>
    (B.cove x).Cleared u (fun i => (g.resized Q S).val _ (B.maskR x i)) s v) px rx h₀

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Bridge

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

namespace Trail
variable (c : a.Trail)

/-- Epic bridge for yearwise widths. -/
@[instance_reducible]
def crossing (w : I → Yard.Height) : Cart.Bridge a.engine c.engine where
  Ω := I
  f := U.f
  l i := i
  col _ := x.cabin.J
  r i j := ⟨i,j⟩
  maskL _ := ()
  maskR _ _ := ()
  enamel i := (c.foam i).enamel (w i)
  cove i := (c.foam i).cove (w i)

/-- The epic bridge for this Venue. -/
abbrev passer := c.crossing a.j.level

variable {p q r₁ s : Batch a.engine.N}

/-- Actual motion as a bundle of matrices per year, at the proposed packet. -/
def reprise (g : MX c.engine (c.parrot p) (c.parrot q)) (i : I) :
    (c.foam i).AMat (p i) (q i) :=
  fun j => g.val ⟨i,j⟩ ()

variable (w : I → Yard.Height)

lemma crossing_wrapped {p' : Batch c.engine.N} :
    (c.crossing w).Wrapped p p' ↔ (c.crossing w).Plump p' (c.parrot p) :=
  eventually_congr (.of_forall fun i => (c.foam i).wrapped_iff (w i))

lemma crossing_matched {f : MX a.engine p q} {g : MX c.engine (c.parrot p) (c.parrot q)} :
    (c.crossing w).Matched f g ↔
      ∀ᶠ i in U.f, (c.foam i).EchoM (w i) (f.val i ()) (c.reprise g i) :=
  eventually_congr (.of_forall fun i => (c.foam i).matched_iff (w i))

lemma crossing_cleared {f : MX a.engine p q} {g : MX c.engine (c.parrot q) (c.parrot s)}
    {j : MX c.engine (c.parrot p) (c.parrot r₁)} {k : MX a.engine r₁ s} :
    (c.crossing w).Cleared f g j k ↔
      ∀ᶠ i in U.f, (c.foam i).Square (w i)
        (f.val i ()) (c.reprise g i) (c.reprise j i) (k.val i ()) :=
  eventually_congr (.of_forall fun i => (c.foam i).cleared_iff (w i))

variable {c w}

lemma parrots {p' : Batch c.engine.N} (h : (c.crossing w).Wrapped p p') :
    ∀ᶠ i in (x.burst U).f, c.parrot p i = p' i := by
  apply U.eventually_bind.mpr
  exact ((c.crossing_wrapped w).mp h).mono fun _ eq =>
    .of_forall fun j => congrFun eq.symm j

lemma plump {p' : Batch c.engine.N} (h : c.passer.Wrapped p p') :
    c.passer.Plump p' (c.parrot p) :=
  (c.crossing_wrapped _).mp h

end Trail
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
