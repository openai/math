module

public import OAI.NumberTheory.Langlands.Slots
public import OAI.NumberTheory.Langlands.Tandem
public import OAI.NumberTheory.Langlands.PackOn.Stitch
public import OAI.NumberTheory.Langlands.WireSys.Amplifier.LiftAmp
public import OAI.NumberTheory.Langlands.Stock.Basic
public import OAI.NumberTheory.Langlands.WireSys.OfCategory
public import OAI.NumberTheory.Langlands.WireSys.Pull
public import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Read
public import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Weft

/-!
# Colored pin

Coefficient extension interface. We start with an operator tuple `x` in
`B` together with the conclusion of the word-amalgamation supply theorem,
and active slots on `A` described by a full amplifier over the passive system.

Adjoin auxiliary colored slots and obtain:

* a stock `Z` extending the original, with the colored slots and original
  slots side by side;
* active operators `z` testing like `x`;
* permutation action moving these operators, fixing the original system;
* exposure back along any compatible slot realization in a stock over `B`.
  This is formulated using `Weft`: a map to an ultraproduct with witness
  relation `link` on representatives, preserving all predicate operations,
  compatible even on representatives with slots in matching motion.
  The exposure agreement clause on old wires only applies when their
  realized predicates live away from an auxiliary pad reserved in target.
  The images of the operators, up to conjugation, are witnessed as
  associated gradeds from `x` (if the permutation didn't move color 0)
  or its replacement `y` (any other color).

Permutation indexing is by arbitrary permutations of naturals. No assertion
that the permuted tuple itself depends only on the image color.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pins
open scoped Ac
open WireSys Probability.Langlands.Amal Filter

variable {A B : Ac.{0}} [Abel A] [Abel B] [Tensor A] [Tensor B]
    [Measured A] [Measured B] [TensorMeasured A] [TensorMeasured B]
    {Λ : Type}
    {S : Store.{0}} {D : ChartBook S}


section exposure

variable {T : Store.{0}} {K : PackOn D A}
    {W : Stock A S}
    (G : (ofCategory A).Amplifier K W.sys)
    {j : TFun A B} {Q : Stock B T}
    (H : (ofCategory B).Amplifier (K.after j) Q.sys)

/-- A target move simulates a source move on slots. -/
def Matches (m : S.Move) (n : T.Move) : Prop :=
  ∀ ⦃t s⦄ (h : D.Sends m t s) {X} (p : (ofCategory B).pred (j (K.bat t) ⊗ₒ X)),
    (Q.ctrl.storage X).move n (H.close t p) =
      H.close s ((K.after j).relocate (ofCategory B) h p)

/-- Source and target cuts on plain slots come from matching chart presentations
(as images). -/
def Placed {X} (p : W.sys.pred X) (q : Q.sys.pred (j X)) : Prop :=
  ∃ (t : D.Chart) (Y : A) (f : Mor Y (K.bat t ⊗ₒ X)),
    G.close t ((ofCategory A).map f ⊤) = p ∧
    H.close t ((ofCategory B).map (j.map f ≫ₐ (j.mul ..).inv) ⊤) = q

variable (d : T.Region)

/-- Operates as the associated graded, up to active isomorphism supported on pad. -/
def Prints (Q : Stock B T) (d : T.Region) (x : Tuple Λ B) {X}
    (f : Λ → Q.arr X X) : Prop :=
  ∃ (S : B) (g : Tuple Λ B) (e : IsoA (Q.F g.obj) (Q.F X)),
    len B S = 1 ∧ (x.right S).Filtered g ∧ Q.stored.Supports d e.hom ∧
    ∀ l, Q.F.map (g.op l) ≫ₐ e.hom = e.hom ≫ₐ f l


variable {κ : Type} {Z : Stock A ((Slots.store κ).tandem S)}

/-- Exposure of the colored system back to `Q`. -/
def Exposure (x : Tuple Λ B) (y : Tuple Λ A) (ι : W.port.Emb Z.port)
    (w : Equiv.Perm ℕ → Λ → Z.arr (tUnit A) (tUnit A)) : Prop :=
  ∃ (I : Type) (U : UFrame I) (_ : U.CI)
    (e : Weft U Z.sys (fun _ => Q.sys.pull j)),
  (∀ {m n}, Matches H m n → T.Agree d n 1 → ∀ {X} {p : Z.sys.pred X} {q},
     e.link p q → e.link ((Z.ctrl.storage X).move (1,m) p)
       (fun i => (Q.ctrl.storage (j X)).move n (q i))) ∧
  (∀ {X} (p : W.sys.pred X) (q : Q.sys.pred (j X)),
     Placed G H p q → Q.ctrl.Supports dᶜ q → e.link (ι p) (fun _ => q)) ∧
  ∀ σ, ∃ f : I → Λ → Q.arr (j (tUnit A)) (j (tUnit A)),
    (∀ l, e.link (Z.F.graphSb (w σ l))
      (fun i => (j.toAF.seq Q.F).graphSb (f i l))) ∧
    ∀ᶠ i in U.f, Prints Q d (if σ 0 = 0 then x else y.map j.toAF) (f i)

end exposure

variable (j : TFun A B) (x : Tuple Λ B)
    {K : PackOn D A} {W : Stock A S} (G : (ofCategory A).Amplifier K W.sys)


structure Banner where
  y : Tuple Λ A
  len_y : len A y.obj = 1
  test_y {I : Type} [Fintype I] (w : I → List Λ) {X Y : A} (f : I → Mor X Y) :
    (len A).rk (y.test (.id A) w f) = (len B).rk (x.test j w f)
  κ : Type
  Z : Stock A ((Slots.store κ).tandem S)
  sound : Z.Sound
  emb : W.port.Emb Z.port
  emb_move (n m) {X} (p : W.sys.pred X) :
    (Z.ctrl.storage X).move (n,m) (emb p) = emb ((W.ctrl.storage X).move m p)
  perm : Equiv.Perm ℕ → Z.port.Emb Z.port
  perm_one {X} (p : Z.sys.pred X) : perm 1 p = p
  perm_mul (σ τ) {X} (p : Z.sys.pred X) : perm (σ * τ) p = perm σ (perm τ p)
  perm_move (σ) (f : ℕ ↪ ℕ) (m) {X} (p : Z.sys.pred X) :
    perm σ ((Z.ctrl.storage X).move (.serial f,m) p) =
      (Z.ctrl.storage X).move (.serial f,m) (perm σ p)
  fix (σ) {X} (p : W.sys.pred X) : perm σ (emb p) = emb p
  z : Λ → Z.arr (tUnit A) (tUnit A)
  test (σ) {I : Type} [Fintype I] (w : I → List Λ) {X Y : A} (f : I → Mor X Y) :
    (len Z.C).rk (play Z.A (fun l => (perm σ).map (z l)) w f) =
      (len B).rk (x.test j w f)

  slot (σ) : ∃ a : κ, ∀ l, Z.stored.Supports (({(a,0)} : Set (κ × ℕ)),⊥)
    ((perm σ).map (z l))
  exposure {T : Store.{0}} (Q : Stock B T) [Q.Sound]
    (H : (ofCategory B).Amplifier (K.after j) Q.sys) (d : T.Region) (hd : T.Bank d) :
    Exposure G H d x y emb (fun σ l => (perm σ).map (z l))

class BannerAPI : Prop where
  raise {A B : Ac.{0}} [Abel A] [Abel B] [Tensor A] [Tensor B]
      [Measured A] [Measured B] [TensorMeasured A] [TensorMeasured B]
      [QLinear A] (rich : ∀ r, 0 ≤ r → ∃ X, len A X = r)
      {Λ : Type} (j : TFun A B) (x : Tuple Λ B) (s : Supply j x)
      {S : Store.{0}} {D : ChartBook S} {K : PackOn D A} {W : Stock A S}
      (G : (ofCategory A).Amplifier K W.sys)
      (full : G.Full) (dance : G.Dances (.id S) W.ctrl.storage) :
    Nonempty (Banner j x G)

end OAI.NumberTheory.Langlands.LatticeModifications.Pins
