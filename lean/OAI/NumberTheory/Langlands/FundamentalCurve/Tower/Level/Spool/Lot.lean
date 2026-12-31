module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Craft
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Market.Bid
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Hinge

/-!
# Sampling coupons
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith HeckeLFunctions Align
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}

open scoped BenchKit
open Wires.Denoms

variable {J : Type} {X Y : L.Spool} {τ : J → L.Z}
variable {R P : Type} [Ring R] [Algebra B.k R] {m : Market L J R P}

namespace Spool

@[expose] public section

def tap (τ : J → L.Z) (X : L.Spool) (d : L.Z → Mor X.gen X.gen) : Op J X :=
  fun j => d (τ j)

/-- Basic clearing condition for a market sampling poses. -/
def Invites (m : Market L J R P) (τ : J → L.Z) : Prop :=
  ∀ ⦃X : L.Spool⦄ ⦃d⦄, X.Crafted X d → X.tap τ d ∈ m.cash X

/-- Lower-test payout: some bid's inverse divides at F. -/
def PriceLow (m : Market L J R P) (τ : J → L.Z) (F : Pattern L.Z) (p : P) : Prop :=
  ∃ (Y : L.Spool) (g : L.Z → Mor Y.gen Y.gen) (U : Pattern L.Z) (u : (Op J Y)ˣ),
    L.denoms.Cleaver U (Y.dispatch Y g) ∧ U.Envelope F ∧
    u.val = Y.tap τ g ∧ m.Bid (u⁻¹).val p

/-- Upper-test payout: some bid tests above U. -/
def PriceHigh (m : Market L J R P) (τ : J → L.Z) (U : Pattern L.Z) (q : P) : Prop :=
  ∃ (Y : L.Spool) (g : L.Z → Mor Y.gen Y.gen) (F : Pattern L.Z),
    Y.Pos ∧ Y.Tests Y F g ∧ U.Envelope F ∧ m.Bid (Y.tap τ g) q

end


variable [L.BenchKit]
variable {x : Op J X} {y : Op J Y}

def spray (X : L.Spool) (x : Op J X) (j) :=
  X.send X (KEnd.hom (x j))

lemma spend (i : Invites m τ) (h : L.denoms.Runs τ (X.spray x)) :
    x ∈ m.cash X := by
  obtain ⟨f,s,a⟩ := h
  let d z := X.recv X (f z)
  have e z : X.send X (d z) = f z := X.send_recv X (s.strict z).rat
  have : X.tap τ d = x :=
    funext fun j => X.send_injective X ((e _).trans (a j))
  rw [← this]
  apply i
  rw [Crafted, show X.dispatch X d = f from funext e]
  exact s

lemma delay {Z : L.Spool} {f : X.End →ₐ[B.k] Z.End} (hf : Later f)
    (h : L.denoms.Fits τ (X.spray x) (Y.spray y)) :
    L.denoms.Fits τ (Z.spray (onOp f x)) (Y.spray y) := by
  induction hf with
  | id => exact h
  | @wr U V f _ _ ih =>
    convert! ih.wr V.tag using 1
    funext j; exact U.send_wr U V _
  | @wl U V f _ _ ih =>
    convert! ih.wl V.tag using 1
    funext j; exact U.send_wl U V _

lemma shift {p} (i : Invites m τ) (hx : X.Pos) (b : m.Bid y p)
    (h : L.denoms.Fits τ (X.spray x) (Y.spray y)) : m.Lower x p := by
  intro Z f hf
  apply b (hf.pos hx)
  apply spend i
  have eq : (Z.tensor Y).spray (tensorOp (onOp f x) y) =
      fun j => Z.spray (onOp f x) j ⊗ₐ Y.spray y j := by
    funext j
    rw [spray,tensorOp_hom,Z.send_tensor]; rfl
  rw [eq]
  exact delay hf h

variable {F U : Pattern L.Z} {g : L.Z → Mor X.gen X.gen}

lemma slices (u : (Op J X)ˣ) (eu : u.val = X.tap τ g)
    (c : L.denoms.Cleaver U (X.dispatch X g))
    {d} (t : Y.Tests Y F d) (hy : Y.Pos) (e : U.Envelope F) :
    L.denoms.Fits τ (X.spray (u⁻¹).val) (Y.spray (Y.tap τ d)) := by
  obtain ⟨_,a,h⟩ := c.cleaves (by rwa [Y.size_tag]) t e
  refine ⟨_,a,fun j => ?_⟩
  let i : IsoA X.gen X.gen :=
    ⟨u.val j, (u⁻¹).val j, congrFun u.inv_val _,
      congrFun u.val_inv _⟩
  exact h _ (X.sendIso X i) (congrArg (X.send X) (congrFun eu _))


public theorem Tests.lower {p} (i : Invites m τ) (hx : X.Pos) (t : X.Tests X F g)
    (h : PriceLow m τ F p) :
    m.Lower (X.tap τ g) p :=
  let ⟨_,_,_,u,c,e,r,b⟩ := h
  shift i hx b (slices u r c t hx e).symm

public theorem Stamp.lower_inv {q} (i : Invites m τ) (hx : X.Pos)
    (s : X.Stamp F U g) (u : (Op J X)ˣ) (eu : u.val = X.tap τ g)
    (h : PriceHigh m τ U q) :
    m.Lower (u⁻¹).val q :=
  let ⟨_,_,_,hy,t,e,b⟩ := h
  shift i hx b (slices u eu s.trim t hy e)

public lemma Stamp.isUnit (s : X.Stamp F U g) (h : ∀ j, U (τ j) = 0) :
    IsUnit (X.tap τ g) := by
  have v (j) : IsUnit (X.tap τ g j) := by
    obtain ⟨i,e⟩ := s.trim.iso (h j)
    have r := L.wires.rank_iso i
    rw [e, dispatch, X.rank_send, X.size_tag] at r
    exact (Mor.isUnit_iff _).mpr ((len_faithful _).isIso_iff.mpr ⟨r,r⟩)
  exact ⟨⟨_, fun j => ((v j).unit⁻¹).val,
    funext (fun j => (v j).unit.val_inv), funext (fun j => (v j).unit.inv_val)⟩, rfl⟩


public lemma Cuts.stamp {F} (h : X.Cuts X U g) (t : X.Tests X F g) :
    X.Stamp F U g :=
  ⟨t, Blade.cleaver h⟩

public lemma PriceLow.of {p} (u : (Op J X)ˣ) (eu : u.val = X.tap τ g)
    (s : X.Cuts X U g) (e : U.Envelope F) (b : m.Bid (u⁻¹).val p) :
    PriceLow m τ F p :=
  ⟨_,_,_,u,Blade.cleaver s,e,eu,b⟩

omit [L.BenchKit] in
public lemma PriceHigh.of {q} (u : (Op J X)ˣ) (eu : u.val = X.tap τ g)
    (hx : X.Pos) (t : X.Tests X F g) (e : U.Envelope F) (b : m.Bid u.val q) :
    PriceHigh m τ U q :=
  ⟨_,_,_,hx,t,e,eu ▸ b⟩

end Spool

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
