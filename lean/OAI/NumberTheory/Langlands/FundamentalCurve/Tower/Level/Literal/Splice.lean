module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Shade
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Echo
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.GridRack
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Eligible

/-!
# Reading all entries on a spool
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
@[expose] public section

open ArithmeticIntersections ED Pairing HeckeLFunctions Arith Spool
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Division] [Algebra K0 B.k]
variable {L : T.Level} {X Y Z : L.Spool}
variable {d e : Type} [Fintype d] [Fintype e]
variable {n : ℕ}

attribute [local instance low] InnerProductSpace.complexToReal

variable [SecondCountableTopology T.K] [L.BenchKit] [L.Running]
open scoped BenchKit
open Wires.Denoms


section
variable {k A C S : Type} [CommRing k] [Ring A] [Ring C] [Ring S]
  [Algebra k A] [Algebra k C] [Algebra k S]

omit [Division] in
lemma corestrict (g : A →ₐ[k] S) (i : C →ₐ[k] S) (hi : Function.Injective i)
    (h : ∀ x, ∃ y, i y = g x) : ∃ f : A →ₐ[k] C, ∀ x, i (f x) = g x := by
  choose f hf using h
  exact ⟨{
    toFun := f
    map_add' := fun _ _ => hi (by rw [hf,map_add,map_add,hf,hf])
    map_zero' := hi (by rw [hf,map_zero,map_zero])
    map_mul' := fun _ _ => hi (by rw [hf,map_mul,map_mul,hf,hf])
    map_one' := hi (by rw [hf,map_one,map_one])
    commutes' := fun _ => hi (by rw [hf,g.commutes,i.commutes])
  },hf⟩
end


variable {w : B.pool.Word}

section
omit [Division] [Algebra K0 B.k]

omit [L.Running] in
lemma sheet_lift (hn : 0 < n) (e : X.tag = w.baseObj) (x : sheet L n w) :
    ∃ f, Shade f ∧ ∀ p, view p x.val = echo X e (f p) := by
  have aux {Z : L.wires.C} (e : Z = w.baseObj) :
      ∃ u : Poses L n → Mor Z Z, L.denoms.Background (context L n) u ∧
        ∀ p, view p x.val = B.put w (e ▸ u p) := by
    subst Z
    have h := ((L.game.stage (context L n)).mem_word ..).mp x.property
    obtain ⟨u,hu,he⟩ := L.rigGame.lift hn w h.bg
    exact ⟨u,hu,fun p => (congrFun he p).symm⟩
  obtain ⟨u,hu,he⟩ := aux e
  let f (p) : X.End := X.recv X (u p)
  have t (p) : X.send X (KEnd.hom (f p)) = u p :=
    X.send_recv X (hu.covariant.strict p).rat
  exact ⟨f,hu.congr (fun p => (t p).symm),fun p => by rw [he,echo,t]⟩

lemma echo_injective (e : X.tag = w.baseObj) : Function.Injective (echo X e) := by
  rw [← show ⇑(echoMap e) = _ from funext (echoMap_eq e)]
  exact (echo_placed e).injective
end

variable {a : Instrument n d X}

lemma Roll.shade (R : Roll a w) (hn : 0 < n) (x) :
    Shade (fun p => R.read p x) := by
  obtain ⟨f,hf,e⟩ := sheet_lift hn R.tag x
  have he : (fun p => R.read p x) = f :=
    funext fun p => echo_injective R.tag ((R.view_eq p x).symm.trans (e p))
  exact he.symm ▸ hf

/-- For a prescribed word, realizing the coefficients in the sheet
suffices. -/
lemma splice (hn : 0 < n) (e : X.tag = w.baseObj)
    (ink : a.C →ₐ[B.k] sheet L n w)
    (h : ∀ p x, view p (ink x).val = echo X e (a.act p x)) :
    ∃ R : Roll a w, R.ink = ink := by
  have lifts p := corestrict ((view p).comp (sheet L n w).val)
    (echoMap e) (echo_placed e).injective (fun x => by
      obtain ⟨f,_,t⟩ := sheet_lift hn e x
      exact ⟨_,(echoMap_eq e (f p)).trans (t p).symm⟩)
  choose read read_eq using lifts
  have eqn p x : view p x.val = echo X e (read p x) :=
    (read_eq p x).symm.trans (echoMap_eq e _)
  exact ⟨⟨e,read,ink,eqn,fun p x =>
    echo_injective e ((eqn p _).symm.trans (h p x))⟩,rfl⟩

lemma splice_entries (hn : 0 < n) (e : X.tag = w.baseObj)
    (h : ∀ x, ∃ y : sheet L n w, ∀ p, view p y.val = echo X e (a.act p x)) :
    Nonempty (Roll a w) := by
  let i := AlgHom.pi (fun p => (view p).comp (sheet L n w).val)
  have hi : Function.Injective i := fun _ _ eq =>
    Subtype.ext (Subtype.ext (funext (congrFun eq)))
  obtain ⟨ink,he⟩ := corestrict (AlgHom.pi fun p => (echoMap e).comp (a.act p))
    i hi (fun x => by
      obtain ⟨y,hy⟩ := h x
      exact ⟨y,funext fun p => (hy p).trans (echoMap_eq e _).symm⟩)
  obtain ⟨R,_⟩ := splice hn e ink fun p x =>
    (congrFun (he x) p).trans (echoMap_eq e _)
  exact ⟨R⟩


lemma Roll.covariant (R : Roll a w) (hn : 0 < n) (x) :
    L.wires.score.Covariant (fun p => X.send X (KEnd.hom (R.read p x))) :=
  Background.covariant (R.shade hn x)

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
