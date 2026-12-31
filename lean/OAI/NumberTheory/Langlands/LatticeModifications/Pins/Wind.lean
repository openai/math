module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Wheel
public import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Route
import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Plain

/-!
# Permutation action on the first stock
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pins

open scoped Ac
open Slots Probability.Langlands.Amal WireSys

variable {A C : Ac.{0}} [Tensor A] [Tensor C]
    {P : WireSys C} {K : PackOn (book (Color P)) C}
    {W : Stock C (store (Color P))}
    (H : P.Amplifier K W.sys) (w : Wheel K)
    (h : H.Full) (d : H.Dances (.id _) W.ctrl.storage)
    (free : P.Free) {J : TFun A C}

private theorem tucked_id
    {F : TFun C C} (f : W.sys.EmbOver F W.sys)
    (e : J.seq F = J) (s : w.Strict H f)
    (h : H.Full) (free : P.Free)
    (eq : F = .id C) {X} (p : (W.sys.pull J).pred X) :
    tuck f e p = p := by
  subst F
  obtain rfl := s.uniq (Wheel.strict_id ..) free h
  exact wrap_inj W.sys (wrap_tuck _ e p)


private theorem tucked_seq
    {F G L : TFun C C} {f : W.sys.EmbOver F W.sys}
    {g : W.sys.EmbOver G W.sys} {l : W.sys.EmbOver L W.sys}
    (ef : J.seq F = J) (eg : J.seq G = J) (el : J.seq L = J)
    (sf : w.Strict H f) (sg : w.Strict H g) (sl : w.Strict H l)
    (h : H.Full) (free : P.Free)
    (eq : F.seq G = L) {X} (p : (W.sys.pull J).pred X) :
    tuck l el p = tuck g eg (tuck f ef p) := by
  subst L
  obtain rfl := sl.uniq (sf.seq sg) free h
  exact wrap_inj W.sys ((wrap_tuck _ el p).trans
    ((wrap_tuck _ eg _).trans
      (wrap_lift (wrap_tuck _ ef p) fun {_} p => wrap W.sys (g p))).symm)

private theorem tucked_route [Reamp.{0}]
    {F : TFun C C} {f : W.sys.EmbOver F W.sys}
    (e : J.seq F = J) (s : w.Strict H f)
    (h : H.Full) (d : H.Dances (.id _) W.ctrl.storage)
    (n) {X} (p : (W.sys.pull J).pred X) :
    tuck f e (W.slide (Move.serial n) p) = W.slide (Move.serial n) (tuck f e p) := by
  apply wrap_inj W.sys
  refine (wrap_tuck ..).trans ?_
  refine (congrArg (wrap W.sys) (s.serial h d n p)).trans ?_
  exact wrap_lift (wrap_tuck _ e p).symm fun {_} p => wrap W.sys (W.slide _ p)


private theorem tucked_slot
    {F : TFun C C} {f : W.sys.EmbOver F W.sys}
    (e : J.seq F = J) (s : w.Strict H f)
    (d : H.Dances (.id _) W.ctrl.storage)
    (a : Color P) :
    ∃ b, ∀ {X} (p : P.pred (K.bat (single (a,0)) ⊗ₒ J X)),
      W.ctrl.Supports ({(b,0)} : Set (Slot (Color P))) (tuck f e (H.close _ p)) := by
  obtain ⟨b,hb⟩ := s.at_slot a
  refine ⟨b, fun p => ?_⟩
  obtain ⟨q,m⟩ := hb p
  have z := (wrap_tuck f e _).trans (congrArg (wrap W.sys) m)
  let pred (u : (X : C) × W.sys.pred X) :=
    W.ctrl.Supports ({(b,0)} : Set (Slot (Color P))) u.2
  apply (congrArg pred z).mpr
  unfold pred
  rw [← Finset.coe_singleton]
  exact d.support _ _

variable [Abel A] [Measured A]
    {B : Ac.{0}} [Tensor B] [Abel B] [Measured B]
    {Λ : Type} {x : Tuple Λ B} {y : Tuple Λ A} {j : TFun A B}
    (k : Nova j x y J P)

private theorem rise [Reamp.{0}]
    (h : H.Full) (free : P.Free) (σ) :
    ∃ f : W.sys.EmbOver (k.act σ) W.sys, w.Strict H f := by
  let g τ := (k.raw free τ).some
  let on (τ) (a : Color P) : Color P :=
    ⟨k.act τ a.1, ((g τ).mass_eq _).symm.trans a.2⟩

  have inv (σ τ) (e : τ * σ = 1) : Function.LeftInverse (on τ) (on σ) := by
    intro a
    apply Subtype.ext
    change ((k.act σ).seq (k.act τ)) a.1 = a.1
    rw [k.act_seq,e,k.act_one]
    rfl
  exact w.rise_exists H h ⟨on σ,on σ⁻¹,inv _ _ (inv_mul_cancel _),inv _ _ (mul_inv_cancel _)⟩
    (fun _ => rfl) (g σ)

include h d free w in
public theorem wind [Reamp.{0}] :
    ∃ (r : Equiv.Perm ℕ → (W.pull J).port.Emb (W.pull J).port)
      (z : Λ → (W.sys.pull J).pred (fork A)),
      (∀ {X} (p : (W.pull J).sys.pred X), r 1 p = p) ∧
      (∀ σ τ {X} (p : (W.pull J).sys.pred X), r (σ*τ) p = r σ (r τ p)) ∧
      (∀ σ n {X} (p : (W.pull J).sys.pred X),
        r σ ((W.pull J).slide (Move.serial n) p) =
        (W.pull J).slide (Move.serial n) (r σ p)) ∧
      (∀ σ, ∃ b, ∀ l, (W.pull J).ctrl.Supports
         ({(b,0)} : Set (Slot (Color P))) (r σ (z l))) ∧
      (∀ σ, Tag H J (fun l => r σ (z l)) (k.z (σ 0))) := by
  choose f sf using rise H w k h free
  let r σ : (W.pull J).port.Emb (W.pull J).port := tuck (f σ) (k.act_base σ)
  let a : Color P := ⟨(k.z 0).obj,k.battery 0⟩
  let t := single (a,0)
  let i : IsoA (k.z 0).obj (K.bat t) := (w a).symm
  let b l := i.inv ≫ₐ (k.z 0).op l ≫ₐ i.hom
  let z l : (W.sys.pull J).pred (fork A) := H.close t (code P J (b l))
  have tag : Tag H J z (k.z 0) :=
    ⟨t,b,⟨i,fun _ => (IsoA.hom_inv_seq ..).symm⟩, fun _ => rfl⟩
  refine ⟨r,z,
    fun p => tucked_id H w _ _ (sf _) h free k.act_one p,
    fun σ τ _ p => tucked_seq H w _ _ _ (sf _) (sf _) (sf _) h free (k.act_seq τ σ) p,
    fun σ n _ p => tucked_route H w _ (sf σ) h d n p, ?_,?_⟩
  · intro σ
    obtain ⟨b,hb⟩ := tucked_slot H w (k.act_base σ) (sf σ) d a
    exact ⟨b, fun l => hb _⟩
  · intro σ
    obtain ⟨x,hx⟩ := (sf σ).spin
    exact (tag.map x (f σ) (k.act_base σ) hx).same (k.act_tuple σ 0)

end OAI.NumberTheory.Langlands.LatticeModifications.Pins
