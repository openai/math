module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Hot
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Braid

/-!
# Reading the rear as well

Upgrade a tier reading with a rear reading controlled by the tier.
Use a gate disentangling the control to compute the sums and pairings.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Real

/-- Entropy can't increase under projection. -/
class ProjectionBound : Prop where
  fst {X Y Z : Type} (p : FinLaw X) (f : X → Y × Z) :
    p.entropy (fun x => (f x).1) ≤ p.entropy f

variable {A R T U : Alphabet} {S : Static} {C : Climate S}

private lemma twist (v z : Port U R) :
    ∃ e : R ≃ R, ∀ x, v.get (e x) = z.get x := by
  obtain ⟨X,g,rfl⟩ := v.exists_gate
  obtain ⟨Y,k,rfl⟩ := z.exists_gate
  have cc : Nat.card (U × X) = Nat.card (U × Y) :=
    Nat.card_congr (g.toEquiv.trans k.toEquiv.symm)
  rw [Nat.card_prod,Nat.card_prod] at cc
  obtain ⟨f⟩ := Finite.card_eq.mp (Nat.eq_of_mul_eq_mul_left Nat.card_pos cc.symm)
  refine ⟨(k.toEquiv.symm.trans (Equiv.prodCongr (.refl _) f)).trans g.toEquiv, ?_⟩
  intro x
  change (g.toEquiv.symm (g.toEquiv _)).1 = _
  rw [Equiv.symm_apply_apply]
  rfl

private lemma undo (v : Port U R) (z : A → Port U R) :
    ∃ g : (A.prod R).Gate (A.prod R),
      ∀ x : A × R, (g.port.get x).1 = x.1 ∧
        v.get (g.port.get x).2 = (z x.1).get x.2 := by
  choose e he using fun a => twist v (z a)
  let f : A × R ≃ A × R :=
    { toFun := fun x => (x.1,e x.1 x.2)
      invFun := fun y => (y.1,(e y.1).symm y.2)
      left_inv := by intro x; simp
      right_inv := by intro x; simp }
  exact ⟨⟨f.symm,trivial⟩, fun x => ⟨rfl, he ..⟩⟩

private lemma joint (h : C.Valid) (t : Port T A) (z : A → Port U R)
    {u k : ℝ} (hu : 0 ≤ u) (hk : 0 ≤ k) :
    ∃ (p : Port (T.prod U) (A.prod R)) (r : Port U (A.prod R)),
      (∀ x : A × R, p.get x = (t.get x.1, (z x.1).get x.2)) ∧
      C.tag (t.trans (.left _ R)) u + C.tag r u = C.tag p u ∧
      pairing (C.tag (.left A R) k) (C.tag p u) =
        k * u * log (Nat.card T) := by
  let v := z (Classical.arbitrary _)
  obtain ⟨g,hg⟩ := undo v z
  refine ⟨(t.prod v).trans g.port, (v.trans (.right ..)).trans g.port, fun x => ?_, ?_, ?_⟩
  · exact Prod.ext (congrArg t.get (hg x).1) (hg x).2
  · have et : C.tag (t.trans (.left _ R)) u =
        C.tag ((t.trans (.left _ R)).trans g.port) u :=
      h.tag_eq_hot hu (fun x y => by simp only [Port.get_trans,Port.get_left,(hg x).1,(hg y).1])
    rw [et]
    simp only [Climate.tag_trans]
    rw [← Rack.run_add, tag_prod h]
    rfl
  · have ea : C.tag (.left A R) k = C.tag ((Port.left A R).trans g.port) k :=
      h.tag_eq_hot hk (fun x y => by simp only [Port.get_trans,Port.get_left,(hg x).1,(hg y).1])
    rw [ea,Climate.tag_trans,Climate.tag_trans,pairing_run,tag_left,tag_prod h,
      pairing_weave h (placed_thermal ..) (placed_zero h _) (placed_tag h ..) (placed_tag h ..)]
    rw [pairing_comm,h.pairing_tag_thermal]
    simp [mul_comm k u]

theorem upgrade [ProjectionBound] [EN.PredictionResults] (h : C.Valid)
    (t : Port T A) (z : A → Port U R)
    {Y : Alphabet} (y : Port Y (A.prod R))
    [AddCommGroup T] [AddCommGroup U] (f : Y → T × U)
    {u k e : ℝ} (hu : 0 ≤ u) (hk : 0 ≤ k)
    (size : Nat.card T * Nat.card U = Nat.card Y)
    (err : (FinLaw.unif (A × R)).entropy
      (fun x => (t.get x.1, (z x.1).get x.2) - f (y.get x)) ≤ e) :
    ∃ (p : Port (T.prod U) (A.prod R)) (r : Port U (A.prod R)),
      C.tag (t.trans (.left _ R)) u + C.tag r u = C.tag p u ∧
      dist (C.tag p u) (C.tag y u) ^ 2 ≤ 4*(u^2*e) ∧
      pairing (C.tag (.left A R) k) (C.tag p u) -
        pairing (C.tag (.left A R) k) (C.tag y u) ≤ 2*k*u*e := by
  obtain ⟨p,r,get,eqn,pair⟩ := joint h t z hu hk
  refine ⟨p,r,eqn,?_,?_⟩
  · let : AddCommGroup (T.prod U) := inferInstanceAs (AddCommGroup (T × U))
    refine predict_near h y p hu f ((Nat.card_prod T U).trans size).symm ?_
    simp only [get]
    exact err
  · have a := predict_hot h y (t.trans (.left _ R)) hu hk (fun v => (f v).1)
      ((ProjectionBound.fst (FinLaw.unif (A × R))
        (fun x => (t.get x.1, (z x.1).get x.2) - f (y.get x))).trans err)
    rw [pairing_comm] at a
    rw [pair]
    linear_combination a + hot_mono h (.left A R) y t hk hu

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
