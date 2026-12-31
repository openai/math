module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dresser
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Collar
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SeamLimit

/-!
# Seam actors across a sequence of arcs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter Scene Shape _root_.OAI.NumberTheory.Langlands.Witt

namespace Deck.Chart.Arc

open AlgebraicGeometry.Langlands

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
  {Y : Deck O σ} {D : CFF.FunctionField R.k} {T U : Finset D.Places}
  {b : BG Y.special D T} {j : Y.Chart b}
  {F : FieldOver R.toGround} {C : Scene S F}
  {W : Setting R} {r : Reading W O} {ct : Y.Activation r C}
  {δ : ℝ}

def actorShadow (x : j.Arc ct U δ) (z : x.Spot) :=
  b.backdrop.evalActor (x.Γ.branch z) (Backdrop.validBranch x.sub x.Γ z)

structure Buttonhole (x : j.Arc ct U δ) (z : x.Spot) (f : C.Framed)
    (a c : S.Changes F.osc.WB) : Prop where
  transfer : (x.path.evalTune z).Transfer (Tune.ofFramed f).mer a
  shadow : Changes.map WB.witt c = x.actorShadow z

lemma Buttonhole.unique {x : j.Arc ct U δ} {z : x.Spot} {f}
    {a c a' c'} (h : x.Buttonhole z f a c) (h' : x.Buttonhole z f a' c') :
    a = a' ∧ c = c' :=
  ⟨h.transfer.unique h'.transfer,
    Changes.inj_via_lens WB.witt_injective (h.shadow.trans h'.shadow.symm)⟩

variable {I : Type} {Δ : UFrame I}
  {x : I → j.Arc ct U δ} {z : (i : I) → (x i).Spot} {f : I → C.Framed}

lemma buttonhole_often [ReadingAPI] (hd : 0 < δ)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in Δ.f, LegsBound (x i).Γ U ε)
    (hm : ∀ᶠ i in Δ.f,
      (f i).strings = (x i).path.strings (z i) ∧
      (Tune.ofFramed (f i)).mer.Agrees
        (b.backdrop.localTune ((x i).Γ.branch (z i))).mer (δ/2))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in Δ.f, ∃ a c, (x i).Buttonhole (z i) (f i) a c ∧
      a.Pole ε ∧ c.Pole ε ∧ a.Agrees c (δ/2-ε) := by
  obtain ⟨d,hd',k⟩ := ReadingAPI.bound F b.backdrop
  filter_upwards [hm, hs (ε / d) (by positivity)] with i hi legs
  have k' {u} := k (x i).sub (x i).Γ (div_nonneg hε.le hd'.le)
    (fun _ hw => legs _ ((x i).sub hw)) (u := u)
  rw [mul_div_cancel₀ _ hd'.ne'] at k'
  obtain ⟨a,ht,ha,c,hc,e,u⟩ := Path.collar_actor ((x i).follows.mono (by linarith))
    (by positivity) k' (v := Tune.ofFramed (f i)) hi.1 hi.2
  exact ⟨a,c,⟨ht,u⟩,ha,hc,e⟩

lemma buttonhole_sequence [ReadingAPI]
    (hd : 0 < δ) (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in Δ.f, LegsBound (x i).Γ U ε)
    (hm : ∀ᶠ i in Δ.f,
      (f i).strings = (x i).path.strings (z i) ∧
      (Tune.ofFramed (f i)).mer.Agrees
        (b.backdrop.localTune ((x i).Γ.branch (z i))).mer (δ/2)) :
    ∃ a c : I → S.Changes F.osc.WB,
      (∀ i, (changeWB ⊤ (a i)).Fits (S.inputs.map F.admitBar ct.q)) ∧
      (∀ᶠ i in Δ.f, (x i).Buttonhole (z i) (f i) (a i) (c i) ∧ (a i).Agrees (c i) (δ/4)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in Δ.f, (a i).Pole ε ∧ (c i).Pole ε) := by
  choose a c hf he using (show ∀ i, ∃ a c : S.Changes F.osc.WB,
      (changeWB ⊤ a).Fits (S.inputs.map F.admitBar ct.q) ∧
      (∀ a' c', (x i).Buttonhole (z i) (f i) a' c' → a = a' ∧ c = c') from by
    intro i
    by_cases h : ∃ a c, (x i).Buttonhole (z i) (f i) a c
    · obtain ⟨a,c,k⟩ := h
      exact ⟨a,c,(k.transfer.raw_act ct.scene ⊤).choose,fun _ _ => k.unique⟩
    · refine ⟨1,1,?_,fun _ _ k => (h ⟨_,_,k⟩).elim⟩
      rw [changeWB, map_one, map_one]
      exact Actor.fits_one _)
  refine ⟨a,c,hf,?_,fun ε hε => ?_⟩
  · filter_upwards [buttonhole_often hd hs hm (δ/4) (by positivity)] with i hi
    obtain ⟨_,_,k,_,_,e⟩ := hi
    obtain ⟨rfl,rfl⟩ := he i _ _ k
    exact ⟨k, by rwa [show δ/4 = δ/2-δ/4 by ring]⟩
  · filter_upwards [buttonhole_often hd hs hm ε hε] with i hi
    obtain ⟨_,_,k,p,q,_⟩ := hi
    obtain ⟨rfl,rfl⟩ := he i _ _ k
    exact ⟨p,q⟩

end Deck.Chart.Arc
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
