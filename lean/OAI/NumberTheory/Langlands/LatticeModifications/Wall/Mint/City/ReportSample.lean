module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Sample
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Detection
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.ReportAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Road.Spot
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Site.SpotSub
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion.Ore
import OAI.NumberTheory.Langlands.AG.GD.Vertical
import OAI.NumberTheory.Langlands.AG.GD.SimplicialPair

/-! # Reports from samples in a bundle -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion

variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  [Finite σ]
  {C : City S σ T} [C.Flourishes] {i j : C.Site}

open Node
variable {D : Node.Tower R.k A} {π : ∀ a, (D.obj a).Map (T.obj a)}
  (b : D.Bundle T π) {z : i.Q.Pixel} {u : (i.spot z).Map (D.obj i.age)}

include b in
lemma Road.bundle (f : C.Road i j) {n x P}
    (e : (u.trans (π i.age)).Agrees (i.far z))
    (m : (i.spot z).Match (i.Q.value z) n (u.kPull x) P) :
    ∃ v : (j.spot (f.pixel z)).Map (D.obj j.age),
      (v.trans (π j.age)).Agrees (j.far _) ∧
      (j.spot (f.pixel z)).Match (j.Q.value _) n (v.kPull ((D.step f.le).kPull x)) (f.poly P) := by
  obtain ⟨v,a,c⟩ := b.cart f.le _ ((f.focus le_rfl).trans u) (j.far _) ⟨
    (e.some.pre (f.focus le_rfl).map).vertical (f.focus_far le_rfl).some⟩
  refine ⟨_,c,?_⟩
  rw [← Node.Map.kPull_trans,a.kPull_eq,Node.Map.kPull_trans]
  exact f.focus_match _ m

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [C.Detects] [Dulling R.k]

namespace Site
include b

lemma fades_sample (t : D.Warm) {n : ℕ} {x P}
    (e : (u.trans (π i.age)).Agrees (i.far z))
    (hx : EO.part n (EO.charge x) = 0)
    (m : (i.spot z).Match (i.Q.value z) n (u.kPull x) P) :
    Fades i z.set P := by
  obtain ⟨j,⟨f⟩,_,a⟩ := i.high (t i.age)
  obtain ⟨k,⟨g⟩,_,c⟩ := j.high (t j.age)
  apply Ore.fades Flourishes.ore f
  apply Ore.fades Flourishes.ore g
  obtain ⟨_,e',m'⟩ := f.bundle b e m
  obtain ⟨w,_,m''⟩ := g.bundle b e' m'
  exact detect ((Dulling.dull (h:=D.strict f.le) (g:=D.strict g.le) a c hx).pull w) m''

variable [EAPI R.k] [BMLaws (Space R.k)] [CycleAPI R.k] [ChargeAPI R.k] [WK.StackAPI R.k]

lemma predict_sample (t : D.Warm) {s n α P}
    (e : (u.trans (π i.age)).Agrees (i.far z))
    (h : i.w.Voucher s n α)
    (a : Sample u (i.Q.value z) n ((π i.age).pull α) P) :
    Battalion.Predict i s z.set P := by
  obtain ⟨x,m,hx⟩ := h.witness
  have g : EO.part n (EO.charge ((π i.age).kPull x)) =
      EO.part n ((π i.age).pull α) := by
    rw [← Node.Map.pull_charge,← Node.Map.pull_part,hx,Node.Map.pull_part]
  obtain ⟨y,hy,my⟩ := a ⟨_,g⟩
  have k : EO.part n (EO.charge ((π i.age).kPull x - y)) = 0 := by simp [g,hy]
  intro d Q hQ
  let z' := z ⊓ i.healthy.pixel d
  have le : z' ≤ z := inf_le_left
  have e' : (((zoom le).trans u).trans (π i.age)).Agrees (i.far z') :=
    ⟨e.some.pre (zoom le).map⟩
  apply fades_sample b t e' k
  rw [map_sub, ← Node.Map.kPull_trans,e'.kPull_eq,Node.Map.kPull_trans (zoom le) u y]
  exact (entry m hQ (z:=z') (fun _ g => g.2)).sub (zoom_match le my)

end Site
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
