module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Shop
public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Combo

/-!
# Internal daybreak interface

Turning the primitive blade costs into disk costs for one observable.
Hypotheses are purely geometric, not arithmetic; all house and residue
checks remain on the input side. The label B is the pad.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Analysis.Langlands

open EN

variable {P : GField} {s : Finset (FinPlace P)} {A B : Lab finiteKit}

structure Roll (D : Shop P s) (emb : ∀ v : FinPlace P, P →+* Cp v.p)
    (A B : Lab finiteKit) (y : A → P) (q : ℕ) (L : ℝ) where
  cel (v) : Combo (D.W.loc v) A B
  nonneg : 0 ≤ L
  base : ∃ v, (cel v).Hit q
  local_hit (v) (hv : v ∈ s)
      {k : ℕ} (hy : ResSlot k (fun x => emb v (y x))) : (cel v).Hit k
  local_still (v) (hv : v ∈ s) (g : MT.Image) (t : ℝ) :
    (cel v).still g t =
      (D.input v hv).ray A 0 (t • g) (fun _ x => emb v (y x))
  budget (b : Blade) :
    ∃ x : State D.W.gen (A.prod B),
      D.W.height x ≤ ↑(b.fee (L + 2) / Square.area : ℝ) ∧
      ∀ v {t}, 0 ≤ t → D.W.sun v (dilate t x) = (cel v).pair b t

class DaybreakAPI : Prop where
  disk {P : GField} {s : Finset (FinPlace P)} {D : Shop P s}
      {emb} {A B : Lab finiteKit} {y} {q} {L}
      (r : Roll D emb A B y q L) :
    Nonempty (SunDisk D emb A y q L)

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
