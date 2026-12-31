module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Mast.Rotor.Extract
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Whirl

/-!
# Low recovery for toric stencil
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Rotor

open MGL Gale Tags.String

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {X : Sheet p} {P r : ℝ} {N : ℕ}
  {y : ℕ → S.QuakeShape} {v : Venue l y} {Z : Finset ℕ}
  {k : Z} {a : l.Rig} {z : S.Timbre p} {c : ℕ}
  {o : a.mast.Rotor z (v.quake k) c} {solo : ∀ i : Z, i = k}
  {b : v.Pose Z} {u : a.U z}
  {rain : v.Pose Z → ℝ} {allowed : Set (v.Pose Z)}
  {w : Arrays S Z} {n n₀ : ℕ} {H ε C K : ℝ}

open Tori

lemma veer {E : ℕ → ℕ} {price T h : ℝ} {pred : S.Timbre p → Prop}
    {list : Set (Stave S.aux ℤ)}
    (hE : ∀ i, i ≤ E i)
    (stencil : Stencil a.native E C price T h pred (a.toric '' list)) (hz : pred z)
    (cl : ClimateAt rain allowed ε n N b)
    (test : Tested u (E (n+c)) C)
    (recov : Recovery (o.pose solo b) (fun d => u d.1 d.2) rain allowed w H P ε N K)
    (hN : E (n+c) + c ≤ N)
    {D} (hT : 0 < T) (hD : T ≤ D)
    (pay : price * D + 2*K ≤ 2*ε*H) :
    ∃ e ∈ S.levels (E (n+c)), ∃ B ∈ list, ∀ y : a.String z,
      Synch T (a.cm B z) y →
      ∃ x : a.String z, Synch D x y ∧
        (o.pose solo b (e,x)).Tier (E (n+c) + c) ∧
        rain (o.pose solo b (e,x)) ≤ rain b + 4*ε*H := by
  obtain ⟨d,hd,x,hx,eq⟩ := o.exists_pose solo b rfl cl.tier
  have hin : u d x ≤ rain b + ε*H + K := by
    have le : n ≤ N := by have := hE (n+c); omega
    have ad : o.pose solo b (d,x) ∈ allowed := by rw [eq]; exact cl.admits rfl (cl.tier.mono le)
    have bound := (abs_le.mp (recov.estimate ad)).2
    rw [eq] at bound
    dsimp at bound
    linarith only [bound]
  obtain ⟨_,⟨B,hB,rfl⟩,e,re,low⟩ := stencil.low hz _ u test d hd x hx
  refine ⟨e,re.tier,B,hB,fun y hy => ?_⟩
  obtain ⟨x',sx',cheap⟩ := low D hD y hy
  have hx' := ((hy.trans (sx'.mono hD)).bounded_iff hT).mp (a.cm_bound _ _)
  have tier := o.tier solo b (d := (e,x')) re.tier (hx'.weaken (by omega))
  refine ⟨x',sx'.symm,tier,?_⟩
  have bound := (abs_le.mp (recov.estimate (cl.admits rfl (tier.mono hN)))).1
  dsimp at bound
  linarith only [bound,pay,cheap,re.bass_le,hin]

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Rotor
