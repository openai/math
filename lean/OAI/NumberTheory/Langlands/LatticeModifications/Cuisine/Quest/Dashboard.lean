module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.License
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ShadeTools.Tools
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Belt
import all OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.League
import OAI.NumberTheory.Langlands.ULPlan.Complete

/-!
# Peak earnings when speed varies

The final descent from paid cash to bare meal is very close to
`Quest.League`; reuse its lift and reading lemmas (private).
Here we pay with a soft raw recipe. For rational speeds we explicitly use
the original earnings theorem.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open Filter _root_.Topology Mandate PIT LongBridge Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {M : Machine I} {P : Site l y}
variable [Serre.Available.{0}]

namespace GoodCab

variable {r : Cab M P} {c : CurtainFor r} {j : ℚ} {x : Qty} {a : Batch M.N} {k : ℝ}

private theorem complete (h : GoodCab r c) : LengthComplete (till r.U r.lamp).C :=
  letI := h.fair.ci
  inferInstanceAs (LengthComplete (r.U.ranked (fun i => ((bulbs r.lamp) i).Short.C)).cat)

variable [ShadeTools] [ReceiptAPI] (h : GoodCab r c)

private theorem lift
    (Z : Qty → (a : Batch M.N) → Worth.Mask S → Sb (cash r a)) :
    ∃ B : Book r, ∀ x a (ρ : Ray h.fair.toGlass (vault r) a) m,
      h.fair.toGlass.α.atSub ρ.iso (B.k x a m) = Z x a m := by
  obtain ⟨_,H,_⟩ := h.often.exists
  exact (ReceiptAPI.league H 0).lift Z

omit [ReceiptAPI] in
private theorem sat : h.fair.toGlass.α.SaturatedEmbedding :=
  h.fair.down.α_sat h.fair.clear h.fair.fac h.fair.full

/-- For recording a real probe, read from underneath, through slow Rich drives.
It suffices to test each of the slow preliminary kernels in cash. Individually
this uses the depth estimate: the slit uses all depths T,
in particular one where the probes compare (T at slow drive,
t at actual speed). -/
private theorem record [LengthComplete (till r.U r.lamp).C]
    (wx : Admitted r j x a k) (m)
    (K : Sb (meal r.U r.bare.lamp a))
    (e : h.fair.toGlass.α.atSub (h.ray wx).iso K = soft r c j x a (fun _ => True) m)
    {t : ℝ} (ht : 0 ≤ t) (R : Receipts M a) (hR : Receipts.Valid r.U R)
    (Y : ∀ i, Sb (glow r.bare.lamp a i))
    (red : ∀ᶠ i in r.U.f, (c i).Reduces
      ((r.screen (Worth.link P.s m j t)).claim R i) (Y i)) :
    ((plank r.U r.bare.lamp).totalIso _ (h.ray wx).fits).hom.push K ≤
      (plank r.U r.bare.lamp).sub _ Y := by
  let := h.fair.ci
  have r0 := h.ray wx
  have faith := h.sat.faithful
  rw [Mor.push_le_iff, ← faith.atSub_le_iff r0.iso, e]
  refine (soft_le_iff wx).mpr fun w H l p _ => ?_
  obtain ⟨Ω,le,pos⟩ := exists_around m
  rw [Ticket.clip le]
  obtain ⟨_,ok,deep⟩ := ReceiptAPI.deep H pos p l le ht R hR
  have tk := ((ReceiptAPI.league H j).charter pos).ticket p
  obtain ⟨K', E⟩ := h.sat.atSub_surj r0.iso ((chest (r.drive w) Ω x a).K0 j m)
  have cut := (ker_read _ tk.live r0.good j m ok).trans (sup_le_sup deep le_rfl)
  have read := r0.read faith K' _ E _ cut Y red
  exact E.ge.trans ((faith.atSub_le_iff r0.iso _ _).mpr (Mor.push_le_iff.mp read))

variable [Strike]
include h

-- The following proof of descent is adapted directly from League.shines.
private theorem shinesSoft (j : ℚ) : Shines r c j := by
  have := h.complete
  have faith := h.sat.faithful
  obtain ⟨B, eff⟩ := h.lift (fun x a => effective (pre r j x a))
  obtain ⟨B₀,raw⟩ := h.lift (fun x a => soft r c j x a (fun _ => True))
  refine shines_of_merit r c ⟨B,B₀,h.fair, ?_, ?_⟩
  · constructor
    · intro x a ys m k w z
      have wx : Admitted r j x a k := ⟨w, ys, m, z⟩
      exact (revenue_across h.fair.toGlass.scales _ (eff x a (h.ray wx))).mpr (h.locals wx).revenue
    · intro x a ys n k x' a' ys' n' k' w z w' z' _ _ f m
      have wx : Admitted r j x a k := ⟨w, ys, n, z⟩
      have wx' : Admitted r j x' a' k' := ⟨w', ys', n', z'⟩
      change (mealMap r.U r.bare.lamp f).push (B.k x a m) ≤ B.k x' a' m
      rw [← faith.atSub_le_iff (h.ray wx').iso,
        h.sat.exact.atSub_push (h.ray wx).iso, (h.ray wx).natural (h.ray wx') f, eff, eff]
      exact h.sends wx wx' f m
  · intro x a ys mark k w z
    have wx : Admitted r j x a k := ⟨w, ys, mark, z⟩
    have r0 := h.ray wx
    have loc := h.locals wx
    have bound := h.soft_bound (C := fun _ => True) wx (Eventually.of_forall (fun _ => trivial))
    constructor
    · intro m
      rw [← faith.atSub_le_iff r0.iso, raw, eff]
      exact h.soft_le_eff wx m
    · refine ⟨?_, bound.mass, ?_⟩
      · intro m n mn
        rw [← faith.atSub_le_iff r0.iso, raw, raw]
        exact bound.anti mn
      · intro m
        rw [← h.fair.toGlass.scales.quot_atSub r0.iso, raw]
        exact bound.bound m
    · intro Ω pos
      refine ⟨r0, ?_⟩
      change Assembly Ω (fun m => h.fair.toGlass.α.atSub r0.iso (B.k x a m))
        (income r j x k) _
      rw [funext (eff x a r0)]
      exact ((h.localRevenue wx pos).assembly loc.maskBound).toEffective
    · intro _ m t ht R hR Y red
      exact h.record wx m _ (raw x a r0 m) ht R hR Y red

private theorem shines (j : ℚ) : Shines r c j := by
  by_cases rat : P.s.Rational
  · exact (ReceiptAPI.league (h.2.self_of_nhds rat) j).shines
  · exact h.shinesSoft j

/-- Actual recipe on admitted packets is pinned to effective cash kernels:
both are Revenue and have Assembly at each positive-area viewport with the
same arrows. Hence they read identically as kernels. -/
private theorem recipe_eq [LengthComplete (till r.U r.lamp).C]
    (wx : Admitted r j x a k) (m) :
    h.fair.toGlass.α.atSub (h.ray wx).iso ((recipe r c j).k x a m) =
      effective (pre r j x a) m := by
  obtain ⟨_,_,z⟩ := wx.2
  obtain ⟨Ω,le,pos⟩ := exists_around m
  have sr := h.shines j
  have earned := (sr.deserves wx.1 z).earned pos
  let K := fun m => h.fair.toGlass.α.atSub (h.ray wx).iso ((recipe r c j).k x a m)
  have revenue : Revenue K (income r j x k) :=
    (revenue_across h.fair.toGlass.scales _ (fun _ => rfl)).mp (sr.good.earns wx.1 z)
  have A := (h.localRevenue wx pos).assembly (h.locals wx).maskBound
  change K m = _
  rw [← inf_eq_right.mpr le]
  exact (revenue.ker_eq earned.assembly m).symm.trans (A.effective_ker m).symm

private theorem recipe_le {w} (g : GoodCab (r.drive w) c) (le : P.s.w ≤ w)
    (wx : Admitted r j x a k) (wx' : Admitted (r.drive w) j x a k) (m) :
    (recipe r c j).k x a m ≤ (recipe (r.drive w) c j).k x a m := by
  have := h.complete
  rw [← h.sat.faithful.atSub_le_iff (h.ray wx).iso, h.recipe_eq wx m]
  have e : pre r j x a ≤ pre (r.drive w) j x a := h.pre_le wx le
  exact (Dyno.effective_le e m).trans (g.recipe_eq wx' m).ge

end GoodCab

theorem license_of_receipt [ShadeTools] [ReceiptAPI] [Strike] : License where
  shines h := h.shines
  mono h g le := fun u v z m => h.recipe_le g le ⟨u,_,_,z⟩ ⟨v,_,_,z⟩ m

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
