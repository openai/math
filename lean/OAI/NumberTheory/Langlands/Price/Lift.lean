module

public import OAI.NumberTheory.Langlands.Price.LiftDef
public import OAI.NumberTheory.Langlands.Price.Product.ProductBasic
public import OAI.NumberTheory.Langlands.ScaleDef
public import OAI.NumberTheory.Langlands.Price.Continuation

/-!
# Functoriality and products via lifts
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Filter Topology

variable {C D C' D' : TriCat.{0}}

namespace Com

/-- Scaling on complete prices. -/
@[expose] noncomputable def scale (P : Com C) (k α : ℝ) : Com C := by
  refine ⟨P.1.scale k α, ?_⟩
  by_cases h : 0 < k
  · exact P.2.scale h α
  have eq : P.1.scale k α = P.1.scale 1 α := by simp [Price.scale, h]
  rw [eq]
  exact P.2.scale one_pos α

end Com

namespace Lift

variable (T : Lift C D)

lemma run_scale (P : Com C) {k : ℝ} (hk : 0 < k) (α : ℝ) :
    T.run (Com.scale P k α) = Com.scale (T.run P) k α := by
  let s := Set.Ioi (0:ℝ) ×ˢ (Set.univ : Set ℝ)
  let f {C : TriCat.{0}} (P : Com C) (x : ℝ × ℝ) := Com.scale P x.1 x.2
  have c {C : TriCat.{0}} (P : Com C) : ContinuousOn (f P) s := by
    intro x hx
    rw [ContinuousWithinAt, tendsto_subtype_rng]
    exact tendsto_scale tendsto_const_nhds continuous_fst.continuousWithinAt
      continuous_snd.continuousWithinAt hx.1
  have hs : IsPreconnected s := isPreconnected_Ioi.prod isPreconnected_univ
  have base {C : TriCat.{0}} (P : Com C) : f P (1,0) = P :=
    Subtype.ext P.1.scale_one
  have z {C : TriCat.{0}} (P : Com C) x (hx : x ∈ s) :
      (f P x).1.Z = ((x.1 : ℂ) * ray x.2) • P.1.Z :=
    funext fun X => P.1.scale_Z hx.1 x.2 X
  have eq : Set.EqOn (fun x => (T.run (f P x)).1) (fun x => (f (T.run P) x).1) s := by
    refine eq_of_preconnected hs
      (continuous_subtype_val.comp_continuousOn (T.continuous.comp_continuousOn (c P)))
      (continuous_subtype_val.comp_continuousOn (c _)) ?_
      (show (1,0) ∈ s from ⟨(one_pos : (0:ℝ) < 1),trivial⟩) ?_
    · intro x hx
      rw [T.charge, z _ x hx, z _ x hx, T.charge, map_smul]
    · rw [base, base]
  exact Subtype.ext (eq (show (k,α) ∈ s from ⟨hk,trivial⟩))

variable {T} {U : Lift C' D'} {f : C ⥤ C'} {g : D ⥤ D'}

namespace Respects

lemma charge (h : T.Respects U f g) (P : Com C) (Q : Com C') {z : ℂ}
    (q : ∀ X, Q.1.Z (f.obj X) = z * P.1.Z X) (X) :
    (U.run Q).1.Z (g.obj X) = z * (T.run P).1.Z X := by
  rw [T.charge, U.charge]
  change ((U.lin Q.1.Z) ∘ g.obj) X = _
  rw [← h.lin Q.1.isCharge, show Q.1.Z ∘ f.obj = z • P.1.Z from funext q, map_smul]
  rfl

lemma strict (h : T.Respects U f g) (P : Com C) (Q : Com C')
    (b : P.1.MapBounded Q.1 f) {d} (s : P.1.Strict Q.1 f d) :
    (T.run P).1.Strict (U.run Q).1 g d :=
  ⟨h.high P Q b s.high, h.low P Q b s.low⟩

lemma display (h : T.Respects U f g) (P : Com C) (Q : Com C')
    (p : P.1.Display Q.1 f) : (T.run P).1.Display (U.run Q).1 g :=
  (h.strict P Q p.mapBounded p.strict).display h.target
    (by simpa using h.charge P Q (z := 1) (by simpa using p.charge))

end Respects
end Lift

namespace Product

variable {E : TriCat.{0}} {P : Com C} {Q : Price E} {R : Com C'}
  {T : Lift C D} {U : Lift C' D'}

/-- Transport product compatibility along operators on the left. -/
lemma lift_left {F : C ⥤ E ⥤ C'} {G : D ⥤ E ⥤ D'} (p : P.1.Product Q R.1 F)
    (h : ∀ Y, T.Respects U (F.flip.obj Y) (G.flip.obj Y))
    (e : ∀ X, TriCat.Exact (G.obj X)) :
    (T.run P).1.Product Q (U.run R).1 G where
  left Y := (h Y).target
  right := e
  charge X Y := by
    rw [mul_comm]
    exact (h Y).charge P R (fun _ => (p.charge ..).trans (mul_comm ..)) X
  ge a b X Y x y r lr := by
    obtain ⟨s, l, l'⟩ := exists_between (show r-b < a by linarith)
    have z : P.1.SendsHigh R.1 (F.flip.obj Y) (s-r) :=
      fun _ _ v => p.ge (P.1.high_ge v) y (by linarith)
    simpa using (h Y).high P R (p.mapBounded Y) z (x l')
  low a b X Y x y := (h Y).low P R (p.mapBounded Y) (fun _ _ v => p.low v y) x

lemma lift_right {F : E ⥤ C ⥤ C'} {G : E ⥤ D ⥤ D'} (p : Q.Product P.1 R.1 F)
    (h : ∀ X, T.Respects U (F.obj X) (G.obj X))
    (e : ∀ Y, TriCat.Exact (G.flip.obj Y)) :
    Q.Product (T.run P).1 (U.run R).1 G :=
  (p.flip.lift_left (G := G.flip) h e).flip

end Product
end OAI.NumberTheory.Langlands.Price
