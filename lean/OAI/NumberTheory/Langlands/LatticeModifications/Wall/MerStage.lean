module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading
public import OAI.NumberTheory.Langlands.LatticeModifications.ScoreInj

/-!
# A lattice evaluation relation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AlgebraicGeometry.Langlands

open _root_.OAI.NumberTheory.Langlands.Witt Filter
open scoped Witt.Bounded.SupNorm

variable {n : ℕ} {E : Type} {G : Roster} {F : FieldOver G.toGround}
  {D : CFF.FunctionField G.k} {T U : Finset D.Places}
  {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
  (Γ : CFF.Frame F.K U A) (h : T ⊆ U)

local notation "L" => Laurent G.p (D.reg T)
local notation "K" => Laurent G.p D.Generic
local notation "O" => WittVector G.p D.Generic
local notation "B" => Witt.Bounded G.p (Osc.B (F.perf A))
local notation "M" => Osc.MF (F.perf A)
local notation "P" => Osc.WB (F.perf A)
local notation "gen" => Gauge.map (Laurent.map (AlgHom.toRingHom (Subalgebra.val (D.reg T))))


namespace Staging

def At (x : Gauge n E L) (y : Gauge n E M) : Prop :=
  ∃ z : Gauge n E B, Gauge.map Witt.Bounded.toLaurent z =
    Gauge.map (Laurent.map (F.evalReg D Γ h).toRingHom) x ∧ Gauge.map MF.ofBounded z = y

lemma one : At Γ h (1 : Gauge n E L) 1 :=
  ⟨1,by rw [map_one,map_one],map_one _⟩

variable {Γ h} {x x' : Gauge n E (Laurent G.p (D.reg T))} {y y' : Gauge n E (F.perf A).MF}

lemma At.mul (hx : At Γ h x y) (hx' : At Γ h x' y') : At Γ h (x*x') (y*y') :=
  let ⟨a,ha,ea⟩ := hx
  let ⟨b,hb,eb⟩ := hx'
  ⟨a*b,by rw [map_mul,map_mul,ha,hb],by rw [map_mul,ea,eb]⟩


lemma At.lat (hx : At Γ h x y) (hx' : At Γ h x' y')
    (he : Coset.mk O (gen x) = Coset.mk O (gen x')) :
    Coset.mk P y = Coset.mk P y' := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hx'
  have hT : Coset.mk (WittVector G.p (D.reg T)) x = Coset.mk _ x' :=
    Coset.rational_map_injective (f := (D.reg T).val.toRingHom) Subtype.val_injective he
  have hev := congrArg (Coset.map _ _ (Laurent.map_of (F.evalReg D Γ h).toRingHom)) hT
  rw [Coset.map_mk,Coset.map_mk,←ha,←hb] at hev
  have e : Coset.mk P a = Coset.mk P b := by
    exact Coset.descend (g := Witt.Bounded.toLaurent) (f := WB.witt)
      (hs := fun x => (WB.of_witt x).symm) WB.toBounded_injective (fun x b he =>
      (WB.exists_toBounded x).mpr fun j hj => by
        change Laurent.of b = x.toLaurent at he
        rw [Witt.Bounded.digit,←he,Laurent.digit_of_neg _ hj]) hev
  exact congrArg (Coset.map (.id P) MF.ofBounded (by intros; rfl)) e


lemma diag (s : Step n E) :
    At Γ h (s.diag (Laurent.pu G.p (D.reg T)))
      (s.diag ((F.perf A).tag (Tag.residual G.p F.K)).merZ) := by
  let hu : IsUnit (G.p : B) := by
    simpa using Laurent.isUnit_p.map (Witt.Bounded.of (p := G.p) (R := (F.perf A).B))
  refine ⟨s.diag hu.unit, ?_, ?_⟩
  · rw [s.map_diag,s.map_diag]
    congr 1
    apply Units.ext
    change Witt.Bounded.toLaurent (G.p : B) =
      Laurent.map (F.evalReg D Γ h).toRingHom (G.p : L)
    rw [map_natCast,map_natCast]
  · rw [s.map_diag]
    have e : (F.perf A).tag (Tag.residual G.p F.K) = Tag.residual _ _ := Tag.map_residual _
    rw [e]
    congr 1
    apply Units.ext
    change MF.ofBounded ↑G.p = algebraMap P M (WB.of ↑G.p)
    rw [map_natCast,map_natCast,map_natCast]


private lemma no_pole {x : L} {y : B}
    (he : y.toLaurent = Laurent.map (F.evalReg D Γ h).toRingHom x)
    (hx : (Laurent.map (D.reg T).val.toRingHom x).NoPole D) : ‖y‖ ≤ 1 := by
  obtain ⟨r,hr,hb⟩ := exists_legsBound (F := F) (D := D) Γ T
  refine Witt.Bounded.norm_le.mpr (fun j => ?_)
  rw [Witt.Bounded.digit,he,Laurent.digit_map]
  have ha (w : D.Places) (_ : w ∈ T) : -(0 : ℝ) ≤ (D.ord w (x.digit j) : ℝ) := by
    specialize hx w j
    rw [Laurent.digit_map] at hx
    rw [neg_zero]
    exact_mod_cast hx
  simpa using F.norm_evalReg_le D Γ h hr le_rfl (fun _ _ hw => hb _ hw _) _ ha

private lemma det {a : Gauge n E B}
    (he : Gauge.map Witt.Bounded.toLaurent a =
        Gauge.map (Laurent.map (F.evalReg D Γ h).toRingHom) x) (e)
    (hx : (Gauge.matrix (gen x) e).det.NoPole D) :
    ‖(Gauge.matrix (Gauge.map MF.ofBounded a) e).det‖ ≤ 1 := by
  simp only [Gauge.matrix_map,MatFamily.map_apply,← RingHom.map_det,MF.norm_ofBounded] at *
  refine no_pole (Γ := Γ) (h := h) ?_ hx
  rw [RingHom.map_det,RingHom.map_det]
  exact congrArg (fun g => (Gauge.matrix g e).det) he


lemma At.balanced (hx : At Γ h x y) (hd : (gen x).DetNoPole D) : y.Balanced := by
  obtain ⟨a,ha,rfl⟩ := hx
  rw [Gauge.DetNoPole, ← map_inv] at hd
  rw [Gauge.Balanced, ← map_inv]
  exact ⟨fun e => det ha e (hd.1 e),fun e => det (Γ := Γ) (h := h)
    (by rw [map_inv,map_inv,ha]) e (hd.2 e)⟩

lemma At.widen {V : Finset D.Places} (k : V ⊆ T) {a}
    (ha : At Γ (k.trans h) a y) :
    ∃ x, gen x = Gauge.map (Laurent.map (D.reg V).val.toRingHom) a ∧ At Γ h x y := by
  obtain ⟨z,ez,rfl⟩ := ha
  let f : D.reg V →+* D.reg T := (Subalgebra.inclusion
    (show D.reg V ≤ D.reg T from fun _ hx w hw => hx w (fun e => hw (k e)))).toRingHom
  refine ⟨Gauge.map (Laurent.map f) a, ?_, z, ?_,rfl⟩
  · rw [← Gauge.map_comp_apply,← Laurent.map_comp]
    rfl
  · have e : (F.evalReg D Γ h).toRingHom.comp f = (F.evalReg D Γ (k.trans h)).toRingHom :=
      RingHom.ext fun x => F.evalReg_restrict D Γ h _ _ _ rfl
    rw [ez, ← Gauge.map_comp_apply, ← Laurent.map_comp, e]

end Staging
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
