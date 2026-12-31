module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Reach
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.Window

/-!
# Null valuation

Core of att:null. An approximation over zero has price proportional to
its tolerance, uniformly on fixed support and envelope. Proof: replace
lift by a cheap one. Remaining principal then has small transverse readings;
apply window lemma.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P]
variable {L : Orders D P} {X : D.Test} {F : Panel K b X.base.unop} {m : Metering K}
variable {s s' : L.S} {x y : K.TRaw b} {t t' : K.T n} {p p' e e' ρ σ : P} {ε ε' : ℝ}
variable {E E' : Trop k (L.O s X)}
variable {d : Deco X.base.unop} (r : Reach L X d)
open PrimeSpectrum

variable (L X F) in
/-- Clearance and window hypothesis on a support. -/
def Shield (d : Deco X.base.unop) (s : L.S) (ρ : P) : Prop :=
  ∃ g, F.Window d g ∧ ∃ hg : basicOpen g ≤ (L.patch s).on X,
    ∀ {ε : ℝ}, 0 < ε → ∀ {x}, L.Bound s (-(ε • ρ)) X x →
      Panel.Clears g ε (Reg.resO hg x)

namespace Shield
variable [NeZero n] (v : m.Valid)
include v

lemma unit (h : Shield L X F d s ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ}, 0 < ε → ∀ {u : (L.O s X)ˣ},
      L.Bound s (-(ε • ρ)) X u →
      F.Slim m _ ε (Trop.prin k u) →
      F.Cheap d (r.eval s (Trop.prin k u)) (C * ε) := by
  obtain ⟨g,w,hg,hc⟩ := h
  obtain ⟨C,hC,b⟩ := w.cheap v
  refine ⟨C,hC,?_⟩
  intro ε hε u hu hus
  have hs := hus.res v hg
  rw [Trop.map_prin] at hs
  have a := b hε (u := unitsMap (Reg.resO hg) u) (hc hε hu) hs
  have he : Trop.prin k (unitsMap (Reg.resO hg) u) =
      Trop.map (Reg.resO hg).hom (Trop.prin k u) := (Trop.map_prin ..).symm
  rw [he, ← trop_comp, Reg.resO_evalO] at a
  exact a

lemma trace (h : Shield L X F d s ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ}, 0 < ε → ∀ {E},
      L.Trace s X 0 (ε • ρ) E →
      F.Slim m _ ε E →
      F.Cheap d (r.eval s E) (C * ε) := by
  obtain ⟨C,hC,b⟩ := h.unit r v
  refine ⟨C,hC,?_⟩
  intro ε hε E ht hs
  obtain ⟨N,hN,u,hu,e⟩ := ht
  have a := hu.pos
  rw [zero_sub, smul_neg, smul_smul] at a
  have hs' := hs.smul (N : ℚ)
  rw [Rat.cast_natCast, abs_of_nonneg (by positivity), Nat.cast_smul_eq_nsmul, e] at hs'
  have hb := (b (by positivity) a hs').smul_nonneg (q := (N : ℚ)⁻¹) (by positivity)
  rw [← e, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul, Rat.cast_inv, Rat.cast_natCast,
    show (N : ℝ)⁻¹ * (C * (N * ε)) = C * ε by field_simp] at hb
  exact hb

end Shield

omit [Points k] in
lemma cheap_trace (v : K.Valid) (h : L.Trace s X p e E) :
    ∃ t, F.Cheap d (r.eval s E) t := by
  obtain ⟨N,hN,u,_,eqn⟩ := h
  obtain ⟨t,ht⟩ := Panel.cheap_prin_some (F := F) (d := d) v (unitsMap (r.map s) u)
  have he : Trop.prin k (unitsMap (r.map s) u) = r.eval s (Trop.prin k u) :=
    (Trop.map_prin ..).symm
  have hb := ht.smul ((N : ℚ)⁻¹)
  rw [he, ← eqn, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul] at hb
  exact ⟨_,hb⟩

variable [NeZero n] [Points.HeightAPI k] [Points.AccessAPI k]
  [Lattice P] [L.Law]

theorem Writes.cheap (h : Writes L X F s x p e E) (f : K.Fresh b) (v : m.Valid) :
    ∃ t, F.Cheap d (r.eval s E) t := by
  obtain ⟨d₀,hd,hp⟩ := F.ordinary_tensor d f v x (lt_add_one _)
  obtain ⟨t,ht⟩ := cheap_trace (F := F) r v.toValid (h.trace f.flat hd)
  rw [map_sub, r.eval_inc] at ht
  have a := hp.cheap.sub ht
  unfold Panel.term at a
  rw [sub_sub_cancel] at a
  exact ⟨_,a⟩

variable [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]

theorem Shield.null (h : Shield L X F d s ρ) (f : K.Fresh b) (v : m.Valid)
    (hρ : 0 ≤ ρ) (hf : L.Fits s ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ}, 0 < ε → ∀ {E},
      Approx L X F m s 0 0 (ε • ρ) ε E →
      F.Cheap d (r.eval s E) (C * ε) := by
  obtain ⟨C,hC,b⟩ := h.trace r v
  refine ⟨2+3*C, by positivity, ?_⟩
  intro ε hε E he
  obtain ⟨x,c,w⟩ := he.writes
  unfold Close at c
  rw [map_zero, dist_zero_right] at c
  obtain ⟨d₀,hd,hp⟩ := F.ordinary_tensor d f v x (t := 2*ε) (by linarith)
  have hsl : F.Slim m _ (2*ε) (Trop.map (incCut L X F s).hom d₀) :=
    .of_chart v hp.perp
  have ht := b (by positivity) ((w.trace f.flat hd).mono (hf.smul (2*ε+ε))
    (smul_le_smul_of_nonneg_right (by linarith) hρ)) (hsl.sub he.slim)
  rw [map_sub, r.eval_inc] at ht
  have a := hp.cheap.sub ht
  unfold Panel.term at a
  rw [sub_sub_cancel] at a
  exact a.mono (by apply le_of_eq; ring)

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
