module

public import OAI.NumberTheory.Transcendence.Geo.Gauge.Endpoints
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCDefs
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
import Mathlib.Topology.Separation.Connected
import OAI.NumberTheory.Transcendence.Geo.Smooth.Polynomial
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmAn

/-! # A two-point smooth divisor in the line
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine
open Cell Groups

local notation "s" => algebraMap ℚ ℂ
local notation "𝟙ᵣ" => RSys.unit ⊤ (Gauge s)

open Polynomial SFT Set
local notation "σ" => Sp.pt s

namespace Interval
private def poly : Polynomial ℚ := Polynomial.X * (Polynomial.X - 1)
private def I : (A1 ℚ).X.IdealSheafData := Sp.ideal (Ideal.span {poly})
private abbrev f := (A1 ℚ).closedImm I

private abbrev D := (A1 ℚ).closedSub I

private lemma sep : poly.Separable := by
  refine ⟨-4, 2*Polynomial.X - 1, ?_⟩
  simp [poly]
  ring

private lemma mem (x : (A1 ℚ).pt σ) :
    x.1.support ∈ range f.hom ↔ A1.ptEquiv σ x = 0 ∨ A1.ptEquiv σ x = 1 := by
  rw [closedImm_hom, Scheme.IdealSheafData.range_subschemeι,
    A1.ptEquiv_apply, A1.evalΓ_coord]
  change x.1.support ∈ I.support ↔ _
  rw [I, Sp.mem_support_ideal, Ideal.span_singleton_le_iff_mem, Sp.support_asIdeal_field,
    RingHom.mem_ker, poly, map_mul, map_sub, map_one, mul_eq_zero, sub_eq_zero]

private lemma endpoint (r : ℚ) (hr : r = 0 ∨ r = 1) :
    ∃ p : base (Sp ℚ) ⟶ D, A1.ptEquiv σ (f.pt (p.pt (basePt σ))) = r := by
  have : AlgebraicGeometry.IsReduced (base (Sp ℚ)).X :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Sp ℚ))
  let x := basePt σ
  have val : A1.ptEquiv σ ((A1.sectionOf r).pt x) = r := by simp
  obtain ⟨p,hp⟩ := exists_lift_of_reduced (A1.sectionOf r) f (by
    rintro _ ⟨y,rfl⟩
    obtain rfl : y = x.1.support := Subsingleton.elim (α := Sp ℚ) _ _
    exact (mem ((A1.sectionOf r).pt x)).mpr (by rw [val]; exact_mod_cast hr))
  exact ⟨p, by rw [← pt_comp,hp]; exact val⟩

end Interval
open _root_.OAI.NumberTheory.Transcendence.TopAffine.Interval

lemma exists_endpoints [HBFinite] [PathConnectedSpace ((A1 ℚ).pt σ)] :
    ∃ I : (A1 ℚ).X.IdealSheafData, (A1 ℚ).π.SNC (fun _ : Unit => I) ∧
      ∀ {n : Type} [DecidableEq n] [Fintype n]
        (b : (Cell.pair ((A1 ℚ).closedImm I)).BBasis s 1 n),
        (𝟙ᵣ).Subquotient ((Cell.pair ((A1 ℚ).closedImm I)).gsys s 1 b) := by
  refine ⟨I,Sp.snc_polynomial poly sep,?_⟩
  intro n _ _ b
  obtain ⟨p,hp⟩ := endpoint 0 (.inl rfl)
  obtain ⟨q,hq⟩ := endpoint 1 (.inr rfl)
  refine unit_subquotient_pair s f p q ?_ (PathConnectedSpace.joined ..) b
  rintro ⟨γ⟩
  let g := A1.ptEquiv σ ∘ f.pt ∘ γ
  have hg : Continuous g :=
    (A1.anHomeomorph σ).continuous.comp ((f.an σ).continuous.comp γ.continuous)
  apply (isPreconnected_range hg).infinite_of_nontrivial
    ⟨_,mem_range_self 0,_,mem_range_self 1,by simp [g,hp,hq]⟩
  refine ((finite_singleton (1 : ℂ)).insert 0).subset ?_
  rintro _ ⟨t,rfl⟩
  exact (mem (f.pt (γ t))).mp (mem_range_self (γ t).val.support)

end OAI.NumberTheory.Transcendence.TopAffine
