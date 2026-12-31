module

public import OAI.NumberTheory.Langlands.Mixable
public import OAI.NumberTheory.Langlands.ED.Framed.FlatProductLaw.Flat
public import OAI.NumberTheory.Langlands.ED.Scalar.GenericDefs
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
import OAI.NumberTheory.Langlands.ED.Gauge.Box
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.JointMany
import OAI.NumberTheory.Langlands.ED.PencilBasic

/-! # Product readings -/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine

open CategoryTheory.Langlands

open ED ArithmeticIntersections
open scoped Ac

variable {R : Arith}

/-- Finite-distance relation is compatible with tensor and reframe. -/
@[expose] public def TensorFinite (R : Arith) : Prop :=
  ∀ {P Q T : R.G} (i : IsoA (P ⊗ₒ Q) T)
    {L L' : Arith.Form P} {M M' : Arith.Form Q},
    edist L L' < ⊤ → edist M M' < ⊤ →
      edist ((L.tensor M).reframe i) ((L'.tensor M').reframe i) < ⊤

variable [Division]

/-- Requirements on arithmetic families for reading product frames. -/
public structure CrossLaw (s : Scalar R) : Prop where
  box {d d'} [Fintype d] [Fintype d'] {D : Diagram d R.B} {D' : Diagram d' R.B} :
    s.Horizontal D → s.Horizontal D' →
    s.Horizontal (cross s.target D D') ∧
      IsBox s.target (tensorBi R.B) Set.univ Set.univ D D' (cross s.target D D')
  effective : s.generic.Effective
  preserves : s.target.Preserves s.generic R.gen

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable {W : Wires A k} [W.Laws] [Algebra K0 k]
variable {e : W.Engine R} {s : Scalar R}

public theorem mixable [Division.Laws] [PencilExtension.{0}] [Framed.FlatProductLaw]
    (hf : TensorFinite R) (hc : CrossLaw s)
    (hr : ∀ X, 0 < W.size X → (W.meter X).Regular)
    (he : e.Valid) (ht : e.Tensorial) (ho : e.Over s) : e.Mixable s := by
  intro d d' _ _ D D' X Y B B' p p' ρ σ h₁ h₂
  let Z := X ⊗ₒ Y
  have hz : 0 < W.size Z := (W.size_tensor X Y).symm ▸ mul_pos h₁.pos h₂.pos
  let : (W.meter (X ⊗ₒ Y)).Regular := hr _ hz
  obtain ⟨S,f,f',τ,hm,hτ,hf₁,hf₂⟩ := W.joint_many h₁.rat h₂.rat
  obtain ⟨z,hsp⟩ := Framed.FlatProductLaw.exists_splits hm (p.map f.hom) (p'.map f'.hom)
  obtain ⟨hhor,hbox⟩ := hc.box h₁.horizontal h₂.horizontal
  refine ⟨S,f,f',τ,z,hf₁,hf₂,hsp,hhor,hτ,hz,?_⟩
  obtain ⟨r⟩ := hbox.splits
  obtain ⟨i,hi,hn⟩ := ht X Y
  let l : S →+* Mor (e.gen Z) (e.gen Z) :=
    (e.gen.endHom Z).comp (KEnd.hom.toRingHom.comp τ.toRingHom)
  have hs a : l (algebraMap k S (algebraMap K0 k a)) = s.generic.scalar a (e.gen Z) := by
    change e.gen.map (KEnd.hom (τ _)) = _
    rw [τ.commutes, KEnd.hom_algebraMap, he.scalar, ho]
    rfl
  obtain ⟨g,hg,hg₁⟩ := h₁.presents
  obtain ⟨g',hg',hg₂⟩ := h₂.presents
  obtain ⟨g'',hg₃,h₀⟩ := g.extend_box (Z := e.bundle Z) g' r i hc.effective
    (hhor.pencil.post hc.effective hc.preserves) z l hs (by
      intro U U' V V' a b
      rw [hg₁ a, hg₂ b, hsp a b, Framed.eval_map, Framed.eval_map]
      change _ = i.hom ≫ₐ e.gen.map (KEnd.hom (τ _))
      rw [map_mul τ]
      change _ = i.hom ≫ₐ e.gen.map (KEnd.hom (τ (f _) * τ (f' _)))
      rw [hf₁,hf₂,KEnd.hom_left_mul_right]
      exact hn ..)
  refine ⟨g'', ?_, hg₃⟩
  have hh := hf i hg hg'
  erw [Arith.Form.form_rep, Arith.Form.form_rep, hi] at hh
  rw [Gauge.Based, Gauge.lat, ← Width.sum_zero_zero, h₀, Gauge.box_lat]
  erw [Arith.Form.form_rep]
  exact hh

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine
