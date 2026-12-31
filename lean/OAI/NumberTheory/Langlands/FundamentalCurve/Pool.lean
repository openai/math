module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MeterSub
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.StableWire
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Pencil
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-! # Pool meters -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Shadow

variable {G : Ground} {A : Arena G} {k : Type} [Field k]

public theorem Scores.regular_meter {U : Type} {P : Pool U} {d : Model k P}
    (s : Scores A d.R) [s.Play d] [Uncountable k] [d.Pencils] :
    (s.meter k).Regular where
  uncountable := inferInstance
  rat_mul := s.mul.rat
  rat_inv x := (s.unit x).rat
  height_nonneg := s.height_nonneg
  height_mul := s.mul.height
  height_inv x := (s.unit x).height
  primitive {B} _ _ f _ n u hu := by
    have hc : ∀ i j, Commute (f (u i)) (f (u j)) :=
      fun i j => (Commute.all _ _).map f
    have hl : LeftCover (fun i => f (u i)) := by
      have h : (1:B) ∈ Ideal.span (Set.range u) := by rw [hu]; trivial
      obtain ⟨g,hg⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
      exact ⟨_, by simpa only [map_sum,map_mul,map_one] using congrArg f hg⟩
    simpa only [map_sum,map_mul,AlgHom.commutes,Algebra.smul_def,map_pow] using
      Model.cocountable _ hc hl

open Cardinal in
public theorem Shadow.Pool.wire_onto {U : Type} (P : Pool U) :
    Function.Surjective P.wire := by
  intro u
  have h : 0 < #{i | P.wire i = u} := by rw [P.fiber]; exact zero_le.trans_lt P.large
  obtain ⟨i, hi⟩ := (mk_ne_zero_iff.mp h.ne').some
  exact ⟨i,hi⟩

namespace Wires.Frame

variable {W : Wires A k} {P : Pool W.Live} {d : Model k P}
  {F : W.Frame d} {s : Scores A d.R}

variable [KAction W.scalar]

public theorem Sound.injective_place (h : F.Sound) (w : P.Word) :
    Function.Injective (h.place w) :=
  (h.inj w).comp KEnd.hom.injective

public theorem Sound.place_mem (h : F.Sound) (w : P.Word) (x) :
    (h.place w) x ∈ d.onWord w.rows :=
  h.mem _ _

public theorem Sound.exists_place (h : F.Sound) (w : P.Word) {x} (hx : x ∈ d.onWord w.rows) :
    ∃ y, h.place w y = x := by
  obtain ⟨z,rfl⟩ := h.exists_put w hx
  exact ⟨KEnd.hom.symm z, by rw [Sound.place_apply,RingEquiv.apply_symm_apply]⟩

variable [s.Play d]

public theorem Good.place_embeds (h : F.Good s) (w : P.Word) :
    (W.meter w.obj).Embeds (s.meter k) (h.toSound.place w) where
  unit {x} hx := by
    obtain ⟨i,hi⟩ := hx
    have him : (i : d.R) ∈ d.onWord w.rows := by rw [hi]; exact h.toSound.place_mem _ _
    obtain ⟨y,hy⟩ := h.toSound.exists_place w (s.inv_mem him)
    exact ⟨⟨x,y,
      h.toSound.injective_place w (by rw [map_mul,← hi,hy,map_one,Units.mul_inv]),
      h.toSound.injective_place w (by rw [map_mul,← hi,hy,map_one,Units.inv_mul])⟩, rfl⟩
  rat := (h.pres w).rat_iff
  height {x} hx := by
    rw [meter_height, div_eq_mul_inv]
    exact (h.pres w).height hx

public theorem Good.regular_wire (h : F.Good s) [(s.meter k).Regular]
    {X : W.C} (hX : 0 < W.size X) : (W.meter X).Regular := by
  obtain ⟨i, hi⟩ := P.wire_onto ⟨X,hX⟩
  exact (h.place_embeds (P.single _ _ hi)).regular

end Wires.Frame
end OAI.NumberTheory.Langlands.FundamentalCurve
