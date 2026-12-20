module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Kit
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Onto

/-!
# Interval charts
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower
namespace WC

variable {V : Type} {wt : V → ℝ}

namespace Kit
variable {K : Kit wt} {F G : K.Face}


variable (K) in
/-- The frame for a chart: in one generator we choose a numerator `num` and realize
the desired objects by cold and hot projections out of `num`. -/
structure Frame (obj : K.C.Obj) (loc : ∀ v, Tower (K.motion v))
    (base : ∀ v, (loc v).Lat) where
  big : K.Face
  label : K.Label big
  num : big.obj.Cut
  p : num.sub ⟶ₒ obj
  q v : (big.red v num).sub ⟶ₜ loc v
  surj : Function.Surjective p
  onto v : (q v).Onto ((big.red v num).subLat (big.base v)) (base v)

variable {obj : K.C.Obj} {loc : ∀ v, Tower (K.motion v)} {base : ∀ v, (loc v).Lat}

namespace Frame
variable (A : K.Frame obj loc base)

/-- Pullback cut in the big object. -/
def pre (X : obj.Cut) : A.big.obj.Cut := A.num.incl.map (A.p.comap X)

theorem mem_pre (X) (x : A.num.sub) : x.1 ∈ A.pre X ↔ A.p x ∈ X := by
  rw [pre, Obj.Hom.mem_map]
  exact ⟨fun ⟨y,hy,e⟩ => (Subtype.ext e : y=x) ▸ hy,fun h => ⟨x,h,rfl⟩⟩

@[simp] theorem pre_top : A.pre ⊤ = A.num := by simp [pre]

theorem pre_mono : Monotone A.pre := A.num.incl.map_mono.comp A.p.comap_mono

theorem pre_le (X) : A.pre X ≤ A.num :=
  (A.pre_mono le_top).trans_eq A.pre_top

/-- Conditions to build a chart. Both ends must have real degree;
hot kernel must match the denominator. -/
structure Valid : Prop where
  upper : K.d A.label A.num ≠ ⊥
  lower : K.d A.label (A.pre ⊥) ≠ ⊥
  kernel (v x) : A.q v x = 0 ↔ x.1 ∈ A.big.red v (A.pre ⊥)

end Frame

variable (K) in
/-- Interval label at the given face. -/
structure Chart (F : K.Face) extends frame : K.Frame F.obj F.loc F.base where
  valid : frame.Valid
  match_red (v X x) : frame.q v x ∈ F.red v X ↔ x.1 ∈ frame.big.red v (frame.pre X)

namespace Frame

variable {A : K.Frame obj loc base}

abbrev inside (A : K.Frame obj loc base) (v) (X) :=
  (A.big.red v A.num).subSub (A.big.red v (A.pre X)) (A.big.red_mono v (A.pre_le X))

def Valid.red (h : A.Valid) (v) (X : obj.Cut) : (loc v).Sub :=
  (A.onto v).subImage (U := A.inside v X) fun x e =>
    A.big.red_mono v (A.pre_mono bot_le) ((h.kernel v x).mp e)

theorem Valid.mem_red (h : A.Valid) (v X x) :
    A.q v x ∈ h.red v X ↔ x.1 ∈ A.big.red v (A.pre X) :=
  (A.onto v).mem_subImage _ x

@[implicit_reducible]
def Valid.ink (h : A.Valid) : Ink K.Chart obj loc base where
  red := h.red
  mono v X Y le y := by
    obtain ⟨x,rfl⟩ := (A.onto v).surjective y
    rw [h.mem_red,h.mem_red]
    exact fun hx => A.big.red_mono v (A.pre_mono le) hx
  label := ⟨A,h,h.mem_red⟩

end Frame

namespace Chart
variable (A : K.Chart F)

include A

theorem red_top (v) : F.red v ⊤ = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := (A.onto v).surjective y
  rw [A.match_red,Frame.pre_top]
  exact x.2

theorem red_bot (v) : F.red v ⊥ = ⊥ := by
  apply bot_unique
  intro y hy
  obtain ⟨x,rfl⟩ := (A.onto v).surjective y
  exact (A.valid.kernel ..).mpr ((A.match_red ..).mp hy)

def offset : ℝ := (K.d A.label (A.pre ⊥)).unbot A.valid.lower

theorem coe_offset : (↑A.offset : WithBot ℝ) = K.d A.label (A.pre ⊥) :=
  WithBot.coe_unbot ..

def d (X : F.obj.Cut) : WithBot ℝ :=
  K.d A.label (A.pre X) + ↑(-A.offset)

theorem d_add (X) : A.d X + K.d A.label (A.pre ⊥) = K.d A.label (A.pre X) := by
  rw [d, ← A.coe_offset, add_assoc, ← WithBot.coe_add]
  simp

theorem good_iff (X) : A.d X ≠ ⊥ ↔ K.d A.label (A.pre X) ≠ ⊥ := by simp [d]

theorem d_bot : A.d ⊥ = 0 := by
  apply (WithBot.add_right_inj A.valid.lower).mp
  rw [d_add, zero_add]

theorem good_top : A.d ⊤ ≠ ⊥ := (A.good_iff _).mpr (by simpa using A.valid.upper)

theorem bdd [K.Law] : ∃ r : ℝ, ∀ X, A.d X ≤ ↑r := by
  obtain ⟨b,hb⟩ := Law.bdd A.label
  exact ⟨b + -A.offset, fun X => by rw [WithBot.coe_add]; exact add_le_add (hb _) le_rfl⟩

theorem usc [K.Law] (r : ℝ) : IsClosed {X | ↑r ≤ A.d X} := by
  have c : Continuous A.pre := A.num.incl.continuous_map.comp A.p.continuous_comap
  convert (Law.usc A.label (r + A.offset)).preimage c using 1
  ext X
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [WithBot.coe_add, coe_offset, ← A.d_add X, WithBot.add_le_add_iff_right A.valid.lower]

end Chart
end Kit
end WC
end OAI.NumberTheory.ShaFiniteness
