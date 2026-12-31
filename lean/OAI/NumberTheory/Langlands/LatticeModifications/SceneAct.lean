module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Depths
public import OAI.NumberTheory.Langlands.LatticeModifications.Strings

/-! Rational change of frame for classical Scene. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tags


variable {n : ℕ} {E : Type} {P : Profile n E}
  {A R : Type} [CommRing A] [CommRing R] [Algebra A R] {D : Tags P A R}

def Framed.transport (g : Gauge n E R) (h : D.F g = g) (x : D.Framed) : D.Framed where
  data := x.data
  close := g * x.close
  lang := by rw [map_mul,h,mul_assoc,← x.lang]

lemma Framed.transport_latFrame (g : Gauge n E R) (h : D.F g = g) (x : D.Framed) (j) :
    (x.transport g h).latFrame j = g * x.latFrame j := by
  simp [latFrame,transport,h,mul_assoc]

lemma Framed.transport_string (g : Gauge n E R) (h : D.F g = g) (x : D.Framed) :
    (x.transport g h).string = x.string.shift g h := by
  refine String.ext ?_ rfl
  funext i
  change Coset.mk _ ((x.transport g h).latFrame i) = g • _
  rw [transport_latFrame]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Tags


namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

namespace Scene
variable {C : Scene S F}

instance : MulAction R.JAll C.Strings := C.stringAction

lemma smul_lat (g : R.JAll) (x : C.Strings) (i j) :
    ((g • x) i).lat j = F.gauge (g i) • (x i).lat j := rfl

lemma smul_aux (g : R.JAll) (x : C.Strings) (i) :
    ((g • x) i).aux = (x i).aux := rfl

instance : SMul R.JAll C.Framed where
  smul g x i := (x i).transport (F.gauge (g i)) (F.gauge_fixed _)

lemma smul_data (g : R.JAll) (x : C.Framed) (i) :
    ((g • x) i).data = (x i).data := rfl

lemma smul_close (g : R.JAll) (x : C.Framed) (i) :
    ((g • x) i).close = F.gauge (g i) * (x i).close := rfl

instance : MulAction R.JAll C.Framed where
  one_smul x := by
    funext i
    refine Tags.Framed.ext (smul_data _ _ _) ?_
    rw [smul_close,Pi.one_apply,map_one,one_mul]
  mul_smul g h x := by
    funext i
    refine Tags.Framed.ext (by rw [smul_data,smul_data,smul_data]) ?_
    rw [smul_close,smul_close,smul_close,Pi.mul_apply,map_mul,mul_assoc]


lemma Framed.strings_smul (g : R.JAll) (x : C.Framed) :
    (g • x).strings = g • x.strings :=
  funext fun _ => Tags.Framed.transport_string ..

variable {x y : C.Strings} {d : S.Depths}

lemma Near.smul (h : C.Near d x y) (g : R.JAll) :
    C.Near d (g • x) (g • y) := by
  intro i
  refine ⟨fun j => ?_,(h i).aux⟩
  rw [smul_lat,smul_lat]
  exact ((h i).lat j).smul (.refl ..)

lemma near_smul_iff (g : R.JAll) :
    C.Near d (g • x) (g • y) ↔ C.Near d x y :=
  ⟨fun h => by simpa only [inv_smul_smul] using h.smul g⁻¹, fun h => h.smul g⟩

end Scene
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
