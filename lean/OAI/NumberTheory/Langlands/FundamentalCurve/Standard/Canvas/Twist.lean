module

public import OAI.NumberTheory.Langlands.OpenSubgroup

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.LeafPull

/-!
# Sign lines and twisting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open CategoryTheory Sites Forms Via

variable {k : Type} [Field k]
variable {ι ν μ : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]

namespace Canvas

open Songbook Shape Filter Topology
variable {C : Canvas k} {i j l : Timed}
  {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]


variable {A A' : OpenSubgroup C.K} {p : C.G.Z → H →L[ℂ] H}

variable {a : C.Here A i}
open Matrix

abbrev Zed (A : OpenSubgroup C.K) := TimeGroup A
def zmap (_a : C.Here A i) : Zed A →* C.over A i.obj × Disc Time where
  toFun x := (C.on A i.obj x.2,Disc.of x.1)
  map_one' := Prod.ext (map_one _) (map_one _)
  map_mul' _ _ := Prod.ext (map_mul ..) (map_mul ..)

def pulse (V : TimedVerse a ι) : Zed A →* FrameGL ι :=
  (V.fiber (a.isStab.withTime _)).toMonoidHom.comp (zmap a)

def pitchLine (E : TimedVerse a Unit) : Zed A →* ℂ where
  toFun z := (pulse E z).val () ()
  map_one' := by simp
  map_mul' _ _ := by simp [Matrix.mul_apply]

/-- Sign line: its square as linearized bundle is trivial, its underlying
character is prescribed. Both via classification on the pointed cover. -/
structure SignLine (E : TimedVerse a Unit) (χ : A → ℂ) : Prop where
  sq z : pitchLine E z ^ 2 = 1
  res x : pitchLine E (1,x) = χ x
theorem SignLine.pitch {E : TimedVerse a Unit} {χ} (h : SignLine E χ)
    (z : Zed A) : pitchLine E z = χ z.2 := by
  let u : Zed A := (Multiplicative.ofAdd (z.1.toAdd / 2),1)
  have : u ^ 2 * (1,z.2) = z := by
    ext
    all_goals simp [u, pow_two]
  exact (congrArg (pitchLine E) this.symm).trans (by rw [map_mul,map_pow,h.sq,one_mul,h.res])

def scaleLine (a : FrameGL Unit) (m : FrameGL ι) : FrameGL ι where
  val := a.val () () • m.val
  inv := a⁻¹.val () () • m⁻¹.val
  val_inv := by
    rw [smul_mul_assoc,mul_smul_comm,smul_smul]
    have : a.val () () * a⁻¹.val () () = (a * a⁻¹).val () () := by simp only [Units.val_mul,mul_apply]; simp
    rw [this]
    simp
  inv_val := by
    rw [smul_mul_assoc,mul_smul_comm,smul_smul]
    have : a⁻¹.val () () * a.val () () = (a⁻¹ * a).val () () := by simp only [Units.val_mul,mul_apply]; simp
    rw [this]
    simp
theorem continuous_scaleLine {X : Type} [TopologicalSpace X] {e : X → FrameGL Unit}
    {m : X → FrameGL ι} (he : Continuous e) (hm : Continuous m) :
    Continuous (fun x => scaleLine (e x) (m x)) :=
  Units.continuous_iff.mpr ⟨((Units.continuous_val.comp he).matrix_elem () ()).smul
    (Units.continuous_val.comp hm), ((Units.continuous_val.comp he.inv).matrix_elem () ()).smul
      (Units.continuous_val.comp hm.inv)⟩

def twisted (V : TimedVerse a ι) (E : TimedVerse a Unit) : TimedVerse a ι where
  mat := ⟨fun g s => scaleLine (E.mat g s) (V.mat g s),
    continuous_pi fun s => continuous_scaleLine
      ((continuous_apply s).comp E.mat.continuous) ((continuous_apply s).comp V.mat.continuous)⟩
  mat_one s := by
    simp
    exact Units.ext (by simp [scaleLine])
  mat_mul g h s := by
    simp
    exact Units.ext (by simp only [scaleLine, Units.val_mul, Matrix.mul_apply]; simp; rw [smul_smul,mul_comm])

theorem twisted_pulse (V : TimedVerse a ι) (E : TimedVerse a Unit) z :
    (pulse (twisted V E) z).val = pitchLine E z • (pulse V z).val := rfl
variable {a₂ : C.Here A j} (d : ok i.obj j.obj)
include d
/-- Untimed comparison pull on linearized coefficients. -/
def earlier (V : TimedVerse a₂ ι) (d : ok i.obj j.obj) (a : C.Here A i) : TimedVerse a ι :=
  (V.pull ((C.send d).prodMap (.id _))).reindex
    (f := id) (fun g x => by change a.sheets g.1 x = _; rw [← a.sheets_pull d a₂]; rfl)

theorem earlier_pulse (V : TimedVerse a₂ ι) z :
    pulse (earlier V d a) z = pulse V z := by
  change V.mat (C.send d (C.pi i.obj z.2), _) _ = _
  rw [C.send_pi]
  rfl

omit d
theorem pulse_compact (V : TimedVerse a ι) x :
    pulse V (1,x) = verseRep V.noTime (C.on A i.obj x) := rfl

theorem pulse_time (V : TimedVerse a ι) t :
    pulse V (t,1) = beat V (Disc.of t) := by
  change V.mat (C.pi i.obj 1, _) _ = _
  rw [map_one]; rfl

theorem pulse_continuous_iff (V : TimedVerse a ι) {S : Cof} (hi : i.obj = right S) :
    Continuous (pulse V) ↔ Continuous (fun t => beat V (Disc.of t)) := by
  constructor
  · exact fun c => (c.comp (continuous_id.prodMk continuous_const)).congr (pulse_time V)
  · intro c
    have : Continuous (C.on A i.obj) := by rw [hi]; exact (C.on_right_quotient ..).continuous
    refine (((verseRep V.noTime).continuous.comp (this.comp continuous_snd)).mul
      (c.comp continuous_fst)).congr (fun z => ?_)
    change pulse V (1,z.2) * beat V _ = _
    rw [← pulse_time, ← map_mul]
    simp

theorem zmap_surjective (a : C.Here A i) : Function.Surjective (zmap a) := by
  rintro ⟨g,t⟩
  obtain ⟨x,rfl⟩ := C.on_surjective A i.obj g
  obtain ⟨t,rfl⟩ := Disc.of.surjective t
  exact ⟨(t,x), rfl⟩


theorem pulse_has_iff (a : C.Here A i) (φ : Zed A →* FrameGL ι) :
    (∃ V : TimedVerse a ι, pulse V = φ) ↔
      C.Appears (φ.comp (MonoidHom.inr _ _)) i.obj := by
  constructor
  · rintro ⟨V,rfl⟩
    exact ⟨verseRep V.noTime, fun _ => rfl⟩
  · rintro ⟨g,h⟩
    let u (t : Disc Time) := φ (Disc.of.symm t, 1)
    let f (z : C.over A i.obj × Disc Time) := g z.1 * u z.2
    have e z : f (zmap a z) = φ z := by
      change g (C.on A i.obj z.2) * φ (z.1,1) = _
      rw [h]
      change φ (1,z.2) * φ _ = _
      rw [← map_mul]; simp
    let ρ : FrameRep _ ι :=
      { toFun := f
        map_one' := by rw [← map_one (zmap a),e,map_one]
        map_mul' := fun x y => by
          obtain ⟨x,rfl⟩ := zmap_surjective a x
          obtain ⟨y,rfl⟩ := zmap_surjective a y
          rw [← map_mul,e,e,e,map_mul]
        continuous_toFun := (g.continuous.comp continuous_fst).mul
          ((continuous_of_discreteTopology : Continuous u).comp continuous_snd) }
    let s := (a.transitive.withTime (Disc Time)).cross (↑(1 : C.K))
    refine ⟨s.spread (a.isStab.withTime _) ρ, ?_⟩
    rw [pulse,s.fiber_spread]
    exact MonoidHom.ext e

end Canvas
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
