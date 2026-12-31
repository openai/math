module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

/-!
# Changes of marking for strings

We give actions explicitly, including the action of one element of the
local rational change group on one string over a specified field of
definition. Strings move on the left.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {n : ℕ} {E : Type} {P : Profile n E}
  {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  {D : Tags P A R}

def Tags.String.shift (x : D.String) (g : Gauge n E R) (h : D.F g = g) : D.String where
  lat i := g • x.lat i
  aux := x.aux
  start := by rw [Tags.twist_smul,h,x.start]
  leg i := by
    obtain ⟨k,h₁,h₂⟩ := x.leg i
    rw [← h₁, ← h₂]
    exact ⟨g*k,rfl,by rw [mul_assoc]; rfl⟩
  auxMod := x.auxMod

namespace Wall.FieldOver

open _root_.OAI.NumberTheory.Langlands.Witt

variable {G : Ground} (F : FieldOver G)

/-- Embedding of the rational changing group in scene coordinates. -/
def gauge : G.J →* Gauge G.n G.E F.Frame :=
  (Gauge.map Witt.Frame.of).comp
    (J.gauge.comp (J.map (algebraMap G.k (unitBall F.K))))

lemma gauge_fixed (j : G.J) :
    Gauge.shiftMap G.σ Witt.Frame.frob.toRingHom (F.gauge j) = F.gauge j := by
  let y := J.map (algebraMap G.k (unitBall F.K)) j
  ext e i k
  rw [Gauge.shiftMap_apply]
  change Witt.Frame.frob (Witt.Frame.of _) = Witt.Frame.of _
  have h := J.fixed_entry y (G.σ.symm e) i k
  rw [Equiv.apply_symm_apply] at h
  rw [Witt.Frame.frob_of]
  exact congrArg _ h

variable {Q : Profile G.n G.E} (z : Q.Panel → Tag G.p F.K)

/-- Action in a single slot. -/
def shift (j : G.J) (x : (Tags.ofTag Q G.σ z).String) :=
  x.shift (F.gauge j) (F.gauge_fixed j)

@[simp] lemma shift_lat (j x i) : (F.shift z j x).lat i = F.gauge j • x.lat i := rfl

@[simp] lemma shift_aux (j x i) : (F.shift z j x).aux i = x.aux i := rfl

@[simp] lemma shift_one (x) : F.shift z 1 x = x := by
  exact Tags.String.ext (by funext; simp) rfl

lemma shift_mul (j j' x) : F.shift z (j*j') x = F.shift z j (F.shift z j' x) := by
  exact Tags.String.ext (by funext; simp [mul_smul]) rfl

end Wall.FieldOver

namespace Wall.Scene

variable {R₀ : Roster} {S : Shape R₀} {F : FieldOver R₀.toGround} (C : Scene S F)

def shift (j : R₀.JAll) (x : C.Strings) : C.Strings :=
  fun i ↦ F.shift _ (j i) (x i)

@[simp] lemma shift_one (x) : C.shift 1 x = x := by
  funext i; apply FieldOver.shift_one

lemma shift_mul (j j' x) : C.shift (j*j') x = C.shift j (C.shift j' x) := by
  funext i; apply FieldOver.shift_mul

@[instance_reducible]
def stringAction : MulAction R₀.JAll C.Strings where
  smul := C.shift
  one_smul := C.shift_one
  mul_smul := C.shift_mul

end Wall.Scene

end OAI.NumberTheory.Langlands.LatticeModifications
