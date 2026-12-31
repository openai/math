module

public import OAI.NumberTheory.Langlands.Near.Spin

/-!
# Actions across FF regions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open ArithmeticGeometry.Langlands.FF NearDisc
open scoped Analysis.Langlands.MNA

variable {p n : ℕ} [Fact p.Prime] [Theory] {I : Region} [I.IsBounded]
  {H : Type}
  {J : Region} [J.IsBounded]

/-- A norm-contracting change of period ring. -/
structure Face (p : ℕ) [Fact p.Prime]
    (I J : Region) [I.IsBounded] [J.IsBounded] where
  map : Glass p I →ₐ[ℚ_[p]] Glass p J
  le (x) : ‖map x‖ ≤ ‖x‖

namespace Face

open Analysis.Langlands

variable (f : Face p I J) (q : Snow p × H → Snow p × H)

lemma matrix_le (x : Mat n (Glass p I)) :
    ‖f.map.mapMatrix x‖ ≤ ‖x‖ :=
  MNA.norm_map_le _ f.le

lemma continuous_matrix :
    Continuous (f.map.mapMatrix (m := Fin n)) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun x => by rw [one_mul]; exact f.matrix_le x

def move : FieldRow p I H →ₐ[ℚ_[p]] FieldRow p J H where
  __ := Row.act q f.map.toRingHom f.le
  commutes' c := Row.ext fun _ => f.map.commutes c

def send : Panel p n I H →ₐ[ℚ_[p]] Panel p n J H :=
  (f.move q).mapMatrix

lemma send_le (X : Panel p n I H) : ‖f.send q X‖ ≤ ‖X‖ :=
  MNA.norm_map_le _ (Row.act_le q f.map.toRingHom f.le)

lemma see_send (s) (X : Panel p n I H) :
    see s (f.send q X) = f.map.mapMatrix (see (q s) X) := rfl

lemma send_smul (a : Glass p I) (X : Panel p n I H) :
    f.send q (a • X) = f.map a • f.send q X :=
  Matrix.ext fun _ _ => Row.ext fun _ => map_mul f.map a _


lemma send_climb (l : ℕ)
    (e : ∀ t, f.map (ice I (q t).1) = ice J t.1 ^ l)
    (m) (X : Panel p n I H) :
    f.send q (climb m X) = climb (l*m) (f.send q X) := by
  refine see_ext fun t => ?_
  rw [see_climb,see_send,see_send,see_climb,map_smulAlg,map_pow,e,pow_mul]

variable [Group H]

lemma drift_send (k l : H)
    (e : ∀ t : Snow p × H, q (t.1,t.2*k) = ((q t).1,(q t).2*l))
    (X : Panel p n I H) :
    drift k (f.send q X) = f.send q (drift l X) :=
  Matrix.ext fun i j => Row.ext fun t => congrArg (fun a => f.map (X i j a)) (e t)

variable [TopologicalSpace H]

lemma send_pin (T : Trail p n H) (u k) :
    f.send q (T.pin I u k) = T.pin J u k :=
  pour_map (f.move q) (T.badge u k)

variable {S : Samples (summitBase p) H}

/-- Flat condition guaranteeing moves preserve glaciers. -/
def Clean (f : Face p I J) (q : Snow p × H → Snow p × H)
    (S : Samples (summitBase p) H) : Prop :=
  ∀ U x, Wintry S U x → ∃ V y, Wintry S V y ∧ ∀ t, f.map (ice I (x (q t))) = ice J (y t)

variable {f q}

lemma Clean.glacial (h : f.Clean q S) {x} (m : x ∈ glacier I S) :
    f.move q x ∈ glacier J S := by
  let A : Subalgebra (Glass p I) (FieldRow p I H) := {
    carrier := {x | f.move q x ∈ glacier J S}
    add_mem' := by
      intro a b ma mb; change f.move q (a+b) ∈ glacier J S
      rw [map_add]
      exact add_mem ma mb
    mul_mem' := by
      intro a b ma mb; change f.move q (a*b) ∈ glacier J S
      rw [map_mul]
      exact mul_mem ma mb
    algebraMap_mem' c := (glacier J S).algebraMap_mem (f.map c)
  }
  refine glacier_le (A := A) ((closed_glacier J S).preimage
    (Row.continuous_act q f.map.toRingHom f.le)) ?_ m
  intro U y b
  obtain ⟨V,z,d,e⟩ := h U y b
  have a : f.move q (block I y) = block J z := Row.ext e
  change f.move q (block I y) ∈ glacier J S
  rw [a]
  exact block_glacier J d

lemma Clean.pool {T : Trail p n H} (h : f.Clean q T.S)
    {X} (b : X ∈ T.pool I) : f.send q X ∈ T.pool J :=
  fun i j => h.glacial (b i j)

lemma Clean.band {T : Trail p n H} (h : f.Clean q T.S)
    (e : ∀ k, ∀ t : Snow p × H, q (t.1,t.2*k) = ((q t).1,(q t).2*k))
    {u v X} (b : T.Band u v X) :
    T.Band u v (f.send q X) :=
  ⟨h.pool b.pool, fun k => by
    rw [drift_send _ _ _ _ (e k),← f.send_pin q, ← f.send_pin q T u k,
      ← map_mul,b.cov,map_mul]⟩

end Face
end OAI.NumberTheory.Langlands.Near
