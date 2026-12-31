module

public import OAI.NumberTheory.Langlands.Near.Panel
public import OAI.NumberTheory.Langlands.Near.Glacier

/-!
# Bands of matrix transports
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open Analysis.Langlands

open ArithmeticGeometry.Langlands.FF NearDisc
open scoped MNA

variable {p n : ℕ} [Fact p.Prime] [Theory] {I : Region} [I.IsBounded]
  {H : Type}

abbrev Panel (p n : ℕ) [Fact p.Prime] (I : Region) [I.IsBounded] (H : Type) :=
  Mat n (FieldRow p I H)

def see (t : Snow p × H) : Panel p n I H →ₐ[Glass p I] Mat n (Glass p I) :=
  (Row.eval t).mapMatrix

@[simp] lemma see_apply (t) (X : Panel p n I H) (i j) :
    see t X i j = X i j t := rfl

lemma see_le (t) (X : Panel p n I H) : ‖see t X‖ ≤ ‖X‖ :=
  MNA.norm_map_le _ (fun f => f.le t)

lemma see_smul (t) (a : FieldRow p I H) (X : Panel p n I H) :
    see t (a • X) = a t • see t X :=
  map_smulAlg (Row.eval t) a X

@[simp] lemma see_pour (t : Snow p × H) (b : Mat n (Glass p I)) :
    see t (pour (FieldRow p I H) b) = b := rfl

variable [Group H]

abbrev eye : Panel p n I H →ₐ[Glass p I] Mat n (Glass p I) :=
  see (0,1)

lemma eye_le (X : Panel p n I H) : ‖eye X‖ ≤ ‖X‖ := see_le ..

def drift (k : H) : Panel p n I H →ₐ[Glass p I] Panel p n I H :=
  (deck k).mapMatrix

@[simp] lemma drift_apply (k : H) (X : Panel p n I H) (i j) :
    drift k X i j = deck k (X i j) := rfl

lemma drift_le (k : H) (X : Panel p n I H) : ‖drift k X‖ ≤ ‖X‖ :=
  MNA.norm_map_le _ (fun f => (norm_deck k f).le)

lemma drift_smul (k : H) (a : FieldRow p I H) (X : Panel p n I H) :
    drift k (a • X) = deck k a • drift k X :=
  map_smulAlg (deck k) a X

lemma drift_mul (k l : H) (X : Panel p n I H) :
    drift (k*l) X = drift k (drift l X) :=
  Matrix.ext fun _ _ => deck_mul k l _

lemma continuous_drift (k : H) :
    Continuous (drift (p:=p) (n:=n) (I:=I) k) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun X => by simpa using drift_le k X

variable [TopologicalSpace H]

/-- Glacier setup over a matrix deck group. -/
structure Trail (p n : ℕ) [Fact p.Prime] (H : Type) [Group H] [TopologicalSpace H] where
  S : Samples (summitBase p) H
  mat : H →* Mat n ℚ_[p]
  cont : Continuous mat

namespace Trail
variable (T : Trail p n H)

omit [Theory] in
def badge (u : Bool) : H →* Mat n ℚ_[p] :=
  if u then T.mat else 1

omit [Theory] in
@[simp] lemma badge_false (k) : T.badge false k = 1 := rfl

omit [Theory] in
lemma continuous_badge (u) : Continuous (T.badge u) := by
  cases u
  · exact continuous_const
  · exact T.cont

variable (I)

def pin (u : Bool) : H →* Panel p n I H :=
  ((pour (FieldRow p I H)).toRingHom.toMonoidHom.comp (T.badge u))

@[simp] lemma pin_false (k) : T.pin I false k = 1 :=
  map_one (pour _)

@[simp] lemma drift_pin (k l) (u) : drift k (T.pin I u l) = T.pin I u l :=
  rfl

lemma pin_true (k) : T.pin I true k = pour (FieldRow p I H) (T.mat k) := rfl

lemma pin_gap (u) (k) : ‖T.pin I u k - 1‖ ≤ ‖T.mat k - 1‖ := by
  cases u
  · simp
  · rw [pin_true]
    have h := pour_le (n:=n) (K:=ℚ_[p]) (E:=FieldRow p I H) (T.mat k - 1)
    rw [map_sub,map_one] at h
    exact h

lemma continuous_pin (u) : Continuous (T.pin I u) :=
  have c : Continuous (pour (n:=n) (K:=ℚ_[p]) (FieldRow p I H)) :=
    AddMonoidHomClass.continuous_of_bound _ 1 fun _ => by rw [one_mul]; exact pour_le _
  c.comp (T.continuous_badge u)

def pool : Subring (Panel p n I H) :=
  (glacier I T.S).toSubring.matrix

lemma closed_pool : IsClosed (T.pool I : Set (Panel p n I H)) :=
  closed_entries _ (closed_glacier ..)

variable {I}

lemma pool_pour (b : Mat n (Glass p I)) : pour _ b ∈ T.pool I :=
  fun _ _ => (glacier ..).algebraMap_mem _

lemma pool_pin (u k) : T.pin I u k ∈ T.pool I := by
  change pour _ (T.badge u k) ∈ _
  rw [← pour_pour (Glass p I)]
  exact T.pool_pour _

variable {T}

lemma pool_drift (k : H) {X} (h : X ∈ T.pool I) : drift k X ∈ T.pool I :=
  fun i j => glacier_deck (h i j) k

lemma pool_smul {a} (ha : a ∈ glacier I T.S) {X} (h : X ∈ T.pool I) :
    a • X ∈ T.pool I :=
  fun i j => (glacier ..).mul_mem ha (h i j)

variable (T)

/-- FF transport from u to v; true = tautological, false = trivial. -/
structure Band (u v : Bool) (X : Panel p n I H) : Prop where
  pool : X ∈ T.pool I
  cov (k : H) : T.pin I v k * drift k X = X * T.pin I u k

lemma closed_band (u v) : IsClosed {X : Panel p n I H | T.Band u v X} := by
  have : {X : Panel p n I H | T.Band u v X} =
      {X | X ∈ T.pool I} ∩ {X | ∀ k, T.pin I v k * drift k X = X * T.pin I u k} :=
    Set.ext fun _ => ⟨fun h => ⟨h.pool,h.cov⟩,fun h => ⟨h.1,h.2⟩⟩
  rw [this]
  exact (T.closed_pool I).inter (closed_all fun k =>
    isClosed_eq (continuous_const.mul (continuous_drift k))
      (continuous_id.mul continuous_const))

variable {T} {u v w : Bool} {X Y : Panel p n I H}

namespace Band

lemma one : T.Band u u (I:=I) 1 :=
  ⟨one_mem _, fun _ => by rw [map_one,mul_one,one_mul]⟩

lemma mul (h : T.Band v w X) (g : T.Band u v Y) : T.Band u w (X*Y) :=
  ⟨mul_mem h.pool g.pool, fun _ => by
    rw [map_mul,← mul_assoc,h.cov,mul_assoc,g.cov,← mul_assoc]⟩

lemma zero : T.Band u v (I:=I) 0 :=
  ⟨zero_mem _, fun _ => by rw [map_zero,mul_zero,zero_mul]⟩

lemma add (h : T.Band u v X) (g : T.Band u v Y) : T.Band u v (X+Y) :=
  ⟨add_mem h.pool g.pool, fun _ => by rw [map_add,mul_add,add_mul,h.cov,g.cov]⟩

lemma neg (h : T.Band u v X) : T.Band u v (-X) :=
  ⟨neg_mem h.pool, fun _ => by rw [map_neg,mul_neg,neg_mul,h.cov]⟩

lemma sub (h : T.Band u v X) (g : T.Band u v Y) : T.Band u v (X-Y) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

lemma scale (h : T.Band u v X) {a} (ha : a ∈ shelf p I H) : T.Band u v (a • X) :=
  ⟨pool_smul (shelf_glacier I T.S ha) h.pool, fun _ => by
    rw [drift_smul,deck_shelf ha,mul_smul_comm,smul_mul_assoc,h.cov]⟩

lemma smul (h : T.Band u v X) (a : Glass p I) : T.Band u v (a • X) := by
  rw [← IsScalarTower.algebraMap_smul (FieldRow p I H)]
  exact h.scale ((shelf ..).algebraMap_mem _)

lemma plain (h : ∀ i j, X i j ∈ shelf p I H) : T.Band false false X :=
  ⟨fun i j => shelf_glacier I T.S (h i j), fun k => by
    rw [pin_false, one_mul, mul_one]
    exact Matrix.ext fun i j => deck_shelf (h i j) k⟩

lemma const (b : Mat n (Glass p I)) : T.Band false false (pour (FieldRow p I H) b) :=
  plain fun _ _ => (shelf ..).algebraMap_mem _

lemma inv (h : T.Band u v X) (g : Y ∈ T.pool I)
    (l : Y*X = 1) (r : X*Y = 1) : T.Band v u Y :=
  ⟨g,fun k => calc
    _ = (Y*(X*T.pin I u k))*drift k Y := by rw [← mul_assoc Y,l,one_mul]
    _ = Y*T.pin I v k := by
      rw [← h.cov,mul_assoc,mul_assoc,← map_mul,r,map_one,mul_one]⟩

lemma shelves [IsTopologicalGroup H] [CompactSpace H] (h : T.Band false false X)
    (s : Safe I T.S) (i j) : X i j ∈ shelf p I H :=
  s.fixed (h.pool i j) fun k => by
    have e := h.cov k
    rw [pin_false,one_mul,mul_one] at e
    exact congrArg (fun z => z i j) e

end Band

def avenue (T : Trail p n H) (I : Region) [I.IsBounded] (u v : Bool) :
    Submodule (Glass p I) (Panel p n I H) where
  carrier := {X | T.Band u v X}
  zero_mem' := Band.zero
  add_mem' := Band.add
  smul_mem' a _ h := Band.smul h a

end Trail
end OAI.NumberTheory.Langlands.Near
