module

public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Eta
public import OAI.NumberTheory.Langlands.LatticeModifications.Tori.DVec
public import OAI.NumberTheory.Langlands.LatticeModifications.TagsString
public import OAI.NumberTheory.Langlands.LatticeModifications.MatrixLocal
public import OAI.NumberTheory.Langlands.LatticeModifications.Arrangement.Profile

@[expose] public section
noncomputable section

/-! # Rank-one cocharacter steps -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Step

variable {n : ℕ} {E : Type} (s : Step n E)

open Classical in
def here (j : Fin n) : Cochar n E := fun e i =>
  if s.factor = e ∧ j = i then (if s.down then 1 else -1) else 0

def Matches (c : Cochar n E) : Prop := s.rank = 1 ∧ ∃ j, c = s.here j

lemma here_map (θ : Equiv.Perm E) (j : Fin n) : (s.map θ).here j = Tori.shift θ (s.here j) := by
  classical
  ext e i; simp [here,Tori.shift_apply,Equiv.eq_symm_apply]
  congr

variable {s} {c : Cochar n E}

theorem Matches.map (h : s.Matches c) (θ : Equiv.Perm E) :
    (s.map θ).Matches (Tori.shift θ c) := by
  obtain ⟨hr,j,rfl⟩ := h
  exact ⟨hr,j,(here_map ..).symm⟩

theorem matches_eta (h : s.rank = 1) (d : Bool) : s.Matches (s.eta d) := by
  have hn := s.rank_le
  refine ⟨h,⟨if s.down = d then 0 else n-1, by split <;> omega⟩, ?_⟩
  classical
  ext e i
  simp only [here,eta,h,Fin.ext_iff]
  congr! 2
  split <;> omega

end OAI.NumberTheory.Langlands.LatticeModifications.Step

/-! # Diagonal gauges -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tori

variable {n : ℕ} {E R S : Type} [CommRing R] [CommRing S]

def dg : DVec n E Rˣ →* Gauge n E R where
  toFun x e := gdiag (x e)
  map_one' := funext fun _ => map_one gdiag
  map_mul' _ _ := funext fun _ => map_mul gdiag _ _

variable (x : DVec n E Rˣ)

theorem dg_apply (e : E) : (dg x e).val = Matrix.diagonal fun i => (x e i).val := rfl

theorem dg_injective : Function.Injective (dg : DVec n E Rˣ → _) := by
  intro a b h; ext e i
  simpa [dg_apply] using congrArg (fun g : Gauge n E R => (g e).val i i) h

theorem map_dg (f : R →+* S) :
    Gauge.map f (dg x) = dg (vmap (Units.map f.toMonoidHom) x) :=
  funext fun _ => map_gdiag f _

theorem vfrob_dg (θ : Equiv.Perm E) (f : R ≃+* R) :
    Gauge.shiftMap θ f.toRingHom (dg x) =
      dg (vfrob θ (Units.mapEquiv f.toMulEquiv) x) :=
  funext fun _ => map_gdiag f.toRingHom _

end OAI.NumberTheory.Langlands.LatticeModifications.Tori

/-! # Diagonal steps -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Step

open Tori
variable {n : ℕ} {E A R : Type} [CommRing A] [CommRing R]
  {s : Step n E} {c : Cochar n E}

/-- Integral choice of frame for a coordinate step, uniform in `z`. -/
theorem Matches.frame (h : s.Matches c) (f : A →+* R) : ∃ P : Gauge n E A,
    ∀ z : Rˣ, Gauge.map f P * s.diag z = dg (powv z c) * Gauge.map f P := by
  classical
  obtain ⟨hr,j,rfl⟩ := h
  let zero : Fin n := ⟨0, by have := s.rank_le; omega⟩
  let τ := Equiv.swap zero j
  let M : Matrix (Fin n) (Fin n) A := Matrix.of fun a b => if τ a = b then 1 else 0
  have hM : M * M = 1 := by
    ext; simp only [M,Matrix.mul_apply,Matrix.of_apply,ite_mul,one_mul,zero_mul]
    simp [τ,Matrix.one_apply]
  refine ⟨fun _ => ⟨M,M,hM,hM⟩, fun z => ?_⟩
  apply Gauge.matrix_injective
  ext e a b
  simp only [map_mul, Pi.mul_apply, matrix_diag, Matrix.mul_diagonal]
  simp only [Gauge.matrix_apply,dg_apply,Matrix.diagonal_mul]
  change f (M a b) * _ = _ * f (M a b)
  simp only [M,Matrix.of_apply]
  split
  · next he =>
      have hj : b.val < s.rank ↔ j = a :=
        calc
          _ ↔ zero = b := by simp [hr,Fin.ext_iff,zero,eq_comm]
          _ ↔ _ := by rw [←he, ←τ.symm_apply_eq]; simp [τ]
      simp only [map_one,one_mul,mul_one,hj,eq_comm (a:=e),powv,here]
      split_ifs <;> simp
  · simp

theorem Matches.step [Algebra A R] (h : s.Matches c) (z : Rˣ) (x : Gauge n E R) :
    s.Modifies z (Coset.mk A x) (Coset.mk A (x * dg (powv z c))) := by
  obtain ⟨P,e⟩ := h.frame (algebraMap A R)
  rw [modifies_mk]
  exact ⟨P, by rw [mul_assoc,e,←mul_assoc,Coset.mk_mul_map]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Step

/-! # Diagonal strings -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tori

variable {n : ℕ} {Leg E A R : Type} [CommRing A] [CommRing R] [Algebra A R]
variable [Fintype Leg] (r : Arrangement n E Leg)

def passed (j : r.profile.Vertex) : Finset Leg :=
  Finset.univ.filter fun i => (r.legEquiv.symm i).val < j.val

theorem mem_passed (j : r.profile.Vertex) (i : Leg) :
    i ∈ passed r j ↔ (r.legEquiv.symm i).val < j.val := by simp [passed]

@[simp] lemma passed_zero : passed r 0 = ∅ := by ext; simp [mem_passed]

@[simp] lemma passed_final : passed r (Fin.last _) = Finset.univ := by ext; simp [mem_passed]

lemma vertex_succ {G : Type} [CommGroup G] (v : Leg → G) (x : G) (i : r.profile.Leg) :
    vertex v x (passed r i.succ) =
      vertex v x (passed r i.castSucc) * v (r.legEquiv i) := by
  apply vertex_insert
  · simp [mem_passed]
  · intro j
    rw [mem_passed,mem_passed, ← Equiv.symm_apply_eq, Fin.ext_iff]
    simp only [Fin.val_succ, Fin.val_castSucc]
    exact Nat.lt_succ_iff.trans le_iff_eq_or_lt

abbrev Stave (a : PanelData) (A : Type) [CommRing A] :=
  (i : Fin a.m) → Gauge (a.dim i + 1) Unit A

variable (D : Tags r.profile A R) (c : Leg → Cochar n E)
  (z : Leg → Rˣ) (x : DVec n E Rˣ)

/-- Conditions for constructing the diagonal string (the end frame is `x`). -/
structure Fits : Prop where
  steps : ∀ i, (r.step i).Matches (c i)
  tags : ∀ i : r.profile.Leg, D.z (.inl i) = z (r.legEquiv i)
  start : dg (vertex (factors c z) x ∅) = D.F (dg x)

def string (h : Fits r D c z x) (B : Stave r.aux A) : D.String where
  lat j := Coset.mk A (dg (vertex (factors c z) x (passed r j)))
  aux i := Coset.mk A (Gauge.map (n := r.profile.size (.inr i)) (E := r.profile.Factors (.inr i))
    (algebraMap A R) (B i) *
    (r.profile.step (.inr i)).diag (D.z (.inr i)))
  start := by rw [passed_zero, passed_final,h.start,vertex_final,D.twist_mk]
  leg i := by
    change (r.profile.word.get i).Modifies _ _ _
    rw [vertex_succ, map_mul,r.word_get,h.tags]
    exact (h.steps _).step _ _
  auxMod i := (Step.modifies_mk ..).mpr ⟨B i, by rw [one_mul]⟩

theorem fit_start (φ : R ≃+* R) (he : D.frob = φ.toRingHom)
    (h : Closed (vfrob D.perm (Units.mapEquiv φ.toMulEquiv)) (factors c z) x) :
    dg (vertex (factors c z) x ∅) = D.F (dg x) := by
  rw [h.vertex_start, Tags.F, he, vfrob_dg]

end OAI.NumberTheory.Langlands.LatticeModifications.Tori
