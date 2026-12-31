module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Vertex
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.RecutWheel

/-!
# Recut on vertex matrices

A rotation-free coordinate is the *combined* change at the beginning
of a leg: if it's the first leg combine the end change by Frobenius.
Then for recuts we simply retain the additional coordinate (the end
change), while transforming these combined matrices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {n : ℕ} {E A B : Type} [CommRing A] [CommRing B]
  (θ : Equiv.Perm E) (F : A ≃+* A)

namespace Step

set_option backward.isDefEq.respectTransparency.types false in
lemma shift_shrink (s : Step n E) (f : A →+* B) (t : A) :
    MatFamily.shiftMap θ f (s.shrink t) = (s.map θ).shrink (f t) := by
  ext e i j
  have h : s.High (θ.symm e) i ↔ (s.map θ).High e i := by
    simp only [High,map_down,map_factor,map_rank,θ.symm_apply_eq]
  simp [shrink,MatFamily.shiftMap_apply,RingHom.mapMatrix_apply,Matrix.diagonal_apply,
    apply_ite f,h]

lemma shift_shrinkUnit (s : Step n E) (f : A →+* B) (t : Aˣ) :
    Gauge.shiftMap θ f (s.shrinkUnit t) =
      (s.map θ).shrinkUnit (Units.map f.toMonoidHom t) :=
  Gauge.matrix_injective (s.shift_shrink θ f _)

lemma shift_diag (s : Step n E) (f : A →+* B) (t : Aˣ) :
    Gauge.shiftMap θ f (s.diag t) = (s.map θ).diag (Units.map f.toMonoidHom t) := by
  cases d : s.down <;> simp [diag,d,shift_shrinkUnit,map_rev]

end Step

namespace Gauge

def wind (k : ℤ) : Gauge n E A →* Gauge n E A :=
  shiftMap (θ^k) (F^k).toRingHom

@[simp] lemma wind_zero (x : Gauge n E A) : wind θ F 0 x = x := by
  rw [wind,zpow_zero,zpow_zero];rfl

lemma wind_one : wind (n:=n) θ F 1 = shiftMap θ F.toRingHom := by rw [wind,zpow_one,zpow_one]

lemma wind_add (k m : ℤ) (x : Gauge n E A) :
    wind θ F (k+m) x = wind θ F k (wind θ F m x) := by
  rw [wind,zpow_add,zpow_add];rfl

lemma wind_unwind (k : ℤ) (x : Gauge n E A) :
    wind θ F (-k) (wind θ F k x) = x := by rw [← wind_add,neg_add_cancel,wind_zero]

lemma unwind_wind (k : ℤ) (x : Gauge n E A) :
    wind θ F k (wind θ F (-k) x) = x := by rw [← wind_add,add_neg_cancel,wind_zero]

private lemma rmul (f g : A ≃+* A) (x : A) : (f*g) x = f (g x) := rfl

lemma map_zpow_aux (G : B ≃+* B) (f : A →+* B)
    (hf : ∀ t, f (F t) = G (f t)) (k : ℤ) (t) : f ((F^k) t) = (G^k) (f t) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm,zpow_add,zpow_add,zpow_one,zpow_one,rmul,
      rmul,hf,ih]
  | pred k ih =>
    have he : 1+(-(k:ℤ)-1) = -k := by omega
    apply G.injective
    rw [←hf,← rmul,← rmul,
      show G * _ = G ^ (-(k:ℤ)) by nth_rw 1 [← zpow_one G]; rw [← zpow_add,he],
      show F * _ = F ^ (-(k:ℤ)) by nth_rw 1 [← zpow_one F];rw [←zpow_add,he], ih]

lemma map_wind (G : B ≃+* B) (f : A →+* B)
    (hf : ∀ t, f (F t) = G (f t)) (k : ℤ) (x : Gauge n E A) :
    map f (wind θ F k x) = wind θ G k (map f x) := by
  apply matrix_injective
  ext
  exact map_zpow_aux F G f hf _ _

end Gauge

namespace Profile

open Gauge

variable {P : Profile n E}

namespace VertexData

/-- End frame brought to a step (trivial away from first leg). -/
def carry (i : P.Leg) (h : Gauge n E A) : Gauge n E A :=
  if i.val = 0 then wind θ F 1 h else 1

def combined (x : P.VertexData A) (i : P.Leg) : Gauge n E A :=
  carry θ F i x.last * x.before (.inl i)

lemma ext_combined {x y : P.VertexData A} (h : combined θ F x = combined θ F y)
    (a : ∀ j, x.before (.inr j) = y.before (.inr j)) (l : x.last = y.last) :
    x = y := by
  refine ext ?_ l
  rintro (i|j)
  · have e := congrFun h i
    rw [combined,combined,l] at e
    exact mul_left_cancel e
  · exact a _

set_option backward.isDefEq.respectTransparency.types false in
lemma combined_map (G : B ≃+* B) (f : A →+* B)
    (hf : ∀ t, f (F t) = G (f t)) (x : P.VertexData A) (i : P.Leg) :
    combined θ G (map f x) i = Gauge.map f (combined θ F x i) := by
  simp only [combined,before_map,last_map,carry,map_mul]
  split
  · rw [map_wind θ F G f hf]
  · rw [map_one]

end VertexData

namespace Wheel

variable {θ} (r : P.Wheel θ)

open VertexData

def vertex (x : P.VertexData A) : r.dst.VertexData A :=
  (fun
    | .inr i => x.before (.inr i)
    | .inl j =>
      (carry θ F (P:=r.dst) j x.last)⁻¹ *
      wind θ F (r.k (r.e.symm j)) (x.combined θ F (r.e.symm j)),
   x.last)

lemma last_vertex (x : P.VertexData A) : (r.vertex F x).last = x.last := rfl

lemma before_vertex (x : P.VertexData A) (i) :
    (r.vertex F x).before (.inr i) = x.before (.inr i) := rfl

lemma combined_vertex' (x : P.VertexData A) (j) :
    combined θ F (r.vertex F x) j =
      wind θ F (r.k (r.e.symm j)) (combined θ F x (r.e.symm j)) :=
  mul_inv_cancel_left _ _

lemma combined_vertex (x : P.VertexData A) (i : P.Leg) :
    combined θ F (r.vertex F x) (r.e i) =
      wind θ F (r.k i) (combined θ F x i) := by
  rw [combined_vertex',r.e.symm_apply_apply]

lemma combined_symm_vertex (x : r.dst.VertexData A) (i : P.Leg) :
    combined θ F (P:=P) (r.symm.vertex F x) i =
      wind θ F (-r.k i) (combined θ F x (r.e i)) := by
  have h := r.symm.combined_vertex' F x i
  change _ = wind θ F (-r.k (r.e.symm (r.e i))) _ at h
  rwa [r.e.symm_apply_apply] at h

lemma vertex_left (x : P.VertexData A) :
    (r.symm.vertex F (r.vertex F x) : P.VertexData A) = x := by
  refine ext_combined θ F (P:=P) ?_ (fun _ => rfl) rfl
  funext i
  rw [combined_symm_vertex,combined_vertex,wind_unwind]

lemma vertex_right (x : r.dst.VertexData A) :
    r.vertex F (r.symm.vertex F x) = x := by
  refine ext_combined θ F ?_ (fun _ => rfl) rfl
  funext j
  obtain ⟨i,rfl⟩ := r.e.surjective j
  rw [combined_vertex,combined_symm_vertex,unwind_wind]

lemma vertex_map (G : B ≃+* B) (f : A →+* B)
    (hf : ∀ t, f (F t) = G (f t)) (x : P.VertexData A) :
    r.vertex G (VertexData.map f x) = VertexData.map f (r.vertex F x) := by
  refine ext_combined θ G ?_ (fun _ => rfl) rfl
  funext j
  rw [combined_map θ F G f hf,combined_vertex',combined_vertex',
    combined_map θ F G f hf,map_wind θ F G f hf]

end Wheel

end Profile
end OAI.NumberTheory.Langlands.LatticeModifications
