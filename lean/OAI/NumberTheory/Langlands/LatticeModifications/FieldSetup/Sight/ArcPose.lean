module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Compass
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Sight.StarWait

/-!
# The pure arc in a pair of piecewise integral bases
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Sight

open Matrix

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  (a : S.QuakeShape) (s : Bool) (d : S.Dial)

def pair (v : ℝ) :=
  (vertex a s (std a s d) v, vertex a s (dual a s d) v)

lemma pair_step (j : ℝ) : Langlands.Step (fun v => pair a s d (v+j)) :=
  (vertex_step ..).pair (vertex_step ..)

variable (m : Mosaic (a.arr s).word) (l : m.Levels) {D : Type} [CommRing D] (δ : m.Bases D)

def slope (x : (a.profile s).Vertex × (a.profile s).Vertex) : S.Main → ℤ
  | (.std,i,r) => m.ruler l x.1 (S.idxEmb r) i
  | (.dual,i,r) => -m.ruler l x.2 (S.idxEmb r) i
  | (.triv,_,_) => 0
  | (.extra,_,_) => 0

def power (v : ℝ) (i : S.Main) : ℕ :=
  ((waiting d v : ℤ) + slope a s m l (pair a s d v) i).toNat

def bases (v : ℝ) : S.Rows D × S.Rows D :=
  (m.arcCompass l δ (pair a s d v).1,m.arcCompass l δ (pair a s d v).2)

lemma bases_step (j : ℝ) : Langlands.Step (fun v => bases a s d m l δ (v+j)) :=
  (pair_step ..).map (fun x => (m.arcCompass l δ x.1,m.arcCompass l δ x.2))

lemma power_step (j : ℝ) : Langlands.Step (fun v => power a s d m l (v+j)) :=
  (waiting_step ..).map₂ (pair_step ..)
    (fun n x i => ((n : ℤ) + slope a s m l x i).toNat)

section

variable {a s d} {p : Nat.Primes} {hi : ℝ} (h : Cut a s p d hi)
include h

lemma Cut.power_cast (v) (i) :
    (power a s d m l v i : ℤ) = waiting d v + slope a s m l (pair a s d v) i := by
  have H {t} (ht : Cut.Timed d t) (e) (j) :
      |m.ruler l (vertex a s t v) e j| ≤ waiting d v := by
    rw [waiting,← Equiv.sum_comp (a.arr s).legEquiv]
    apply m.tail_bound l
    intro k hk
    have hk' : v ≤ d.t₃ ((a.arr s).legEquiv k) :=
      (not_lt.mp (mt (h.before ht v k).mpr hk.not_gt)).trans (ht _).2
    rw [due,light,light,ite_eq_right hk'.not_gt]
    omega
  rw [power,Int.toNat_of_nonneg]
  rcases i with ⟨_ | _ | _ | _,j,r⟩
  · exact neg_le_iff_add_nonneg'.mp (abs_le.mp (H h.std_timed _ _)).1
  · exact sub_nonneg.mpr (abs_le.mp (H h.dual_timed _ _)).2
  all_goals simp [slope]

end

section
variable {R : Type} [CommRing R] (f : D →+* R) (z : Rˣ)

def vertexPose : (a.profile s).Vertex → S.Rows R :=
  m.face l (m.sendBases f δ) z

def rulerPose (k : (a.profile s).Vertex) : S.Rows R :=
  fun e => Mosaic.dial z (m.ruler l k e)

lemma split_ruler (x) :
    S.splitW (rulerPose a s m l z x.1,rulerPose a s m l z x.2) =
      gdiag (fun i => z ^ slope a s m l x i) := by
  apply Units.ext
  ext i j
  rw [splitW_apply,val_gdiag,diagonal_apply]
  split
  · rcases i with ⟨b,i,r⟩; rcases j with ⟨c,j,v⟩
    rename_i h
    obtain ⟨rfl,rfl⟩ : b = c ∧ r = v := h
    cases b <;> simp [select,rulerPose,diagonal_apply,slope,
      MGL.contragredient_apply,Mosaic.dial,Matrix.one_apply]
    split_ifs with h <;> simp_all
  · rw [ite_eq_right]
    rintro rfl; simp_all

lemma split_pose (v) :
    let x := pair a s d v
    let c := GeneralLinearGroup.map f (S.splitW (bases a s d m l δ v))
    S.splitW (vertexPose a s m l δ f z x.1,vertexPose a s m l δ f z x.2) =
      c * gdiag (fun i => z ^ slope a s m l x i) * c⁻¹ := by
  intro x
  rw [map_splitW]
  dsimp only
  rw [← split_ruler, ← map_mul, ← map_inv, ← map_mul]
  exact congrArg _ (Prod.ext (m.face_arcCompass ..) (m.face_arcCompass ..))

end

open Coil

variable {p : Nat.Primes} (f : D →+* FrameC p) (L : S.Scope p)

def arc (v : ℝ) : Fr p S.Main :=
  GeneralLinearGroup.scalar _ ((beta p).z ^ waiting d v) *
    L.combine (vertexPose a s m l δ f (beta p).z (pair a s d v).1,
      vertexPose a s m l δ f (beta p).z (pair a s d v).2)

variable {a s d} {hi : ℝ} (h : Cut a s p d hi)
include h

lemma Cut.arc_clear {v} (hv : hi < v) : arc a s d m l δ f L v = 1 := by
  simp only [arc,pair,h.vertex_last h.std_timed hv,h.vertex_last h.dual_timed hv,h.clear hv,
    pow_zero,map_one,one_mul,vertexPose]
  exact (congrArg L.combine (show _ = 1 from Prod.ext (m.face_last ..) (m.face_last ..))).trans
    (map_one _)

lemma Cut.arc_at (v) :
    let c := L.Bf⁻¹ * GeneralLinearGroup.map f
      (S.splitW (bases a s d m l δ v))
    arc a s d m l δ f L v =
      c * gdiag (fun i => (beta p).z ^ power a s d m l v i) * c⁻¹ := by
  have gd : gdiag (fun i => (beta p).z ^ power a s d m l v i) =
      GeneralLinearGroup.scalar _ ((beta p).z ^ waiting d v) *
      gdiag (fun i => (beta p).z ^ slope a s m l (pair a s d v) i) := by
    have e : GeneralLinearGroup.scalar S.Main ((beta p).z ^ waiting d v) =
        gdiag (fun _ => (beta p).z ^ waiting d v) := rfl
    rw [e]
    rw [← map_mul]
    refine congrArg _ (funext fun i => ?_)
    rw [← zpow_natCast,h.power_cast,zpow_add,zpow_natCast]; rfl
  intro c
  rw [gd,← mul_assoc c, ← GeneralLinearGroup.scalar_commute,arc]
  unfold Scope.combine
  simp only [MonoidHom.comp_apply,split_pose,c]
  simp [mul_assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Sight
