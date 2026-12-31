module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixLang
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Framed.Actor

/-!
# Blending the trip
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.OAI.NumberTheory.Langlands.Witt Gauge Profile
variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C C' : Scene S F}
  {x : C.Tune F.osc} {y : C'.Tune F.osc}
  {d : ℝ} {b : ℤ} {l : ℕ}

local notation "ι" => algebraMap F.W F.Frame

namespace Shape

def fee (S : Shape R) (b : ℤ) : ℤ :=
  (Finset.univ.sup fun i => (S.profile i).word.length : ℕ) * b

lemma fee_nonneg (S : Shape R) (hb : 0 ≤ b) : 0 ≤ S.fee b := by unfold fee; positivity

end Shape

namespace Scene

def Bond (C : Scene S F) (d : ℝ) (b : ℤ) : Prop :=
  ∀ j, ((C.tag j).z⁻¹).val ∈ F.mixFil d (-b)

lemma TagsNear.z_eq (h : C.TagsNear C' d) (j) :
    Units.map (Ideal.Quotient.mk (F.depth d)).toMonoidHom (C.tag j).z =
    Units.map (Ideal.Quotient.mk (F.depth d)).toMonoidHom (C'.tag j).z := by
  refine Units.ext (Ideal.Quotient.eq.mpr ?_)
  change ι (C.tag j).α - ι (C'.tag j).α ∈ F.depth d
  rw [← map_sub]
  apply (show F.osc.bracket d ≤ (F.depth d).comap ι from (F.osc.comap_depth d).ge)
  exact h j

lemma TagsNear.diag_congr (h : C.TagsNear C' d) (i j) :
    Congr (F.depth d) (((S.profile i).step j).diag ((C.tags i).z j))
      (((S.profile i).step j).diag ((C'.tags i).z j)) := by
  rw [Congr,Step.map_diag,Step.map_diag]
  exact congrArg _ (h.z_eq ⟨i,j⟩)

lemma Bond.near (hc : C.Bond d b) (h : C.TagsNear C' d) : C'.Bond d b := by
  intro j
  have he := congrArg Inv.inv (h.symm.z_eq j)
  rw [← map_inv,← map_inv] at he
  have := Frame.ideal_le_fil (Ideal.Quotient.eq.mp (congrArg Units.val he)) (-b)
  simpa using add_mem this (hc j)

lemma Bond.diag (hc : C.Bond d b) (hb : 0 ≤ b) {n E} (s : Step n E) (j) :
    Debt F d (s.diag (C.tag j).z) b := by
  classical
  suffices ∀ s : Step n E, MatFamily.Mix F d (matrix (s.diag (C.tag j).z)) (-b) from
    ⟨this _,by rw [← Step.diag_rev]; exact this _⟩
  intro s e i k
  rw [Step.matrix_diag,Matrix.diagonal_apply]
  have le : F.mixFil d 0 ≤ F.mixFil d (-b) := F.mixFil_anti le_rfl (by omega)
  split_ifs
  · exact le (F.cast_mix (C.tag j).α)
  · exact hc _
  · exact le Frame.one_mem_fil
  · exact zero_mem _

namespace Tune

structure Pour (x : C.Tune F.osc) (y : C'.Tune F.osc) (d : ℝ) (l : ℕ) (b : ℤ) : Prop where
  nonneg : 0 ≤ b
  bond : C.Bond d b
  tag : C.TagsNear C' d
  data : y.DataMod x (F.mixed d l)

abbrev trek (x : C.Tune F.osc) (i) :=
  (VertexData.map ι (x i).data).travel (C.tags i).z

lemma Pour.trek (h : Pour x y d l b) (i j) :
    Blend F d (x.trek i j) (y.trek i j) l (S.fee b) := by
  suffices Blend F d (x.trek i j) (y.trek i j) l (j.val*b) by
    refine this.mono le_rfl (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr ?_) h.nonneg)
    exact (Nat.lt_succ_iff.mp j.isLt).trans (Finset.le_sup
      (f := fun i => (S.profile i).word.length) (Finset.mem_univ i))
  induction j using Fin.induction with
  | zero =>
    rw [Fin.val_zero,Nat.cast_zero,zero_mul]
    exact .one
  | succ j ih =>
    have hl := Int.natCast_nonneg l
    have hj : Blend F d _ _ l b :=
      ⟨h.bond.diag h.nonneg _ _,(h.tag.diag_congr i (.inl j)).mix _⟩
    refine (ih.mul ((Blend.cast (h.data.before i (.inl j))).mul hj hl) hl).mono le_rfl ?_
    simp [add_mul]

lemma Pour.trip (h : Pour x y d l b) (i) :
    Blend F d ((C.tags i).trip (x i).data) ((C'.tags i).trip (y i).data) l (S.fee b) :=
  ((h.trek i (Fin.last _)).mul (.cast (h.data.last i)) (by omega)).mono le_rfl (by simp)

lemma debt_trip (x : C.Tune F.osc) (hc : C.Bond d b) (hb : 0 ≤ b) (i) :
    Debt F d ((C.tags i).trip (x i).data) (S.fee b) :=
  have h : Pour x x d 0 b := ⟨hb,hc,.refl _ _,fun _ _ => .refl ..,fun _ => .refl ..⟩
  (h.trip i).debt

lemma Pour.tail (h : Pour x y d l b) (hd : 0 ≤ d) {m : ℤ} (hm : 0 ≤ m) (hl : m ≤ l)
    {i} (hc : Blend F d (x.close i) (y.close i) m b) (j) :
    Blend F d ((x i).tail j) ((y i).tail j) m (b + S.fee b) := by
  have hp : Blend F d ((x i).prev j) ((y i).prev j) m (b + S.fee b) := by
    cases j with
    | inl j => exact (hc.frob R.σ hd).mul ((h.trek i j.castSucc).mono hl le_rfl) hm
    | inr j => exact Blend.one.mono le_rfl (add_nonneg h.nonneg (S.fee_nonneg h.nonneg))
  exact (hp.mul ((Blend.cast (h.data.before i j)).mono hl le_rfl) hm).mono le_rfl (by simp)

lemma Denom.weaken_debt (h : x.Denom d b) {a d'} (hd : d' ≤ d) (ha : b ≤ a) :
    x.Denom d' a :=
  have le := F.mixFil_anti hd (neg_le_neg ha)
  ⟨fun _ => le (h.tag _), fun _ _ _ _ => le (h.close ..), fun _ _ _ _ => le (h.inv ..)⟩

open MatFamily

structure LastDrop (x : C.Tune F.osc) (y : C'.Tune F.osc) (d : ℝ) (m : ℤ) : Prop where
  tag : C.TagsNear C' d
  close (i) : Mix F d (matrix ((x.close i)⁻¹ * y.close i) - 1) m
  tail (i j e u v) :
    (((C'.tags i).z j)⁻¹).val * (matrix (((x i).tail j)⁻¹ * (y i).tail j) - 1) e u v ∈ F.mixFil d m

lemma lastDrop (S : Shape R) (b₀ : ℤ) (m : ℕ) :
    ∃ l, ∀ {F : FieldOver R.toGround} {C C' : Scene S F} {d}
      {x : C.Tune F.osc} {y : C'.Tune F.osc},
      0 < d → C.TagsNear C' d → x.Denom d b₀ → y.DataMod x (F.mixed d l) → y.RedNear x l →
      LastDrop x y d m := by
  let b := max b₀ 0
  have hb : 0 ≤ b := le_max_right ..
  have := S.fee_nonneg hb
  let k := m + 3*(b + S.fee b)
  let l := (k + S.fee b + 2*b).toNat
  refine ⟨l,?_⟩
  intro F C C' d x y hd ht hx hm hr
  have h := hx.weaken_debt le_rfl (le_max_left _ 0)
  have hp : Pour x y d l b := ⟨hb,h.tag,ht,hm⟩
  have hc (i) : Blend F d (x.close i) (y.close i) k b :=
    Blend.lang R.σ hd (by omega) (x i).lang (y i).lang
      ⟨h.close i, h.inv i⟩ (hp.trip i) (hr i) (by omega) (by omega)
  refine ⟨ht, fun i => (hc i).ratio.mono (by omega), fun i j e u v => ?_⟩
  exact F.mixFil_anti le_rfl (by omega)
    (Frame.mul_mem_fil ((hp.bond.near ht) ⟨i,j⟩)
      ((hp.tail hd.le (by omega) (by omega) (hc i) j).ratio e u v))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Tune
