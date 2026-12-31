module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Sensor
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Stem

/-!
# Frames with infinitesimal perturbations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Stem

open _root_.Matrix Probability.Langlands.Cov Fwd Filter
open scoped Topology

variable {A ι : Type} {l : Filter A} [Fintype ι] [DecidableEq ι]

abbrev Sail (l : Filter A) (ι : Type) [Fintype ι] [DecidableEq ι] :=
  GeneralLinearGroup ι (Stem l)


def shore : Sail l ι →* Frame ι := GeneralLinearGroup.map std

def launch (l : Filter A) : Frame ι →* Sail l ι :=
  GeneralLinearGroup.map (algebraMap ℂ (Stem l))

@[simp] theorem shore_launch (F : Frame ι) : shore (launch l F) = F := rfl

@[simp] theorem shore_star (F : Sail l ι) : shore (star F) = star (shore F) := rfl

def face (F : Sail l ι) : Ori → Sail l ι
  | .low => star F
  | .high => F⁻¹

@[simp] theorem shore_face (F : Sail l ι) (b : Ori) :
    shore (face F b) = sight (shore F) b := by cases b <;> rfl

@[simp] theorem face_face (F : Sail l ι) (b : Ori) :
    face (face F b) b = F := by cases b <;> simp [face]

omit [DecidableEq ι] in
def coast : (ι → Stem l) →ₗ[ℂ] Vec ι where
  toFun v := WithLp.toLp _ (fun i ↦ std (v i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq ι] in
theorem coast_smul (a : Stem l) (v : ι → Stem l) :
    coast (a • v) = std a • coast v := rfl

@[simp] theorem coast_col (F : Sail l ι) (j : ι) :
    coast (F.val.col j) = ev (shore F) (axis j) := by
  apply WithLp.ofLp_injective
  rw [ofLp_ev, axis]
  simp
  rfl

theorem lift_sail {κ : Type} (e : κ ↪ ι) {v : κ → ι → Stem l} {G : Frame ι}
    (h : ∀ j, ev G (axis (e j)) = coast (v j)) :
    ∃ F : Sail l ι, shore F = G ∧ ∀ j, F.val.col (e j) = v j := by
  classical
  let M : Matrix ι ι (Stem l) := .of (fun i j ↦ if hj : ∃ k, e k = j then
    v hj.choose i else (launch l G).val i j)
  have mv j : M.col (e j) = v j := by
    have hj : ∃ k, e k = e j := ⟨_,rfl⟩
    ext i : 1
    dsimp [M]
    rw [dite_eq_left hj, e.injective hj.choose_spec]
  have m : std.mapMatrix M = G.val := by
    ext i j
    change std (M.col j i) = _
    by_cases hj : ∃ k, e k = j
    · obtain ⟨j, rfl⟩ := hj
      rw [mv]
      change coast (v j) i = _
      rw [← h, ofLp_ev, axis]
      simp
    · dsimp [M]
      rw [dite_eq_right hj]
      rfl
  have u : IsUnit M := by
    rw [isUnit_iff_isUnit_det]
    apply isUnit_of_std_ne_zero
    rw [RingHom.map_det, m]
    exact ((isUnit_iff_isUnit_det _).mp G.isUnit).ne_zero
  exact ⟨u.unit, Units.ext m, mv⟩

theorem exists_sail {κ : Type} [Finite κ] (e : κ ↪ ι) {v : κ → ι → Stem l}
    (h : LinearIndependent ℂ (coast ∘ v)) :
    ∃ F : Sail l ι, ∀ j, F.val.col (e j) = v j := by
  obtain ⟨_,h⟩ := exists_frame e h
  exact (lift_sail e h).imp fun _ hf ↦ hf.2

def Entries (M : Matrix ι ι (Stem l)) (m : A → Matrix ι ι ℂ) : Prop :=
  ∀ i j, (M i j).Rep (fun a ↦ m a i j)

structure Cast (F : Sail l ι) (f : A → Frame ι) : Prop where
  plus : Entries F.val (fun a ↦ (f a).val)
  minus : Entries F⁻¹.val (fun a ↦ (f a)⁻¹.val)

section Entries
variable {M N : Matrix ι ι (Stem l)} {m n : A → Matrix ι ι ℂ}

omit [DecidableEq ι] [Fintype ι] in
theorem exists_entries (M : Matrix ι ι (Stem l)) :
    ∃ m, Entries M m :=
  ⟨fun a ↦ .of fun i j ↦ (M i j).seq a, fun _ _ ↦ rep _⟩

omit [DecidableEq ι] in
theorem Entries.rep_iff (h : Entries M m) :
    Entries M n ↔ m =ᶠ[l] n := by
  constructor
  · intro e
    have he := eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
      (h i j).rep_iff.mp (e i j)
    exact he.mono fun _ ha ↦ Matrix.ext ha
  · exact fun he i j ↦ (h i j).rep_iff.mpr <|
      he.mono fun _ ha ↦ congrArg (fun x : Matrix ι ι ℂ ↦ x i j) ha

omit [DecidableEq ι] [Fintype ι] in
theorem Entries.tendsto (h : Entries M m) :
    Tendsto m l (𝓝 (M.map std)) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ (h i j).tendsto

omit [Fintype ι] in
theorem entries_one : Entries (1 : Matrix ι ι (Stem l)) (fun _ ↦ 1) := by
  intro i j
  simp only [one_apply]
  split
  · exact rep_one
  · exact rep_zero

omit [DecidableEq ι]

omit [Fintype ι] in
theorem Entries.neg (h : Entries M m) : Entries (-M) (fun a ↦ -m a) :=
  fun i j ↦ (h i j).neg

omit [Fintype ι] in
theorem Entries.sub (h : Entries M m) (h' : Entries N n) :
    Entries (M - N) (fun a ↦ m a - n a) :=
  fun i j ↦ (h i j).sub (h' i j)

theorem Entries.mul (h : Entries M m) (h' : Entries N n) :
    Entries (M * N) (fun a ↦ m a * n a) :=
  fun i j ↦ rep_sum fun k ↦ (h i k).mul (h' k j)

end Entries

variable {F : Sail l ι} {f : A → Frame ι}

theorem cast_launch (G : Frame ι) : Cast (launch l G) (fun _ ↦ G) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem Cast.tendsto (h : Cast F f) :
    Tendsto f l (𝓝 (shore F)) :=
  Units.isEmbedding_embedProduct.tendsto_nhds_iff.mpr
    (h.plus.tendsto.prodMk_nhds (MulOpposite.continuous_op.continuousAt.tendsto.comp h.minus.tendsto))

theorem exists_cast (F : Sail l ι) : ∃ f, Cast F f := by
  classical
  obtain ⟨m,hm⟩ := exists_entries F.val
  obtain ⟨n,hn⟩ := exists_entries F⁻¹.val
  let ok a := m a * n a = 1 ∧ n a * m a = 1
  have hok : ∀ᶠ a in l, ok a := by
    rw [show (fun a ↦ ok a) = (fun a ↦ m a * n a = 1 ∧ n a * m a = 1) from rfl,
      eventually_and]
    constructor
    · exact (hm.mul hn).rep_iff.mp (by simpa using entries_one)
    · exact (hn.mul hm).rep_iff.mp (by simpa using entries_one)
  refine ⟨fun a ↦ if h : ok a then ⟨_,_,h.1,h.2⟩ else 1, hm.rep_iff.mpr ?_, hn.rep_iff.mpr ?_⟩
  all_goals
    filter_upwards [hok] with a ha
    rw [dite_eq_left ha]
  rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Stem
