module

public import OAI.NumberTheory.Langlands.WD.TensorSpectra
public import OAI.NumberTheory.Langlands.WeilRepresentationWeights

/-!
# Purity: basic properties and stability under operations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W] [IsAlgClosed k]
  {A B : WD k W} {s : Scale k} {w v : ℝ}

/-! ### Basic properties -/

theorem Iso.pureFor_iff (e : A.Iso B) : A.PureFor s w ↔ B.PureFor s w :=
  forall_congr' fun j => (e.gr j).weighs_iff

theorem PureFor.iso (h : A.PureFor s w) (e : A.Iso B) : B.PureFor s w :=
  e.pureFor_iff.mp h

@[simp] theorem pureFor_fss : A.fss.PureFor s w ↔ A.PureFor s w :=
  forall_congr' fun j => by rw [gr_fss, FRep.weighs_fss]

theorem PureFor.fss (h : A.PureFor s w) : A.fss.PureFor s w := pureFor_fss.mpr h

theorem Iso.pureFor_iff_of_fss (h : A.fss.Iso B.fss) :
    A.PureFor s w ↔ B.PureFor s w :=
  pureFor_fss.symm.trans (h.pureFor_iff.trans pureFor_fss)

theorem PureFor.gr (h : A.PureFor s w) (j : ℤ) : (A.gr j).Weighs s (w - j) := h j

theorem PureFor.hasNorm (h : A.PureFor s w) {j : ℤ} {g : W} {x : k}
    (hx : x ∈ (A.gr j).roots g) :
    s.hasNorm x ((q W : ℝ) ^ (deg g * (w - j) / 2)) :=
  (h j).hasNorm (A.openKer_gr j) hx

theorem pureFor_iff {g : W} (hg : deg g ≠ 0) :
    A.PureFor s w ↔ ∀ j x, x ∈ (A.gr j).roots g →
      s.hasNorm x ((q W : ℝ) ^ (deg g * (w - j) / 2)) :=
  forall_congr' fun j => FRep.weighs_iff (A.openKer_gr j) hg

theorem Pure.hasAllNorm (h : A.Pure w) {j : ℤ} {g : W} {x : k}
    (hx : x ∈ (A.gr j).roots g) :
    HasAllNorm x ((q W : ℝ) ^ (deg g * (w - j) / 2)) :=
  h.hasNorm hx

theorem CPure.norm {A : WD ℂ W} (h : A.CPure w) {j : ℤ} {g : W} {x : ℂ}
    (hx : x ∈ (A.gr j).roots g) :
    ‖x‖ = (q W : ℝ) ^ (deg g * (w - j) / 2) :=
  h.hasNorm hx

theorem PureFor.unique (h : A.PureFor s w) (h' : A.PureFor s v)
    (hd : A.r.dim ≠ 0) : w = v := by
  obtain ⟨x, hx⟩ := FRep.exists_mem_roots hd (frob W)
  obtain ⟨j, hx⟩ := A.mem_roots_iff_gr.mp hx
  have he : w - j = v - j := s.unique_weight W (h j x hx) (h' j x hx)
  simpa using he

/-! ### Criterion by tops -/

theorem PureFor.top (h : A.PureFor s w) (m : ℕ) : (A.top m).Weighs s (w - m) :=
  (A.embeds_top m).weighs (by simpa using h m)

theorem pureFor_iff_top :
    A.PureFor s w ↔ ∀ m, (A.top m).Weighs s (w - m) := by
  refine ⟨PureFor.top, fun h j => ?_⟩
  rw [(A.gr_iso A.N_pow_dim j).weighs_iff, FRep.weighs_pi]
  rintro ⟨m, hm⟩
  obtain ⟨_, _, _, hp⟩ := mem_gradeLengths.mp hm
  dsimp only
  rw [FRep.weighs_tateWeil]
  convert h m using 1
  rw [sub_sub]
  have he : (j : ℝ) + 2 * ↑(((m : ℤ) - j)/2) = m := by exact_mod_cast (by omega : j + 2 * ((m - j)/2) = m)
  rw [he]

theorem pureFor_iff_top' {g : W} (hg : deg g ≠ 0) :
    A.PureFor s w ↔ ∀ m x, x ∈ (A.top m).roots g →
      s.hasNorm x ((q W : ℝ) ^ (deg g * (w - m) / 2)) :=
  pureFor_iff_top.trans (forall_congr' fun m => FRep.weighs_iff (A.openKer_top m) hg)

theorem pureFor_model {b : ℕ} (hb : A.N ^ b = 0) :
    (A.model b).PureFor s w ↔ A.PureFor s w :=
  (A.iso_fss_model hb).symm.pureFor_iff_of_fss

variable {X : FRep k W}

@[simp] theorem pureFor_string {hx : X.OpenKer} {m : ℕ} :
    (string X hx m).PureFor s w ↔ X.Weighs s (w - m) := by
  rw [pureFor_iff_top]
  refine ⟨fun h => (h m).iso (top_string ..), fun h n => ?_⟩
  rw [(top_string_ite ..).weighs_iff]
  split
  · subst n; exact h
  · exact FRep.weighs_zero

theorem pureFor_of_N_eq_zero (h : A.N = 0) :
    A.PureFor s w ↔ A.r.Weighs s w := by
  constructor
  · intro hp
    have hg := (hp 0).iso (A.gr_of_N_eq_zero h 0)
    simpa using hg
  · intro hr j
    rw [(A.gr_of_N_eq_zero h j).weighs_iff]
    split
    · subst j; simpa using hr
    · exact FRep.weighs_zero

theorem N_eq_zero_of_weighs (h : A.r.Weighs s w) : A.N = 0 := by
  have := (h.tateWeil 1).subsingleton_hom h (by push_cast; linarith)
  have he : (A.monodromy 1).r = 0 := Subsingleton.elim _ _
  ext x
  have hz : (A.monodromy 1).r x = 0 := by rw [he]; rfl
  simpa only [show (A.monodromy 1).r x = (A.N ^ 1) x by rfl, pow_one] using! hz

theorem pureFor_of_weighs (h : A.r.Weighs s w) : A.PureFor s w :=
  (pureFor_of_N_eq_zero (N_eq_zero_of_weighs h)).mpr h

theorem PureFor.weighs_iff (h : A.PureFor s w) : A.r.Weighs s w ↔ A.N = 0 :=
  ⟨N_eq_zero_of_weighs, fun hn => (pureFor_of_N_eq_zero hn).mp h⟩

@[simp] theorem pureFor_ofZero {hx : X.OpenKer} :
    (ofZero X hx).PureFor s w ↔ X.Weighs s w :=
  pureFor_of_N_eq_zero rfl

@[simp] theorem pureFor_zero : (0 : WD k W).PureFor s w :=
  pureFor_of_weighs FRep.weighs_zero

theorem pureFor_one : (1 : WD k W).PureFor s 0 :=
  pureFor_of_weighs FRep.weighs_one

@[simp] theorem pureFor_one_iff : (1 : WD k W).PureFor s w ↔ w = 0 :=
  (pureFor_of_N_eq_zero rfl).trans FRep.weighs_one_iff

/-! ### Operations -/

variable {ι : Type} [Finite ι] {Z : ι → WD k W}

@[simp] theorem pureFor_prod : (A.prod B).PureFor s w ↔ A.PureFor s w ∧ B.PureFor s w := by
  unfold PureFor
  rw [← forall_and]
  exact forall_congr' fun j => (gr_prod A B j).weighs_iff.trans FRep.weighs_prod

@[simp] theorem pureFor_pi : (pi Z).PureFor s w ↔ ∀ i, (Z i).PureFor s w :=
  (forall_congr' fun j => (gr_pi Z j).weighs_iff.trans FRep.weighs_pi).trans forall_comm

theorem PureFor.prod (h : A.PureFor s w) (h' : B.PureFor s w) :
    (A.prod B).PureFor s w := pureFor_prod.mpr ⟨h, h'⟩

theorem PureFor.pi (h : ∀ i, (Z i).PureFor s w) : (pi Z).PureFor s w := pureFor_pi.mpr h

theorem PureFor.dual (h : A.PureFor s w) : A.dual.PureFor s (-w) := by
  intro j
  rw [(A.gr_dual j).weighs_iff, FRep.weighs_dual]
  convert h (-j) using 1
  push_cast
  ring

@[simp] theorem pureFor_dual : A.dual.PureFor s w ↔ A.PureFor s (-w) :=
  ⟨fun h => h.dual.iso (dual_dual A), fun h => neg_neg w ▸ h.dual⟩

variable {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']

@[simp] theorem pureFor_comp {f : W' →* W} {hf : Compatible f} :
    (A.comp f hf).PureFor s w ↔ A.PureFor s w :=
  forall_congr' fun j => by rw [gr_comp, FRep.weighs_comp (A.openKer_gr _) hf]

theorem PureFor.comp (h : A.PureFor s w) (f : W' →* W) (hf : Compatible f) :
    (A.comp f hf).PureFor s w := pureFor_comp.mpr h

variable {χ : W →* k}

theorem pureFor_line {hχ : IsOpen (χ.ker : Set W)} :
    (line χ hχ).PureFor s w ↔ s.hasNorm (χ (frob W)) (weightNorm W w) :=
  (pureFor_of_N_eq_zero rfl).trans FRep.weighs_line

theorem pureFor_twistChar {hχ : IsOpen (χ.ker : Set W)}
    (h : s.hasNorm (χ (frob W)) (weightNorm W v)) :
    (A.twistChar χ hχ).PureFor s w ↔ A.PureFor s (w - v) :=
  forall_congr' fun j => by rw [gr_twistChar, FRep.weighs_twist h, sub_right_comm]

theorem pureFor_unram {a : kˣ} (h : s.hasNorm a (weightNorm W v)) :
    (A.unram a).PureFor s w ↔ A.PureFor s (w - v) :=
  forall_congr' fun j => by rw [gr_unram, FRep.weighs_unram h, sub_right_comm]

@[simp] theorem pureFor_tate {b : ℤ} : (A.tate b).PureFor s w ↔ A.PureFor s (w - 2 * b) :=
  forall_congr' fun j => by rw [gr_tate, FRep.weighs_tateWeil, sub_right_comm]

theorem PureFor.twistChar (h : A.PureFor s w) (hχ : IsOpen (χ.ker : Set W))
    (h' : s.hasNorm (χ (frob W)) (weightNorm W v)) :
    (A.twistChar χ hχ).PureFor s (w + v) := by
  rwa [pureFor_twistChar h', add_sub_cancel_right]

theorem PureFor.unram (h : A.PureFor s w) {a : kˣ} (h' : s.hasNorm a (weightNorm W v)) :
    (A.unram a).PureFor s (w + v) := by rwa [pureFor_unram h', add_sub_cancel_right]

theorem PureFor.tate (h : A.PureFor s w) (b : ℤ) :
    (A.tate b).PureFor s (w + 2 * b) := by rwa [pureFor_tate, add_sub_cancel_right]

/-! ### Tensor products -/

theorem pureFor_tensor_string_string {Y : FRep k W} {hx : X.OpenKer} {hy : Y.OpenKer}
    {m n : ℕ} :
    ((string X hx m).tensor (string Y hy n)).PureFor s w ↔
      (X.tensor Y).Weighs s (w - m - n) := by
  rw [(tensor_string_string ..).pureFor_iff, pureFor_pi]
  simp only [pureFor_string, FRep.weighs_tateWeil]
  constructor
  · intro h
    simpa [← sub_sub] using h 0
  · intro h i
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_add, Int.cast_natCast, Nat.cast_ofNat]
    convert h using 1
    ring

theorem pureFor_tensor_iff :
    (A.tensor B).PureFor s w ↔
      ∀ m n, ((A.top m).tensor (B.top n)).Weighs s (w - m - n) := by
  have aux {a b} (ha : A.N ^ a = 0) (hb : B.N ^ b = 0) :
      (A.tensor B).PureFor s w ↔
      ∀ (m : Fin a) (n : Fin b),
        ((A.top m).tensor (B.top n)).Weighs s (w - m.val - n.val) := by
    rw [(A.iso_fss_tensorModel B ha hb).pureFor_iff_of_fss]
    simp only [tensorModel, pureFor_pi, pureFor_tensor_string_string]
  constructor
  · intro h m n
    exact (aux (A.N_pow_large (le_max_right (m+1) _)) (B.N_pow_large (le_max_right (n+1) _))).mp h
      ⟨m, by omega⟩ ⟨n, by omega⟩
  · intro h
    exact (aux A.N_pow_dim B.N_pow_dim).mpr fun m n => h m n

theorem PureFor.tensor (h : A.PureFor s w) (h' : B.PureFor s v) :
    (A.tensor B).PureFor s (w + v) := by
  rw [pureFor_tensor_iff]
  intro m n
  convert (h.top m).tensor (h'.top n) using 1
  ring

theorem PureFor.linHom (h : A.PureFor s w) (h' : B.PureFor s v) :
    (A.linHom B).PureFor s (v - w) := by
  rw [sub_eq_add_neg, add_comm]
  exact (h.dual.tensor h').iso (dual_tensor_hom ..)

omit [IsAlgClosed k] in
theorem exists_top (hd : A.r.dim ≠ 0) : ∃ m, (A.top m).dim ≠ 0 := by
  by_contra! h
  exact hd (by simpa [h] using (A.sum_length_dim_top A.N_pow_dim).symm)

theorem pureFor_tensor (h : B.PureFor s v) (hd : B.r.dim ≠ 0) :
    (A.tensor B).PureFor s w ↔ A.PureFor s (w - v) := by
  refine ⟨fun hp => pureFor_iff_top.mpr fun m => ?_,
    fun h' => sub_add_cancel w v ▸ h'.tensor h⟩
  obtain ⟨n, hn⟩ := exists_top hd
  convert (FRep.weighs_tensor (h.top n) hn).mp (pureFor_tensor_iff.mp hp m n) using 1
  ring

namespace Class

/-- Purity of a class. -/
def PureFor (x : Class k W) (s : Scale k) (w : ℝ) : Prop :=
  x.out.PureFor s w

@[simp] theorem pureFor_cl : A.cl.PureFor s w ↔ A.PureFor s w :=
  A.out_cl.pureFor_iff

variable {x y : Class k W}

theorem pureFor_iff : x.PureFor s w ↔ ∀ j, (x.gr j).Weighs s (w - j) := by
  cases x; simp [WD.PureFor]

theorem pureFor_iff_top : x.PureFor s w ↔ ∀ m, (x.top m).Weighs s (w - m) := by
  cases x; simp [WD.pureFor_iff_top]

@[simp] theorem pureFor_zero : (0 : Class k W).PureFor s w := by
  rw [← cl_zero, pureFor_cl]
  exact WD.pureFor_zero

@[simp] theorem pureFor_add : (x + y).PureFor s w ↔ x.PureFor s w ∧ y.PureFor s w := by
  cases x; cases y
  rw [← cl_prod, pureFor_cl, pureFor_cl, pureFor_cl, pureFor_prod]

theorem pureFor_sum {ι : Type*} {S : Finset ι} {z : ι → Class k W} :
    (∑ i ∈ S, z i).PureFor s w ↔ ∀ i ∈ S, (z i).PureFor s w := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert i S hi ih => rw [Finset.sum_insert hi, pureFor_add, ih, Finset.forall_mem_insert]

theorem PureFor.mul (hx : x.PureFor s w) (hy : y.PureFor s v) :
    (x * y).PureFor s (w + v) := by
  rw [← x.cl_out, ← y.cl_out, ← cl_tensor, pureFor_cl]
  exact WD.PureFor.tensor hx hy

@[simp] theorem pureFor_one : (1 : Class k W).PureFor s w ↔ w = 0 := by
  rw [← cl_one, pureFor_cl, pureFor_one_iff]

@[simp] theorem pureFor_dual : x.dual.PureFor s w ↔ x.PureFor s (-w) := by
  cases x
  rw [← cl_dual, pureFor_cl, pureFor_cl, WD.pureFor_dual]

@[simp] theorem pureFor_fss : x.fss.PureFor s w ↔ x.PureFor s w := by
  cases x
  rw [← cl_fss, pureFor_cl, pureFor_cl, WD.pureFor_fss]

@[simp] theorem pureFor_comp {f : W' →* W} {hf : Compatible f} :
    (x.comp f hf).PureFor s w ↔ x.PureFor s w := by
  cases x
  rw [← cl_comp, pureFor_cl, pureFor_cl, WD.pureFor_comp]

theorem pureFor_unram {a : kˣ} (h : s.hasNorm a (weightNorm W v)) :
    (x.unram a).PureFor s w ↔ x.PureFor s (w - v) := by
  cases x
  rw [← cl_unram, pureFor_cl, pureFor_cl, WD.pureFor_unram h]

@[simp] theorem pureFor_tate {b : ℤ} :
    (x.tate b).PureFor s w ↔ x.PureFor s (w - 2 * b) := by
  cases x
  rw [← cl_tate, pureFor_cl, pureFor_cl, WD.pureFor_tate]

end Class
end OAI.NumberTheory.Langlands.WD
