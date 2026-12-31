module

public import OAI.NumberTheory.Langlands.WDPurity
public import OAI.NumberTheory.Langlands.WDRoots
public import OAI.NumberTheory.Langlands.WDTate
public import OAI.NumberTheory.Langlands.FRep.FssWeil
public import OAI.NumberTheory.Langlands.FRep.Order
public import OAI.NumberTheory.Langlands.FRep.RootsClass
public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic

/-!
# Weights for Weil representations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open Extensions

open WeilDegree

variable {k W : Type} [Field k]
  [Group W] [TopologicalSpace W] [WeilDegree W] [IsAlgClosed k]
  {X Y Z : FRep k W} {s : Scale k} {w v : ℝ}

/-! ### Formal properties -/

theorem Iso.weighs_iff (h : X.Iso Y) : X.Weighs s w ↔ Y.Weighs s w := by
  unfold Weighs
  rw [h.roots]

theorem Weighs.iso (h : X.Weighs s w) (e : X.Iso Y) : Y.Weighs s w := e.weighs_iff.mp h

theorem Weighs.unique (h : X.Weighs s w) (h' : X.Weighs s v)
    (hd : X.dim ≠ 0) : w = v := by
  obtain ⟨x, hx⟩ := exists_mem_roots hd (frob W)
  exact s.unique_weight W (h x hx) (h' x hx)

theorem Weighs.disjoint (h : X.Weighs s w) (h' : Y.Weighs s v) (hne : w ≠ v) :
    Disjoint (X.roots (frob W)) (Y.roots (frob W)) :=
  Multiset.disjoint_left.mpr fun {x} hx hy => hne (s.unique_weight W (h x hx) (h' x hy))

theorem Weighs.subsingleton_hom (h : X.Weighs s w) (h' : Y.Weighs s v) (hne : w ≠ v) :
    Subsingleton (X.Hom Y) :=
  subsingleton_hom_of_disjoint (h.disjoint h' hne)

theorem IsSubquotient.weighs (e : X.IsSubquotient Y) (h : Y.Weighs s w) : X.Weighs s w :=
  fun x hx => h x (Multiset.mem_of_le (e.roots_le _) hx)

theorem Embeds.weighs (e : X.Embeds Y) (h : Y.Weighs s w) : X.Weighs s w :=
  e.isSubquotient.weighs h

@[simp] theorem weighs_zero : (0 : FRep k W).Weighs s w := by simp [Weighs]

theorem SES.weighs_iff (e : X.SES Y Z) :
    Y.Weighs s w ↔ X.Weighs s w ∧ Z.Weighs s w := by
  simp only [Weighs, e.roots, Multiset.mem_add, or_imp, forall_and]

variable {ι : Type} [Finite ι] {A : ι → FRep k W}

@[simp] theorem weighs_prod :
    (X.prod Y).Weighs s w ↔ X.Weighs s w ∧ Y.Weighs s w := by
  simp only [Weighs, roots_prod, Multiset.mem_add, or_imp, forall_and]

@[simp] theorem weighs_pi :
    (pi A).Weighs s w ↔ ∀ i, (A i).Weighs s w := by
  let := Fintype.ofFinite ι
  simp only [Weighs, roots_pi, Multiset.mem_sum, Finset.mem_univ, true_and,
    forall_exists_index]
  exact forall_comm

theorem Weighs.prod (h : X.Weighs s w) (h' : Y.Weighs s w) :
    (X.prod Y).Weighs s w := weighs_prod.mpr ⟨h, h'⟩

theorem Weighs.pi (h : ∀ i, (A i).Weighs s w) :
    (pi A).Weighs s w := weighs_pi.mpr h

theorem Weighs.sub (h : X.Weighs s w) (S : X.Subrep) : (X.sub S).Weighs s w :=
  (X.embeds_sub S).weighs h

theorem Weighs.quot (h : X.Weighs s w) (S : X.Subrep) : (X.quot S).Weighs s w :=
  ((X.ses_sub_quot S).weighs_iff.mp h).2

@[simp] theorem weighs_fss [CharZero k] (h : X.OpenKer) :
    (X.fss h).Weighs s w ↔ X.Weighs s w := by rw [Weighs, roots_fss]; rfl

/-! ### Frobenius independence and restriction -/

theorem Weighs.hasNorm (h : X.Weighs s w) (ho : X.OpenKer) {g : W} {x : k}
    (hx : x ∈ X.roots g) :
    s.hasNorm x ((q W : ℝ) ^ (deg g * w / 2)) := by
  obtain ⟨y, hy, he⟩ := ho.exists_root_weight hx (t := frob W) (by simp)
  apply he
  simpa only [deg_frob, Int.cast_one, one_mul] using! h y hy

theorem weighs_iff (ho : X.OpenKer) {g : W} (hg : deg g ≠ 0) :
    X.Weighs s w ↔ ∀ x ∈ X.roots g, s.hasNorm x ((q W : ℝ) ^ (deg g * w / 2)) := by
  refine ⟨fun h _ => h.hasNorm ho, fun h x hx => ?_⟩
  obtain ⟨y, hy, he⟩ := ho.exists_root_weight hx hg
  simpa only [deg_frob, Int.cast_one, one_mul] using! he s w (h y hy)

variable {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']
  {f : W' →* W}

theorem weighs_comp (ho : X.OpenKer) (hf : Compatible f) :
    (X.comp f).Weighs s w ↔ X.Weighs s w := by
  have hg : 0 < deg (f (frob W')) := (hf.deg_pos _).mpr (by simp)
  rw [weighs_iff ho hg.ne']
  change (∀ x ∈ _, s.hasNorm x (weightNorm W' w)) ↔ _
  rw [hf.weightNorm_eq, hf.deg_eq, deg_frob, mul_one, Int.cast_natCast]
  rfl

theorem Weighs.comp (h : X.Weighs s w) (ho : X.OpenKer) (hf : Compatible f) :
    (X.comp f).Weighs s w := (weighs_comp ho hf).mpr h

/-! ### Multiplicative structure -/

theorem Weighs.tensor (h : X.Weighs s w) (h' : Y.Weighs s v) :
    (X.tensor Y).Weighs s (w + v) := by
  intro x hx
  rw [roots_tensor, Multiset.mem_tensor] at hx
  obtain ⟨x, hx, y, hy, rfl⟩ := hx
  change s.hasNorm _ (weightNorm W (w + v))
  rw [weightNorm_add]
  exact s.mul (h x hx) (h' y hy)

theorem Weighs.dual (h : X.Weighs s w) : X.dual.Weighs s (-w) := by
  intro x hx
  rw [roots_dual, Multiset.mem_map] at hx
  obtain ⟨x, hx, rfl⟩ := hx
  change s.hasNorm _ (weightNorm W (-w))
  rw [weightNorm_neg]
  exact s.inv (h x hx)

@[simp] theorem weighs_dual :
    X.dual.Weighs s w ↔ X.Weighs s (-w) :=
  ⟨fun h => h.dual.iso (dual_dual _), fun h => neg_neg w ▸ h.dual⟩

theorem Weighs.linHom (h : X.Weighs s w) (h' : Y.Weighs s v) :
    (X.linHom Y).Weighs s (v - w) := by
  rw [sub_eq_add_neg, add_comm]
  exact (h.dual.tensor h').iso (dual_tensor_hom ..)

theorem weighs_one : (1 : FRep k W).Weighs s 0 := by simp [Weighs, s.one]

@[simp] theorem weighs_one_iff : (1 : FRep k W).Weighs s w ↔ w = 0 :=
  ⟨fun h => h.unique weighs_one (by simp), fun h => h.symm ▸ weighs_one⟩

/-- Cancel one weighted tensor factor of positive dimension. -/
theorem weighs_tensor (h : Y.Weighs s v) (hd : Y.dim ≠ 0) :
    (X.tensor Y).Weighs s w ↔ X.Weighs s (w - v) := by
  refine ⟨?_, fun h' => sub_add_cancel w v ▸ h'.tensor h⟩
  intro h' x hx
  obtain ⟨y, hy⟩ := exists_mem_roots hd (frob W)
  have hn : y ≠ 0 := by rintro rfl; exact Y.zero_notMem_roots _ hy
  have ha : s.hasNorm (x * y) (weightNorm W w) :=
    h' (x * y) (by rw [roots_tensor, Multiset.mem_tensor]; exact ⟨x, hx, y, hy, rfl⟩)
  change s.hasNorm _ (weightNorm W (w - v))
  rw [weightNorm_sub, div_eq_mul_inv, ← mul_inv_cancel_right₀ hn x]
  exact s.mul ha (s.inv (h y hy))

theorem weighs_line {χ : W →* k} :
    (line χ).Weighs s w ↔ s.hasNorm (χ (frob W)) (weightNorm W w) := by
  simp [Weighs, weightNorm]

theorem weighs_twist {χ : W →* k} (h : s.hasNorm (χ (frob W)) (weightNorm W v)) :
    (X.twist χ).Weighs s w ↔ X.Weighs s (w - v) := by
  rw [← (line_tensor X χ).weighs_iff, (tensor_comm ..).weighs_iff]
  exact weighs_tensor (weighs_line.mpr h) (by simp)

theorem Weighs.twist (h : X.Weighs s w)
    {χ : W →* k} (h' : s.hasNorm (χ (frob W)) (weightNorm W v)) :
    (X.twist χ).Weighs s (w + v) := by
  rwa [weighs_twist h', add_sub_cancel_right]

theorem weighs_unram {a : kˣ} (h : s.hasNorm a (weightNorm W v)) :
    (X.unram a).Weighs s w ↔ X.Weighs s (w - v) :=
  weighs_twist (by simpa)

theorem Weighs.unram (h : X.Weighs s w) {a : kˣ} (h' : s.hasNorm a (weightNorm W v)) :
    (X.unram a).Weighs s (w + v) := by
  rwa [weighs_unram h', add_sub_cancel_right]

@[simp] theorem weighs_tateWeil [CharZero k] (b : ℤ) :
    (X.tateWeil b).Weighs s w ↔ X.Weighs s (w - 2 * b) :=
  weighs_unram (by rw [Units.val_zpow_eq_zpow_val]; exact s.weightNorm_q W b)

theorem Weighs.tateWeil [CharZero k] (h : X.Weighs s w) (b : ℤ) :
    (X.tateWeil b).Weighs s (w + 2 * b) := by
  rwa [weighs_tateWeil, add_sub_cancel_right]

end OAI.NumberTheory.Langlands.FRep

namespace OAI.NumberTheory.Langlands.Scale

open WeilDegree

variable {k ι : Type*} [Field k] (s : Scale k)

theorem prod {S : Finset ι} {x : ι → k} {a : ι → ℝ}
    (h : ∀ i ∈ S, s.hasNorm (x i) (a i)) :
    s.hasNorm (∏ i ∈ S, x i) (∏ i ∈ S, a i) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using s.one
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact s.mul (h _ (Finset.mem_insert_self ..))
      (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

theorem multiset_prod_const {m : Multiset k} {r : ℝ} (h : ∀ x ∈ m, s.hasNorm x r) :
    s.hasNorm m.prod (r ^ m.card) := by
  induction m using Multiset.induction with
  | empty => simpa using s.one
  | @cons x m ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact s.mul (h _ (Multiset.mem_cons_self ..))
      (ih fun _ hy => h _ (Multiset.mem_cons.mpr (.inr hy)))

end OAI.NumberTheory.Langlands.Scale

namespace OAI.NumberTheory.Langlands.FRep

open WeilDegree

variable {k W : Type} [Field k] [IsAlgClosed k] {s : Scale k}

theorem hasNorm_det_of_roots {G : Type*} [Group G] {X : FRep k G} {g : G} {r : ℝ}
    (h : ∀ x ∈ X.roots g, s.hasNorm x r) :
    s.hasNorm (X.det g) (r ^ X.dim) := by
  simpa using s.multiset_prod_const h

variable [Group W] [TopologicalSpace W] [WeilDegree W]
  {X : FRep k W} {w v : ℝ}

theorem Weighs.det (h : X.Weighs s w) (ho : X.OpenKer) (g : W) :
    s.hasNorm (X.det g) (weightNorm W (X.dim * (deg g * w))) := by
  rw [weightNorm_natCast_mul]
  exact hasNorm_det_of_roots fun _ => h.hasNorm ho

namespace Class

/-- Weight for a class of Weil representations. -/
def Weighs (x : Class k W) (s : Scale k) (w : ℝ) : Prop :=
  x.out.Weighs s w

@[simp] theorem weighs_cl : X.cl.Weighs s w ↔ X.Weighs s w :=
  X.out_cl.weighs_iff

variable {x y : Class k W}

theorem weighs_iff : x.Weighs s w ↔
    ∀ z ∈ x.roots (frob W), s.hasNorm z (weightNorm W w) := Iff.rfl

@[simp] theorem weighs_add : (x + y).Weighs s w ↔ x.Weighs s w ∧ y.Weighs s w := by
  simp only [weighs_iff, roots_add, Multiset.mem_add, or_imp, forall_and]

@[simp] theorem weighs_zero : (0 : Class k W).Weighs s w := by simp [weighs_iff]

theorem Weighs.mul (hx : x.Weighs s w) (hy : y.Weighs s v) : (x * y).Weighs s (w + v) := by
  rw [← x.cl_out, ← y.cl_out, ← cl_tensor, weighs_cl]
  exact FRep.Weighs.tensor hx hy

@[simp] theorem weighs_one : (1 : Class k W).Weighs s w ↔ w = 0 := by
  rw [← cl_one, weighs_cl, weighs_one_iff]

@[simp] theorem weighs_dual : x.dual.Weighs s w ↔ x.Weighs s (-w) := by
  cases x
  rw [← cl_dual, weighs_cl, weighs_cl, FRep.weighs_dual]

theorem weighs_sum {ι : Type*} {S : Finset ι} {z : ι → Class k W} :
    (∑ i ∈ S, z i).Weighs s w ↔ ∀ i ∈ S, (z i).Weighs s w := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, weighs_add, ih, Finset.forall_mem_insert]

end Class
end OAI.NumberTheory.Langlands.FRep
