module

public import OAI.NumberTheory.Langlands.WD.Grade
public import OAI.NumberTheory.Langlands.Jordan.Count

/-!
# Primitive quotients
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  (D : WD k W) {m n : ℕ}

open Function

abbrev kerPowRep (n : ℕ) : FRep k W := D.r.sub (D.kerPow n)

abbrev coinvFilRep (n : ℕ) : FRep k W := D.coinv.sub (D.coinvFil n)

theorem mem_coinvFil {x : D.coinv} :
    x ∈ D.coinvFil n ↔ ∃ y ∈ D.kerPow n, D.coinvProjection y = x := Iff.rfl

theorem coinvFil_mono : Monotone D.coinvFil := by
  intro m n h x hx
  obtain ⟨y, hy, rfl⟩ := D.mem_coinvFil.mp hx
  exact ⟨_, D.kerPow_mono h hy, rfl⟩

@[simp] theorem coinvFil_zero : D.coinvFil 0 = ⊥ := by
  apply SetLike.ext
  intro x
  simp [mem_coinvFil, eq_comm]

theorem coinvFil_eq_top (h : D.N ^ n = 0) : D.coinvFil n = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := D.coinvProjection_surjective x
  exact D.mem_coinvFil.mpr ⟨_, by rw [mem_kerPow, h]; rfl, rfl⟩

@[simp] theorem coinvFil_dim : D.coinvFil D.r.dim = ⊤ :=
  D.coinvFil_eq_top D.N_pow_dim

theorem N_pow_large (h : D.r.dim ≤ n) : D.N ^ n = 0 :=
  pow_eq_zero_of_le h D.N_pow_dim

theorem coinvFil_high (h : D.r.dim ≤ n) : D.coinvFil n = ⊤ :=
  D.coinvFil_eq_top (D.N_pow_large h)

theorem coinvFil_of_fil {x : D} (hx : x ∈ D.fil (n-1)) :
    D.coinvProjection x ∈ D.coinvFil n := by
  suffices D.fil (n-1) ≤ (D.coinvFil n).toSubmodule.comap D.coinvProjection.toLinearMap
    from this hx
  refine D.fil_le_iff.mpr fun m i h y hy => ?_
  change D.coinvProjection ((D.N ^ i) y) ∈ D.coinvFil n
  cases i with
  | zero =>
    rw [pow_zero, Module.End.one_apply]
    exact ⟨_, D.kerPow_mono (show m+1 ≤ n by omega) hy, rfl⟩
  | succ i =>
    rw [pow_succ', Module.End.mul_apply, coinvProjection_N]
    exact (D.coinvFil n).toSubmodule.zero_mem

/-- Projection of the monodromy filtration to cokernel. -/
theorem map_fil_coinv (n : ℕ) :
    (D.fil (n-1)).map D.coinvProjection.toLinearMap = (D.coinvFil n).toSubmodule := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩; exact D.coinvFil_of_fil hx
  · rintro _ ⟨x, hx, rfl⟩; exact ⟨_, D.kerPow_le_filSub le_rfl hx, rfl⟩


def toCoinvFil (n : ℕ) : (D.kerPowRep n).Hom (D.coinvFilRep n) :=
  D.coinvProjection.mapSub _ _ (fun _ hx => ⟨_, hx, rfl⟩)

@[simp] theorem toCoinvFil_val (x : D.kerPowRep n) :
    (D.toCoinvFil n x).val = D.coinvProjection x.val := rfl

theorem toCoinvFil_surjective (n : ℕ) : Surjective (D.toCoinvFil n) := by
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

def projTop (m : ℕ) : (D.coinvFilRep (m+1)).Hom (D.top m) :=
  D.coinv.mkSubquot _ _

theorem projTop_surjective (m : ℕ) : Surjective (D.projTop m) :=
  D.coinv.mkSubquot_surjective _ _

@[simp] theorem projTop_eq_zero (x : D.coinvFilRep (m+1)) :
    D.projTop m x = 0 ↔ x.val ∈ D.coinvFil m :=
  D.coinv.mkSubquot_eq_zero ..

theorem shortExact_top (m : ℕ) :
    FRep.ShortExact (D.coinv.inclusion (D.coinvFil_mono m.le_succ)) (D.projTop m) :=
  D.coinv.shortExact_subquot _

theorem ses_top (m : ℕ) :
    (D.coinvFilRep m).SES (D.coinvFilRep (m+1)) (D.top m) :=
  (D.shortExact_top m).ses

theorem isSubquotient_top (m : ℕ) : (D.top m).IsSubquotient D.coinv :=
  D.coinv.isSubquotient_subquot _ _

/-- Projection from potential heads, onto the primitive quotient. -/
def mkTop (m : ℕ) : (D.kerPowRep (m+1)).Hom (D.top m) :=
  (D.projTop m).comp (D.toCoinvFil _)

theorem mkTop_surjective (m : ℕ) : Surjective (D.mkTop m) :=
  (D.projTop_surjective m).comp (D.toCoinvFil_surjective _)

theorem projTop_toCoinvFil (x : D.kerPowRep (m+1)) :
    D.projTop m (D.toCoinvFil _ x) = D.mkTop m x := rfl

theorem mkTop_eq_zero_iff_coinvFil (x : D.kerPowRep (m+1)) :
    D.mkTop m x = 0 ↔ D.coinvProjection x.val ∈ D.coinvFil m :=
  D.projTop_eq_zero (D.toCoinvFil _ x)

theorem mkTop_eq_zero_iff (x : D.kerPowRep (m+1)) :
    D.mkTop m x = 0 ↔ ∃ y ∈ D.kerPow (m+2), x.val - D.N y ∈ D.kerPow m :=
  Jordan.projHead_eq_zero D.N m x

theorem mkTop_eq_zero (x : D.kerPowRep (m+1)) :
    D.mkTop m x = 0 ↔ x.val ∈ D.fil (m-1) := by
  refine ⟨fun hx => ?_, fun hx => (D.mkTop_eq_zero_iff_coinvFil x).mpr
    (D.coinvFil_of_fil hx)⟩
  obtain ⟨y, hy, hd⟩ := (D.mkTop_eq_zero_iff x).mp hx
  rw [← sub_add_cancel x.val (D.N y)]
  exact add_mem (show _ ∈ D.fil (m-1) from D.kerPow_le_filSub le_rfl hd)
    (D.monotone_fil (by omega) (D.N_mem_fil (D.kerPow_le_filSub le_rfl hy)))


section Dimension

theorem dim_top (m : ℕ) : (D.top m).dim = Jordan.count D.N 0 m := by
  rw [Jordan.count_eq, zero_smul, sub_zero]; rfl

theorem dim_top_eq_zero :
    (D.top m).dim = 0 ↔ D.coinvFil (m+1) = D.coinvFil m := by
  have h := (D.ses_top m).dim
  constructor
  · intro hd
    by_contra ne
    have hl : D.coinvFil m < D.coinvFil (m+1) :=
      lt_of_le_of_ne (D.coinvFil_mono m.le_succ) (Ne.symm ne)
    have hv : (D.coinvFilRep m).dim < (D.coinvFilRep (m+1)).dim :=
      D.coinv.strictMono_dim_sub hl
    omega
  · intro he
    unfold coinvFilRep at h
    rw [he] at h; omega

theorem dim_top_of_pow (h : D.N ^ m = 0) : (D.top m).dim = 0 := by
  rw [dim_top_eq_zero, D.coinvFil_eq_top h, D.coinvFil_eq_top
    (pow_eq_zero_of_le m.le_succ h)]

theorem dim_top_large (h : D.r.dim ≤ m) : (D.top m).dim = 0 :=
  D.dim_top_of_pow (D.N_pow_large h)

theorem kerPow_eq_top : D.kerPow n = ⊤ ↔ D.N ^ n = 0 := by
  rw [Subrepresentation.ext_iff]
  exact LinearMap.ker_eq_top

theorem sum_length_dim_top (h : D.N ^ n = 0) :
    ∑ m : Fin n, (m.val + 1) * (D.top m).dim = D.r.dim := by
  have hk : Jordan.K D.N n = ⊤ := LinearMap.ker_eq_top.mpr h
  exact (Jordan.sum_dim_head D.N (hk ▸ le_top)).trans (by rw [hk, finrank_top]; rfl)

theorem sum_top {M : Type*} [AddCommMonoid M] (v : FRep k W → M)
    (step : ∀ m, v (D.coinvFilRep (m+1)) = v (D.coinvFilRep m) + v (D.top m))
    (bot : v (D.coinv.sub ⊥) = 0) (top : v (D.coinv.sub ⊤) = v D.coinv)
    (h : D.N ^ n = 0) :
    ∑ m : Fin n, v (D.top m) = v D.coinv := by
  have aux (i : ℕ) : ∑ m ∈ Finset.range i, v (D.top m) = v (D.coinvFilRep i) := by
    induction i with
    | zero => simp [coinvFilRep, bot]
    | succ i ih => rw [Finset.sum_range_succ, ih, step i]
  rw [Fin.sum_univ_eq_sum_range (fun m => v (D.top m)), aux,
    coinvFilRep, D.coinvFil_eq_top h, top]

theorem sum_dim_top (h : D.N ^ n = 0) :
    ∑ m : Fin n, (D.top m).dim = D.coinv.dim :=
  D.sum_top FRep.dim (fun m => (D.ses_top m).dim) (by simp) (by simp) h

end Dimension

/-- If a stable subspace spans primitive quotients then it is everything. -/
theorem span_top (hn : D.N ^ n = 0) (S : Submodule k D)
    (hs : ∀ x ∈ S, D.N x ∈ S)
    (h : ∀ m < n, ∀ y, ∃ x : D.kerPowRep (m+1), x.val ∈ S ∧ D.mkTop m x = y) :
    S = ⊤ := by
  have hk : Jordan.K D.N n = ⊤ := LinearMap.ker_eq_top.mpr hn
  apply top_unique
  rw [← hk]
  exact Jordan.span_heads D.N (hk ▸ le_top) S hs h

theorem N_pow_eq_zero_iff : D.N ^ n = 0 ↔ ∀ m, n ≤ m → (D.top m).dim = 0 := by
  constructor
  · exact fun h _ hm => D.dim_top_of_pow (pow_eq_zero_of_le hm h)
  intro h
  have hk : LinearMap.ker (D.N ^ n) = ⊤ := by
    refine D.span_top D.N_pow_dim _ (D.stable_kerPow n) fun m _ y => ?_
    rcases lt_or_ge m n with hm | hm
    · obtain ⟨x, rfl⟩ := D.mkTop_surjective m y
      exact ⟨x, D.kerPow_mono hm x.property, rfl⟩
    · have := (D.top m).dim_eq_zero_iff.mp (h m hm)
      exact ⟨0, (LinearMap.ker _).zero_mem, Subsingleton.elim ..⟩
  exact LinearMap.ker_eq_top.mp hk

theorem coinvFil_eq_top_iff : D.coinvFil n = ⊤ ↔ D.N ^ n = 0 := by
  refine ⟨fun h => D.N_pow_eq_zero_iff.mpr fun m hm => ?_, D.coinvFil_eq_top⟩
  have aux (b : ℕ) (hb : n ≤ b) : D.coinvFil b = ⊤ :=
    top_unique (h ▸ D.coinvFil_mono hb)
  rw [D.dim_top_eq_zero, aux _ hm, aux _ (by omega)]


section Functor

variable {A B C : WD k W}

namespace Hom

def mapKerPow (f : A.Hom B) (n : ℕ) : (A.kerPowRep n).Hom (B.kerPowRep n) :=
  f.r.mapSub _ _ (fun _ => f.mem_kerPow)

@[simp] theorem mapKerPow_val (f : A.Hom B) (x : A.kerPowRep n) :
    (f.mapKerPow n x).val = f x.val := rfl

theorem mem_coinvFil (f : A.Hom B) {x : A.coinv} (hx : x ∈ A.coinvFil n) :
    f.mapCoinv x ∈ B.coinvFil n := by
  obtain ⟨y, hy, rfl⟩ := A.mem_coinvFil.mp hx
  rw [mapCoinv_apply]
  exact ⟨_, f.mem_kerPow hy, rfl⟩

def mapTop (f : A.Hom B) (m : ℕ) : (A.top m).Hom (B.top m) :=
  f.mapCoinv.mapSubquot _ _ _ _ (fun _ => f.mem_coinvFil) (fun _ => f.mem_coinvFil)

@[simp] theorem mapTop_apply (f : A.Hom B) (x : A.kerPowRep (m+1)) :
    f.mapTop m (A.mkTop m x) = B.mkTop m (f.mapKerPow _ x) := rfl

theorem mapTop_comp (g : B.Hom C) (f : A.Hom B) (m : ℕ) :
    (g.comp f).mapTop m = (g.mapTop m).comp (f.mapTop m) := by
  refine DFunLike.ext _ _ fun x => ?_
  obtain ⟨x, rfl⟩ := A.mkTop_surjective m x
  rfl

theorem mapTop_id (m : ℕ) : (id D).mapTop m = 1 := by
  refine DFunLike.ext _ _ fun x => ?_
  obtain ⟨x, rfl⟩ := D.mkTop_surjective m x
  rfl

theorem mapTop_add (f g : A.Hom B) (m : ℕ) :
    (f + g).mapTop m = f.mapTop m + g.mapTop m := by
  refine DFunLike.ext _ _ fun x => ?_
  obtain ⟨x, rfl⟩ := A.mkTop_surjective m x
  rw [Representation.IntertwiningMap.coe_add, Pi.add_apply, mapTop_apply, mapTop_apply, mapTop_apply, ← map_add]
  rfl

end Hom

namespace Equiv

theorem mapTop_inv (e : A.Equiv B) (x : A.top m) :
    e.symm.toHom.mapTop m (e.toHom.mapTop m x) = x := by
  rw [← Representation.IntertwiningMap.comp_apply, ← Hom.mapTop_comp,
    show e.symm.toHom.comp e.toHom = Hom.id A from by ext; simp, Hom.mapTop_id]
  rfl

def mapTop (e : A.Equiv B) (m : ℕ) : (A.top m).Equiv (B.top m) :=
  (e.toHom.mapTop m).ofBijective
    ⟨LeftInverse.injective (mapTop_inv e), fun y => ⟨_, mapTop_inv e.symm y⟩⟩

theorem mapTop_apply (e : A.Equiv B) (x : A.top m) :
    e.mapTop m x = e.toHom.mapTop m x := rfl

end Equiv

theorem Iso.top (h : A.Iso B) (m : ℕ) : (A.top m).Iso (B.top m) :=
  ((Classical.choice h).mapTop m).iso


theorem dim_of_top (h : ∀ m, (A.top m).dim = (B.top m).dim) : A.r.dim = B.r.dim := by
  refine (A.sum_length_dim_top (A.N_pow_large (le_max_left _ B.r.dim))).symm.trans
    (Eq.trans ?_ (B.sum_length_dim_top (B.N_pow_large (le_max_right A.r.dim _))))
  simp_rw [h]

theorem Hom.surjective_of_span (f : A.Hom B) (hn : B.N ^ n = 0)
    (h : ∀ m < n, ∀ y, ∃ x : B.kerPowRep (m+1), x.val ∈ Set.range f ∧ B.mkTop m x = y) :
    Surjective f :=
  LinearMap.range_eq_top.mp (B.span_top hn (LinearMap.range f.toLinearMap) f.stable_range h)

theorem Hom.surjective_of_mapTop (f : A.Hom B) (h : ∀ m, Surjective (f.mapTop m)) :
    Surjective f := by
  refine f.surjective_of_span B.N_pow_dim fun m _ y => ?_
  obtain ⟨x, rfl⟩ := h m y
  obtain ⟨x, rfl⟩ := A.mkTop_surjective m x
  exact ⟨f.mapKerPow _ x, ⟨x.val, rfl⟩, (f.mapTop_apply x).symm⟩

theorem Hom.bijective_iff_mapTop (f : A.Hom B) :
    Bijective f ↔ ∀ m, Bijective (f.mapTop m) := by
  constructor
  · intro h m
    exact EquivLike.bijective ((Equiv.ofBijective f h).mapTop m)
  · intro h
    exact f.bijective_of_surjective (f.surjective_of_mapTop fun m => (h m).2)
      (dim_of_top (fun m => FRep.Iso.dim ⟨(f.mapTop m).ofBijective (h m)⟩)).le

end Functor

end OAI.NumberTheory.Langlands.WD
