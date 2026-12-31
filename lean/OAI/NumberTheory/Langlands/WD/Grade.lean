module

public import Mathlib.Data.Int.Interval
public import OAI.NumberTheory.Langlands.WD.Filtration
public import OAI.NumberTheory.Langlands.Jordan.Filtration
public import OAI.NumberTheory.Langlands.WD.Endpoints
public import OAI.NumberTheory.Langlands.FRep.SubquotAPI

/-!
# Monodromy grades
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  (D : WD k W) {j : ℤ}

open Function


theorem fil_eq (j : ℤ) : D.fil j = Jordan.fil D.N j := rfl

theorem fil_isMonodromyFiltration : Jordan.IsMonodromyFiltration D.N D.fil :=
  Jordan.fil_isMonodromyFiltration D.nilpotent

theorem fil_high (h : (D.r.dim : ℤ) - 1 ≤ j) : D.fil j = ⊤ :=
  Jordan.fil_high D.N_pow_dim h

theorem fil_low (h : j ≤ -(D.r.dim : ℤ)) : D.fil j = ⊥ :=
  Jordan.fil_low D.N_pow_dim h

@[simp] theorem mem_filSub {x : D} : x ∈ D.filSub j ↔ x ∈ D.fil j := Iff.rfl

theorem filSub_mono : Monotone D.filSub := fun _ _ h => D.monotone_fil h

theorem stable_filSub (j : ℤ) : D.Stable (D.filSub j) :=
  fun _ hx => D.monotone_fil (by omega) (D.N_mem_fil hx)

theorem filSub_high (h : (D.r.dim : ℤ) - 1 ≤ j) : D.filSub j = ⊤ :=
  Subrepresentation.ext (D.fil_high h)

theorem filSub_low (h : j ≤ -(D.r.dim : ℤ)) : D.filSub j = ⊥ :=
  Subrepresentation.ext (D.fil_low h)

theorem kerPow_le_filSub {n : ℕ} (h : (n : ℤ) - 1 ≤ j) : D.kerPow n ≤ D.filSub j :=
  fun _ hx => Jordan.mem_fil_of_pow_eq_zero h hx

/-- Representation on the filtration step. -/
abbrev filRep (j : ℤ) : FRep k W := D.r.sub (D.filSub j)

/-- Projection to grade. -/
def mkGr (j : ℤ) : (D.filRep j).Hom (D.gr j) := D.r.mkSubquot _ _

theorem mkGr_surjective (j : ℤ) : Surjective (D.mkGr j) :=
  D.r.mkSubquot_surjective _ _

@[simp] theorem mkGr_eq_zero (x : D.filRep j) :
    D.mkGr j x = 0 ↔ x.val ∈ D.fil (j - 1) :=
  D.r.mkSubquot_eq_zero _ _ x

theorem mkGr_eq (x y : D.filRep j) :
    D.mkGr j x = D.mkGr j y ↔ x.val - y.val ∈ D.fil (j - 1) := by
  rw [← sub_eq_zero, ← map_sub, mkGr_eq_zero]; rfl

/-- Descend to grade. -/
def liftGr {X : FRep k W} (f : (D.filRep j).Hom X)
    (hf : ∀ x : D.filRep j, x.val ∈ D.fil (j - 1) → f x = 0) : (D.gr j).Hom X :=
  f.liftQ (D.r.subInter _ _) (fun {x} hx => hf x hx)

@[simp] theorem liftGr_apply {X : FRep k W} (f : (D.filRep j).Hom X) (hf)
    (x : D.filRep j) : D.liftGr f hf (D.mkGr j x) = f x := rfl

theorem shortExact_gr (j : ℤ) :
    FRep.ShortExact (D.r.inclusion (D.filSub_mono (show j-1 ≤ j by omega))) (D.mkGr j) :=
  D.r.shortExact_subquot _

theorem ses_gr (j : ℤ) : (D.filRep (j-1)).SES (D.filRep j) (D.gr j) :=
  (D.shortExact_gr j).ses

theorem isSubquotient_gr (j : ℤ) : (D.gr j).IsSubquotient D.r :=
  D.r.isSubquotient_subquot _ _

theorem dim_gr_eq_zero :
    (D.gr j).dim = 0 ↔ D.filSub j = D.filSub (j-1) := by
  have h := (D.ses_gr j).dim
  constructor
  · intro hd
    by_contra ne
    have hl : D.filSub (j-1) < D.filSub j :=
      lt_of_le_of_ne (D.filSub_mono (by omega)) (Ne.symm ne)
    have hv : (D.filRep (j-1)).dim < (D.filRep j).dim := D.r.strictMono_dim_sub hl
    omega
  · intro he
    unfold filRep at h
    rw [he] at h; omega

theorem dim_gr_large (h : (D.r.dim : ℤ) ≤ |j|) : (D.gr j).dim = 0 := by
  rw [dim_gr_eq_zero]
  rcases le_abs.mp h with h | h
  · rw [D.filSub_high (by omega), D.filSub_high (by omega)]
  · rw [D.filSub_low (by omega), D.filSub_low (by omega)]

section
variable {M : Type*} [AddCommMonoid M] (v : FRep k W → M)
  (step : ∀ j, v (D.filRep j) = v (D.filRep (j-1)) + v (D.gr j))
include step

theorem sum_gr_Ioc {a b : ℤ} (h : a ≤ b) :
    v (D.filRep b) = v (D.filRep a) + ∑ j ∈ Finset.Ioc a b, v (D.gr j) := by
  induction b, h using Int.leInduction with
  | base => simp
  | succ b h ih =>
    have e : Finset.Ioc a (b+1) = insert (b+1) (Finset.Ioc a b) := by
      ext; simp; omega
    rw [step (b+1), add_sub_cancel_right, ih, e, Finset.sum_insert (by simp)]
    ac_rfl

/-- Any additive invariant is the sum over grades. -/
theorem sum_gr (bot : v (D.r.sub ⊥) = 0) (top : v (D.r.sub ⊤) = v D.r)
    {a b : ℤ} (ha : D.filSub a = ⊥) (hb : D.filSub b = ⊤) :
    ∑ j ∈ Finset.Ioc a b, v (D.gr j) = v D.r := by
  rcases le_total a b with h | h
  · have he := D.sum_gr_Ioc v step h
    unfold filRep at he
    rw [ha, hb, bot, top, zero_add] at he
    exact he.symm
  · have hz := D.filSub_mono h
    rw [ha, hb] at hz
    rw [← top, bot_unique hz, bot]
    simp [h]

end

theorem sum_dim_gr {a b : ℤ} (ha : a ≤ -(D.r.dim : ℤ)) (hb : (D.r.dim : ℤ)-1 ≤ b) :
    ∑ j ∈ Finset.Ioc a b, (D.gr j).dim = D.r.dim :=
  D.sum_gr FRep.dim (fun j => (D.ses_gr j).dim) (by simp) (by simp)
    (D.filSub_low ha) (D.filSub_high hb)


section Functor

variable {A B C : WD k W}

namespace Hom

theorem mem_fil (f : A.Hom B) {x : A} (hx : x ∈ A.fil j) : f x ∈ B.fil j :=
  Jordan.map_mem_fil f.toLinearMap f.map_N hx

def mapFil (f : A.Hom B) (j : ℤ) : (A.filRep j).Hom (B.filRep j) :=
  f.r.mapSub _ _ (fun _ => f.mem_fil)

@[simp] theorem mapFil_val (f : A.Hom B) (x : A.filRep j) :
    (f.mapFil j x).val = f x.val := rfl

def mapGr (f : A.Hom B) (j : ℤ) : (A.gr j).Hom (B.gr j) :=
  f.r.mapSubquot _ _ _ _ (fun _ => f.mem_fil) (fun _ => f.mem_fil)

@[simp] theorem mapGr_apply (f : A.Hom B) (x : A.filRep j) :
    f.mapGr j (A.mkGr j x) = B.mkGr j (f.mapFil j x) := rfl

theorem mapGr_comp (g : B.Hom C) (f : A.Hom B) (j : ℤ) :
    (g.comp f).mapGr j = (g.mapGr j).comp (f.mapGr j) := by
  refine DFunLike.ext _ _ fun x => ?_
  obtain ⟨x, rfl⟩ := A.mkGr_surjective j x
  rfl

theorem mapGr_id (j : ℤ) : (id D).mapGr j = 1 := by
  refine DFunLike.ext _ _ fun x => ?_
  obtain ⟨x, rfl⟩ := D.mkGr_surjective j x
  rfl

theorem mapGr_add (f g : A.Hom B) (j : ℤ) :
    (f + g).mapGr j = f.mapGr j + g.mapGr j := by
  refine DFunLike.ext _ _ fun x => ?_
  obtain ⟨x, rfl⟩ := A.mkGr_surjective j x
  rw [Representation.IntertwiningMap.coe_add, Pi.add_apply, mapGr_apply, mapGr_apply, mapGr_apply, ← map_add]
  rfl

end Hom

namespace Equiv

theorem mem_fil_iff (e : A.Equiv B) {x : A} : e x ∈ B.fil j ↔ x ∈ A.fil j :=
  Jordan.fil_equiv e.toLinearEquiv e.map_N

theorem mapGr_inv (e : A.Equiv B) (x : A.gr j) :
    e.symm.toHom.mapGr j (e.toHom.mapGr j x) = x := by
  rw [← Representation.IntertwiningMap.comp_apply, ← Hom.mapGr_comp,
    show e.symm.toHom.comp e.toHom = Hom.id A from by ext; simp, Hom.mapGr_id]
  rfl

def mapGr (e : A.Equiv B) (j : ℤ) : (A.gr j).Equiv (B.gr j) :=
  (e.toHom.mapGr j).ofBijective
    ⟨LeftInverse.injective (mapGr_inv e), fun y => ⟨_, mapGr_inv e.symm y⟩⟩

theorem mapGr_apply (e : A.Equiv B) (x : A.gr j) :
    e.mapGr j x = e.toHom.mapGr j x := rfl

end Equiv

theorem Iso.gr (h : A.Iso B) (j : ℤ) : (A.gr j).Iso (B.gr j) :=
  ((Classical.choice h).mapGr j).iso

end Functor


section
variable {K : Type} {G : Type*} [Field K] [Group G] {X Y Z : FRep K G}
  (p : X.Hom Y) (hp : Surjective p) (f : X.Hom Z) (hf : ∀ x, p x = 0 → f x = 0)

/-- Helper: descend an intertwining map through a surjection. -/
def descend (hp : Surjective p) (f : X.Hom Z) (hf : ∀ x, p x = 0 → f x = 0) : Y.Hom Z :=
  (f.liftQ p.ker hf).comp (p.quotEquiv _ rfl hp).symm.toIntertwiningMap

theorem descend_apply (x : X) : descend p hp f hf (p x) = f x := by
  change f.liftQ p.ker hf ((p.quotEquiv _ rfl hp).symm (p x)) = _
  rw [← p.quotEquiv_mk _ rfl hp, Representation.Equiv.symm_apply_apply]
  rfl

end

section Powers

theorem N_pow_mem_fil {x : D} (hx : x ∈ D.fil j) (n : ℕ) :
    (D.N ^ n) x ∈ D.fil (j - 2*n) :=
  Jordan.pow_mem_fil hx n

variable (n : ℕ) {i : ℤ}

def filMonodromy (h : j = i - 2*n) :
    ((D.filRep i).tateWeil n).Hom (D.filRep j) :=
  FRep.Hom.codRestrict ((D.monodromy n).r.comp ((D.r.subtype (D.filSub i)).tateWeil n)) _
    fun x => h.symm ▸ D.N_pow_mem_fil x.property n

/-- Map on grades induced by a power of monodromy. -/
def grMonodromy (h : j = i - 2*n) :
    ((D.gr i).tateWeil n).Hom (D.gr j) :=
  descend ((D.mkGr i).tateWeil n) (D.mkGr_surjective i)
    ((D.mkGr j).comp (D.filMonodromy n h)) fun x hx => (D.mkGr_eq_zero _).mpr (by
      change (D.N ^ n) x.val ∈ D.fil (j-1)
      rw [show j-1 = i-1 - 2*n by omega]
      exact D.N_pow_mem_fil ((D.mkGr_eq_zero x).mp hx) n)

@[simp] theorem grMonodromy_apply (h : j = i - 2*n) (x : D.filRep i) :
    D.grMonodromy n h (D.mkGr i x) = D.mkGr j (D.filMonodromy n h x) :=
  descend_apply ((D.mkGr i).tateWeil n) _ _ _ x

theorem filMonodromy_val (h : j = i - 2*n) (x : D.filRep i) :
    (D.filMonodromy n h x).val = (D.N ^ n) x.val := rfl

theorem grMonodromy_injective (h : j = i - 2*n) (hi : (n : ℤ) ≤ i) :
    Injective (D.grMonodromy n h) := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨x, rfl⟩ := D.mkGr_surjective i x
  rw [grMonodromy_apply, mkGr_eq_zero, filMonodromy_val, show j-1 = i-1 - 2*n by omega]
  exact fun hx => (D.mkGr_eq_zero x).mpr ((Jordan.pow_mem_fil_iff (by omega)).mp hx)

theorem filMonodromy_surjective (h : j = i - 2*n) (hi : i ≤ n) :
    Surjective (D.filMonodromy n h) := by
  subst j
  rintro ⟨y, (hy : y ∈ Jordan.fil D.N _)⟩
  rw [← Jordan.map_fil hi] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨⟨x, hx⟩, rfl⟩

theorem grMonodromy_surjective (h : j = i - 2*n) (hi : i ≤ n) :
    Surjective (D.grMonodromy n h) := by
  intro y
  obtain ⟨y, rfl⟩ := D.mkGr_surjective _ y
  obtain ⟨x, rfl⟩ := D.filMonodromy_surjective n h hi y
  exact ⟨_, grMonodromy_apply D n h x⟩

def grOpposite : ((D.gr n).tateWeil n).Equiv (D.gr (-n)) :=
  (D.grMonodromy n (by omega)).ofBijective
    ⟨D.grMonodromy_injective n _ le_rfl, D.grMonodromy_surjective n _ le_rfl⟩

end Powers

theorem gr_neg (j : ℤ) : (D.gr (-j)).Iso ((D.gr j).tateWeil j) := by
  rcases le_total 0 j with hj | hj
  · lift j to ℕ using hj
    exact (D.grOpposite j).iso.symm
  · let n := (-j).toNat
    rw [show j = -n by omega, neg_neg]
    simpa using (D.grOpposite n).iso.tateWeil (-n)

@[simp] theorem dim_gr_neg (j : ℤ) : (D.gr (-j)).dim = (D.gr j).dim :=
  (D.gr_neg j).dim

end OAI.NumberTheory.Langlands.WD
