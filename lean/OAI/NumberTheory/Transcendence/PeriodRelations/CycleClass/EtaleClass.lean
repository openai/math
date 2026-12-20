module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Etale
public import OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport.Basic
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Cohomology
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.PrimeCycle


@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations

/-! ### Symbols -/

namespace EtaleSupport

variable {X Y : Scheme.{0}} {r n : ℕ} {S : Set X}

def locus (f : Fin r → Γ(X, ⊤)) : Set X := ⋂ i, van (f i)

lemma locus_closed (f : Fin r → Γ(X, ⊤)) : IsClosed (locus f) :=
  isClosed_iInter (fun _ => van_closed _)

lemma locus_map (f : Fin r → Γ(X, ⊤)) (g : Y ⟶ X) :
    locus (fun i => g.appTop (f i)) = g ⁻¹' locus f := by
  simp [locus, van_map, Set.preimage_iInter]

lemma locus_zero (f : Fin 0 → Γ(X, ⊤)) : locus f = Set.univ := by simp [locus]

lemma locus_succ (f : Fin (r+1) → Γ(X, ⊤)) :
    locus f = locus (fun i => f i.castSucc) ∩ van (f (Fin.last r)) := by
  ext x
  simp only [locus, Set.mem_iInter, Set.mem_inter_iff]
  exact ⟨fun h => ⟨fun _ => h _, h _⟩,
    fun h => Fin.lastCases h.2 h.1⟩

variable (z : KummerRoot.On n X)

/-- Product of the supported classes of equations
(boundary of Kummer). -/
def symbol : {r : ℕ} → {S : Set X} → (f : Fin r → Γ(X, ⊤)) → locus f ⊆ S →
    H (ZMod n) S (2*r)
  | 0, _, f, h =>
      full (Set.univ_subset_iff.mp ((locus_zero f).ge.trans h)) (Et.constClass X 1)
  | r+1, _, f, h =>
      cup (by omega) ((locus_succ f).ge.trans h)
        (symbol (fun i => f i.castSucc) .rfl) (eqn z (f (Fin.last r)) .rfl)

lemma symbol_zero (f : Fin 0 → Γ(X, ⊤)) (h : locus f ⊆ S) :
    symbol z f h =
      full (Set.univ_subset_iff.mp ((locus_zero f).ge.trans h)) (Et.constClass X 1) := by
  rw [symbol]

lemma symbol_succ (f : Fin (r+1) → Γ(X, ⊤)) (h : locus f ⊆ S) :
    symbol z f h = cup (by omega) ((locus_succ f).ge.trans h)
      (symbol z (fun i => f i.castSucc) .rfl) (eqn z (f (Fin.last r)) .rfl) := by
  rw [symbol]

lemma incl_symbol (f : Fin r → Γ(X, ⊤)) (h : locus f ⊆ S)
    {T : Set X} (ht : S ⊆ T) :
    incl ht (symbol z f h) = symbol z f (h.trans ht) := by
  cases r with
  | zero =>
    have e : S = Set.univ := Set.univ_subset_iff.mp ((locus_zero f).ge.trans h)
    obtain rfl : S = T := ht.antisymm (by simp [e])
    exact incl_refl _
  | succ => rw [symbol_succ, incl_cup, symbol_succ]

lemma pull_symbol (f : Fin r → Γ(X, ⊤)) (h : locus f ⊆ S)
    (g : Y ⟶ X) {T : Set Y} (ht : g ⁻¹' S ⊆ T) :
    pull g ht (symbol z f h) =
      symbol (z.pull g) (fun i => g.appTop (f i))
        ((locus_map f g).le.trans ((Set.preimage_mono h).trans ht)) := by
  induction r generalizing S T with
  | zero =>
    rw [symbol_zero, symbol_zero]
    erw [pull_full, Et.pullH_constClass]
  | succ r ih =>
    have h' : locus (fun i => g.appTop (f i)) ⊆ T :=
      (locus_map f g).le.trans ((Set.preimage_mono h).trans ht)
    rw [symbol_succ, symbol_succ,
      pull_cup g _ _ _ (locus_map (fun i : Fin r => f i.castSucc) g).ge
        (van_map g (f (Fin.last r))).ge
        ((locus_succ (fun i => g.appTop (f i))).ge.trans h'), ih, pull_eqn]

lemma symbol_lower {m} (f : Fin r → Γ(X, ⊤)) (h : locus f ⊆ S) (d : m ∣ n) :
    symbol (z.lower d) f h = post (ZMod.castHom d (ZMod m)) (symbol z f h) := by
  induction r generalizing S with
  | zero =>
    rw [symbol_zero, symbol_zero]
    erw [post_full, Et.post_constClass,
      show (ZMod.castHom d (ZMod m)).toAddMonoidHom 1 = 1 from map_one (ZMod.castHom d _)]
  | succ r ih => rw [symbol_succ, symbol_succ, post_cup, ih, eqn_lower]

lemma symbol_twist (f : Fin r → Γ(X, ⊤)) (h : locus f ⊆ S) (a : (ZMod n)ˣ) :
    symbol (z.twist a) f h = (↑a⁻¹ : ZMod n)^r • symbol z f h := by
  induction r generalizing S with
  | zero => rw [symbol_zero, symbol_zero, pow_zero, one_smul]
  | succ r ih =>
    rw [symbol_succ, symbol_succ, ih, eqn_twist, map_smul, map_smul,
      LinearMap.smul_apply, smul_smul, pow_succ']

/-- Equations for an ideal sheaf (at all stalks). -/
def Cuts (f : Fin r → Γ(X, ⊤)) (I : X.IdealSheafData) : Prop :=
  ∀ x, I.stalk x = Ideal.span (Set.range fun i => X.presheaf.Γgerm x (f i))

end EtaleSupport

namespace CycleClass

open EtaleSupport

variable {k : Type} [Field k] {n : ℕ}

/-! ### Local tests for the class of a prime -/

namespace etale

variable (z : KummerRoot n k) (X : SchFT k) (r : ℕ) (x : X.X)

/-- Normalization of the fundamental class of a prime, tested on smooth
patches of the support with equations for the reduced structure. -/
def Normalized (v : H (ZMod n) (closure {x}) (2*r)) : Prop :=
  ∀ {U : Scheme.{0}} (j : U ⟶ X.X) [IsOpenImmersion j] (I : U.IdealSheafData)
    [Smooth (I.subschemeι ≫ j ≫ X.π)]
    (hr : (I.support : Set U) = j ⁻¹' closure {x})
    (f : Fin r → Γ(U, ⊤)) (_ : Cuts f I)
    (hl : locus f = I.support),
    EtaleSupport.pull j hr.ge v = symbol (z.sp.pull (j ≫ X.π)) f hl.le

/-- Supported class of a prime (junk outside smooth schemes, etc).
`LocalEtaleClass` gives existence and uniqueness, so this can be read
purely via the normalization. -/
def supported : H (ZMod n) (closure {x}) (2*r) :=
  Classical.epsilon (Normalized z X r x)

/-- Étale cycle class, finite coefficients. -/
def cl : (etale k (ZMod n)).Cl :=
  fun Y a => cycleLift Y a (fun y _ => EtaleSupport.forget (supported z Y a y))

lemma cl_prime (hx : Order.coheight x = r) :
    cl z X r (.prime x hx) = EtaleSupport.forget (supported z X r x) :=
  cycleLift_prime X r (fun y _ => EtaleSupport.forget (supported z X r y)) x hx

end etale

open etale in
class LocalEtaleClass : Prop where
  existence {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}
    (z : KummerRoot n k) (X : SchFT k) [Smooth X.π]
    (r : ℕ) (x : X.X) (hx : Order.coheight x = r) :
    (∃! v, Normalized z X r x v) ∧
    Function.Bijective (fun a : ZMod n => a • supported z X r x) ∧
    ∀ i, i < (2*r : ℤ) → Subsingleton (H (ZMod n) (closure {x}) i)
  /-- Test equations on at least one dense smooth patch. -/
  patch {k : Type} [Field k] [IsAlgClosed k] (X : SchFT k) [Smooth X.π]
    (r : ℕ) (x : X.X) (hx : Order.coheight x = r) :
    ∃ (U : Scheme.{0}) (j : U ⟶ X.X) (_ : IsOpenImmersion j) (_ : x ∈ Set.range j)
      (I : U.IdealSheafData) (f : Fin r → Γ(U, ⊤)),
      Smooth (I.subschemeι ≫ j ≫ X.π) ∧
      (I.support : Set U) = j ⁻¹' closure {x} ∧ Cuts f I ∧ locus f = I.support

namespace etale

variable [IsAlgClosed k] [LocalEtaleClass]
  (z : KummerRoot n k) (X : SchFT k) [Smooth X.π]
  (r : ℕ) (x : X.X) (hx : Order.coheight x = r)

include hx

lemma normalized : Normalized z X r x (supported z X r x) :=
  Classical.epsilon_spec (LocalEtaleClass.existence z X r x hx).1.exists

lemma normalized_iff (v) : Normalized z X r x v ↔ v = supported z X r x :=
  ⟨fun h => (LocalEtaleClass.existence z X r x hx).1.unique h (normalized z X r x hx),
    fun h => h ▸ normalized z X r x hx⟩

lemma supported_lower {m} (d : m ∣ n) :
    supported (z.lower d) X r x = post (ZMod.castHom d (ZMod m)) (supported z X r x) := by
  symm
  rw [← normalized_iff _ _ _ _ hx]
  intro U j _ I _ hr f hf hl
  rw [← post_pull, normalized z X r x hx j I hr f hf hl,
    ← KummerRoot.lower_sp, ← KummerRoot.lower_pull, symbol_lower]

lemma supported_twist (a : (ZMod n)ˣ) :
    supported (z.twist a) X r x = (↑a⁻¹ : ZMod n)^r • supported z X r x := by
  symm
  rw [← normalized_iff _ _ _ _ hx]
  intro U j _ I _ hr f hf hl
  rw [map_smul, normalized z X r x hx j I hr f hf hl,
    ← KummerRoot.twist_sp, ← KummerRoot.twist_pull, symbol_twist]

omit hx

lemma cl_lower {m} (d : m ∣ n) (c : X.Cycles r) :
    cl (z.lower d) X r c =
      (Et.post X.X (ZMod.castHom d (ZMod m)).toAddMonoidHom).H (2*r) (cl z X r c) := by
  induction c using cycle_induction with
  | prime x hx => rw [cl_prime, cl_prime, supported_lower _ _ _ _ hx, forget_post]
  | zero => rw [map_zero, map_zero, map_zero]
  | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]
  | neg _ ha => rw [map_neg, map_neg, map_neg, ha]

lemma cl_twist (a : (ZMod n)ˣ) (c : X.Cycles r) :
    cl (z.twist a) X r c = (↑a⁻¹ : ZMod n)^r • cl z X r c := by
  induction c using cycle_induction with
  | prime x hx => rw [cl_prime, cl_prime, supported_twist _ _ _ _ hx, map_smul]
  | zero => rw [map_zero, map_zero, smul_zero]
  | add _ _ ha hb => rw [map_add, map_add, smul_add, ha, hb]
  | neg _ ha => rw [map_neg, map_neg, smul_neg, ha]

end etale

/-! ### Integral class -/

namespace etaleZ

variable {ℓ : ℕ} [Fact ℓ.Prime] (z : EtBasis ℓ k)

/-- Integral étale cycle class, as projective limit of finite-level
classes; junk outside smooth. See `level_cl`. -/
def cl : (etaleZ k ℓ).Cl :=
  fun X r => Classical.epsilon fun f => ∀ c a,
    level ℓ a X (2*r) (f c) = etale.cl (z.atLevel a) X r c

variable [IsAlgClosed k] [LocalEtaleClass] (X : SchFT k) [Smooth X.π] (r : ℕ)

lemma level_cl (a : ℕ) (c : X.Cycles r) :
    level ℓ a X (2*r) (cl z X r c) = etale.cl (z.atLevel a) X r c := by
  have hex : ∃ f : X.Cycles r →+ (etaleZ k ℓ).g X (2*r),
      ∀ c a, level ℓ a X (2*r) (f c) = etale.cl (z.atLevel a) X r c := by
    let g (c : X.Cycles r) : (etaleZ k ℓ).g X (2*r) :=
      ⟨fun a => etale.cl (z.atLevel a) X r c, fun {a b} h => by
        have e := etale.cl_lower (z.atLevel b) X r (pow_dvd_pow ℓ h) c
        rw [z.compat h] at e
        exact e.symm⟩
    exact ⟨⟨⟨g,level_ext ℓ fun a => map_zero (etale.cl (z.atLevel a) X r)⟩,
      fun x y => level_ext ℓ fun a => map_add (etale.cl (z.atLevel a) X r) x y⟩, fun _ _ => rfl⟩
  exact Classical.epsilon_spec hex c a

lemma cl_twist (u : ℤ_[ℓ]ˣ) (c : X.Cycles r) :
    cl (z.twist u) X r c = (↑u⁻¹ : ℤ_[ℓ])^r • cl z X r c := by
  apply level_ext ℓ
  intro a
  rw [level_cl, EtBasis.twist_atLevel, etale.cl_twist, map_smulₛₗ,
    level_cl, map_pow, ← map_inv]
  rfl

end etaleZ

end CycleClass

end OAI.NumberTheory.Transcendence.PeriodRelations
