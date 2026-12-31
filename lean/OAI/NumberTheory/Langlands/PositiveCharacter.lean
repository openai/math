module

public import OAI.NumberTheory.Langlands.WD.FssOps
public import OAI.NumberTheory.Langlands.FRep.Char

/-!
# Characters on positive degrees
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open WeilDegree

variable {k : Type} {W : Type*} [Field k]
  [Group W] [TopologicalSpace W] [WeilDegree W]


section Cofinal

variable {G : Type*} [Group G]

/-- If each g can be left translated into S with the same translation
preserving S, tests on S suffice for characters. -/
def LeftCofinal (S : Set G) : Prop :=
  ∀ g, ∃ x, x * g ∈ S ∧ ∀ y ∈ S, x * y ∈ S

namespace LeftCofinal

open Module Function

theorem mem_span {A : Type*} [Ring A] [Algebra k A] [FiniteDimensional k A]
    {S : Set G} (h : LeftCofinal S) (φ : G →* A) (g : G) :
    φ g ∈ Submodule.span k (φ '' S) := by
  let V := Submodule.span k (φ '' S)
  obtain ⟨x, hx, hS⟩ := h g
  let f := LinearMap.mulLeft k (φ x)
  have hm (y : G) (hy : x * y ∈ S) : f (φ y) ∈ V :=
    Submodule.subset_span ⟨x * y, hy, map_mul φ x y⟩
  have hf : V ≤ V.comap f := Submodule.span_le.mpr (by
    rintro _ ⟨y, hy, rfl⟩
    exact hm y (hS y hy))
  let F : End k V := f.restrict (fun _ hz => hf hz)
  have hi : Injective f := fun _ _ he => (Group.isUnit x |>.map φ).mul_right_inj.mp he
  have hi' : Injective F := fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he))
  obtain ⟨z, hz⟩ := LinearMap.injective_iff_surjective.mp hi' ⟨_, hm g hx⟩
  have he : ↑z = φ g := hi (congrArg Subtype.val hz)
  exact he ▸ z.property

theorem test_linear {A B V : Type*} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    [FiniteDimensional k A] [FiniteDimensional k B] [AddCommGroup V] [Module k V]
    {S : Set G} (h : LeftCofinal S)
    (φ : G →* A) (ψ : G →* B) (t : A →ₗ[k] V) (u : B →ₗ[k] V)
    (he : ∀ g ∈ S, t (φ g) = u (ψ g)) (g : G) : t (φ g) = u (ψ g) := by
  suffices hs : ∀ p ∈ Submodule.span k ((φ.prod ψ) '' S), t p.1 = u p.2 from
    hs _ (h.mem_span (φ.prod ψ) g)
  intro p hp
  induction hp using Submodule.span_induction with
  | mem p hp => obtain ⟨x, hx, rfl⟩ := hp; exact he x hx
  | zero => simp
  | add p q _ _ ih jh => simp [ih, jh]
  | smul a p _ ih => simp [ih]

theorem char_eq {S : Set G} (h : LeftCofinal S)
    {X Y : FRep k G} (he : ∀ g ∈ S, X.char g = Y.char g) : X.char = Y.char :=
  funext (h.test_linear X.ρ Y.ρ (LinearMap.trace k X) (LinearMap.trace k Y) he)

variable (W)

theorem deg_gt (n : ℤ) : LeftCofinal {g : W | n < deg g} := by
  intro g
  obtain ⟨x, hx⟩ := deg_surjective (W := W) (max 0 (n + 1 - deg g))
  refine ⟨x, ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq, deg_mul, hx]
    omega
  · intro y hy
    simp only [Set.mem_ofPred_eq, deg_mul, hx] at *
    omega

theorem deg_lt (n : ℤ) : LeftCofinal {g : W | deg g < n} := by
  intro g
  obtain ⟨x, hx⟩ := deg_surjective (W := W) (min 0 (n - 1 - deg g))
  refine ⟨x, ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq, deg_mul, hx]
    omega
  · intro y hy
    simp only [Set.mem_ofPred_eq, deg_mul, hx] at *
    omega

end LeftCofinal

end Cofinal

namespace FRep

variable {X Y : FRep k W}

theorem char_eq_iff_pos : X.char = Y.char ↔ ∀ g, 0 < deg g → X.char g = Y.char g :=
  ⟨fun h g _ => congrFun h g, (LeftCofinal.deg_gt W 0).char_eq⟩

theorem char_eq_iff_neg : X.char = Y.char ↔ ∀ g, deg g < 0 → X.char g = Y.char g :=
  ⟨fun h g _ => congrFun h g, (LeftCofinal.deg_lt W 0).char_eq⟩

variable [CharZero k]

theorem Semisimple.iso_iff_char_pos (hx : X.Semisimple) (hy : Y.Semisimple) :
    X.Iso Y ↔ ∀ g, 0 < deg g → X.char g = Y.char g :=
  (hx.iso_iff_char_eq hy).trans char_eq_iff_pos

theorem fss_iso_iff_char (hx : X.OpenKer) (hy : Y.OpenKer) :
    (X.fss hx).Iso (Y.fss hy) ↔ X.char = Y.char := by
  rw [(semisimple_fss hx).iso_iff_char_eq (semisimple_fss hy), char_fss, char_fss]

theorem fss_iso_ss (hx : X.OpenKer) : (X.fss hx).Iso X.ss := by
  rw [(semisimple_fss hx).iso_iff_char_eq (semisimple_ss X), char_fss, char_ss]

end FRep

namespace WD

-- WD uses small groups.
variable [CharZero k] {G : Type} [Group G] [TopologicalSpace G] [WeilDegree G]

theorem fss_r_iso_ss (D : WD k G) : D.fss.r.Iso D.r.ss := by
  rw [r_fss]; exact FRep.fss_iso_ss D.openKer

theorem fss_r_iso_iff_char (A B : WD k G) :
    A.fss.r.Iso B.fss.r ↔ A.r.char = B.r.char := by
  rw [r_fss, r_fss, FRep.fss_iso_iff_char]

end WD

end OAI.NumberTheory.Langlands
