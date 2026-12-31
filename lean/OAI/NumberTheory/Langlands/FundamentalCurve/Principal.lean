module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FppfClosed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Joint
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Away

/-!
# Principal refinement over closed tests
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve


open IsLocalization

universe u
variable {R : Type u} [CommRing R]

private theorem composite_principal {S T : Type*} [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (x : R) (y : S) [Away x S] [Away y T] : ∃ z : R, Away z T :=
  ⟨_, Away.mul_of_associated x _ y (Away.associated_sec_fst x y)⟩

theorem FppfClosed.away (h : FppfClosed R) (x : R) (S : Type u)
    [CommRing S] [Algebra R S] [Away x S] : FppfClosed S := by
  intro y T _ _ _
  let := ((algebraMap S T).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S T := .of_algebraMap_eq' rfl
  obtain ⟨z, _⟩ := composite_principal (T := T) x y
  exact h z T

theorem FppfClosed.split (h : FppfClosed R) {T : Type u} [CommRing T] [Algebra R T] {n : ℕ}
    (b : Module.Basis (Fin (n+1)) R T) : Nonempty (T →ₐ[R] R) := by
  have : Away (1 : R) R :=
    away_of_isUnit_of_bijective R isUnit_one Function.bijective_id
  exact h 1 R T n b

namespace Sites
open CategoryTheory

variable {k : Type} [CommRing k] {U V W : Aff k}
variable {D : Display k} {X Y : D.Test}

theorem principal_id_one (U : Aff k) : IsPrincipal (𝟙 U) 1 := by
  unfold IsPrincipal
  exact away_of_isUnit_of_bijective _ isUnit_one Function.bijective_id

theorem IsPrincipal.comp_exists {f : U ⟶ V} {g : V ⟶ W} {x y}
    (hf : IsPrincipal f x) (hg : IsPrincipal g y) : ∃ z, IsPrincipal (f ≫ g) z := by
  let := (coeff f).toRingHom.toAlgebra
  let := (coeff g).toRingHom.toAlgebra
  let := (coeff (f ≫ g)).toRingHom.toAlgebra
  have : IsScalarTower W.unop V.unop U.unop := .of_algebraMap_eq (fun _ => rfl)
  have : Away x U.unop := hf
  have : Away y V.unop := hg
  exact composite_principal (T := U.unop) y x

theorem IsPrincipal.fppfClosed {f : U ⟶ V} {x} (hf : IsPrincipal f x)
    (hc : FppfClosed V.unop) : FppfClosed U.unop := by
  let := (coeff f).toRingHom.toAlgebra
  have : Away x U.unop := hf
  exact hc.away x _

theorem PositiveFree.section_of_fppfClosed {f : U ⟶ V} (hf : PositiveFree f)
    (hc : FppfClosed V.unop) : ∃ g, g ≫ f = 𝟙 V := by
  let := (coeff f).toRingHom.toAlgebra
  have : IsScalarTower k V.unop U.unop :=
    .of_algebraMap_eq fun x => ((coeff f).commutes x).symm
  obtain ⟨n, ⟨b⟩⟩ := hf
  obtain ⟨g⟩ := hc.split b
  use (CommAlgCat.ofHom (g.restrictScalars k)).op
  apply Quiver.Hom.unop_inj
  ext x
  exact g.commutes x

theorem Cartesian.section_of_fppfClosed {f : Y ⟶ X} (hf : Cartesian f)
    (hp : PositiveFree (baseMap f)) (hc : FppfClosed X.base.unop) : ∃ g, g ≫ f = 𝟙 X := by
  obtain ⟨g, hg⟩ := hp.section_of_fppfClosed hc
  exact ⟨_, hf.lift_fac (𝟙 X) g (by simpa using hg.symm)⟩

variable [IsSite D]

private theorem principal_aux {S : Sieve X} (h : Built S) :
    ∀ (Y : D.Test) (g : Y ⟶ X) (_ : FppfClosed Y.base.unop) (y : Y.base.space),
      ∃ (Z : D.Test) (f : Z ⟶ Y) (z : Z.base.space) (x : Y.base.unop),
        Cartesian f ∧ spaceMap (baseMap f) z = y ∧ IsPrincipal (baseMap f) x ∧ S (f ≫ g) := by
  induction h with
  | leaf h =>
    intro Y g _ y
    exact ⟨Y, 𝟙 Y, y, 1, .id _, by simp, by simpa using principal_id_one _,
      by simpa using Sieve.downward_closed _ h g⟩
  | node c _ ih =>
    intro Y g hc y
    rcases (c.pull g).basic with hp|⟨⟨⟨i⟩, _⟩, hi⟩
    · obtain ⟨i, y', rfl⟩ := hp.joint y
      obtain ⟨a, _, ha⟩ := hp
      obtain ⟨Z, f, z, _, hcart, e, hf, hs⟩ :=
        ih i _ (c.snd g i) ((ha i).fppfClosed hc) y'
      obtain ⟨x, hx⟩ := hf.comp_exists (ha i)
      refine ⟨Z, f ≫ _, z, x, hcart.comp ((c.pull g).cartesian i), ?_, by simpa using hx, ?_⟩
      · rw [← e]; simp
      · rw [Category.assoc, (c.square g i).w, ← Category.assoc]
        exact hs
    · obtain ⟨r, hr⟩ := ((c.pull g).cartesian i).section_of_fppfClosed (hi i) hc
      obtain ⟨Z, f, z, x, hcart, e, hf, hs⟩ := ih i Y (r ≫ c.snd g i) hc y
      refine ⟨Z, f, z, x, hcart, e, hf, ?_⟩
      simpa [← (c.square g i).w, reassoc_of% hr] using hs

variable {P : ∀ ⦃Y⦄, (Y ⟶ X) → Prop}

/-- On a test already closed under fppf lifting, "locally" uses only Zariski covers.
Formulated strongly, e.g. so one can use the canonical principal localizations. -/
theorem Locally.principal_finset (h : Locally X P) (hc : FppfClosed X.base.unop) :
    ∃ s : Finset X.base.unop, Ideal.span (s : Set X.base.unop) = ⊤ ∧ ∀ x ∈ s, ∀ ⦃Y⦄ (f : Y ⟶ X),
      IsUnit (coeff (baseMap f) x) → (whereSieve X P) f := by
  let G : Set X.base.unop := {x | ∀ ⦃Y⦄ (f : Y ⟶ X),
    IsUnit (coeff (baseMap f) x) → (whereSieve X P) f}
  suffices Ideal.span G = ⊤ by
    obtain ⟨s, hs, e⟩ := (Ideal.span_eq_top_iff_finite _).mp this
    exact ⟨s, e, fun _ hx => hs hx⟩
  by_contra! hG
  obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal _ hG
  let p : X.base.space := ⟨I, hI.isPrime⟩
  obtain ⟨Z, g, z, x, cg, e, pg, hg⟩ := principal_aux (.of_mem h) X (𝟙 X) hc p
  rw [Category.comp_id] at hg
  have hn : x ∉ I := pg.space_range.le (show p ∈ _ from ⟨z, e⟩)
  apply hn
  apply hle
  apply Ideal.subset_span
  intro Y f hf
  obtain ⟨l, hl⟩ := IsPrincipal.exists_lift (f := (baseMap g).unop) pg (baseMap f).unop hf
  rw [← cg.lift_fac f l.op (Quiver.Hom.unop_inj hl.symm)]
  exact Sieve.downward_closed _ hg _

theorem Locally.principal (h : Locally X P) (hc : FppfClosed X.base.unop) :
    ∃ c : BasicCover X, PrincipalCover (fun i => baseMap (c.f i)) ∧
      ∀ i, (whereSieve X P) (c.f i) := by
  obtain ⟨s, hs, h⟩ := h.principal_finset hc
  have hp : AffBasic (fun i : s => (toAway _ i.val).op) :=
    .inl ⟨_, by simpa using hs, fun i => principal_toAway _ i.val⟩
  have hi (i : s) : IsPrincipal (baseMap ((BasicCover.lift X hp).f i)) i.val := by
    rw [BasicCover.base_lift]; exact principal_toAway _ _
  refine ⟨BasicCover.lift X hp, ⟨fun i : s => i.val, ?_, hi⟩, fun (i : s) => ?_⟩
  · change Ideal.span (Set.range (fun i : s => i.val)) = ⊤
    simpa using hs
  · exact h _ i.property _ (IsPrincipal.map_unit (f := Quiver.Hom.unop _) (hi i))

end Sites
end OAI.NumberTheory.Langlands.FundamentalCurve
