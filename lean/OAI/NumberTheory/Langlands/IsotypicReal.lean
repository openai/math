module

public import OAI.NumberTheory.Langlands.Inflation
public import OAI.NumberTheory.Langlands.TimeMode.ModeDual
public import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.XParity
import OAI.NumberTheory.Langlands.HilbRep.ModeDecomp

/-!
# Real isotypic subspaces

Identify conjugate pairs of modes with real isotypic subspaces.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Function _root_.Representation

variable {G : Type} [Group G] [TopologicalSpace G]

namespace TimeMode

/-- Realification of a mode. -/
def overReal (p : TimeMode G) : FRep ℝ (TimeGroup G) :=
  FRep.of
  { toFun := fun z => (p.act z).restrictScalars ℝ
    map_one' := by rw [map_one]; rfl
    map_mul' := fun _ _ => by rw [map_mul]; rfl }

theorem exists_conjugate (p : TimeMode G) :
    ∃ e : p.Space ≃ₗ⋆[ℂ] p.dual.Space, ∀ z, Semiconj e (p.act z) (p.dual.act z) := by
  have h := p.dual.irred_iso
  rw [p.irred_dual] at h
  exact p.urep.rep_UNITARY.anti_dual
    ((p.irred_iso.dual.symm.trans p.irred.rep_dual.symm).trans h)

variable {X Y : FRep ℝ (TimeGroup G)} {p : TimeMode G}

/-- Every mode has a simple real constituent. -/
theorem exists_simple_real (p : TimeMode G) :
    ∃ X : FRep ℝ (TimeGroup G), X.Simple ∧ X.Embeds p.overReal := by
  obtain ⟨S,h⟩ := p.overReal.exists_simple_sub
    ((FRep.dim_pos_iff _).mpr p.simple.nontrivial)
  exact ⟨_, h, p.overReal.embeds_sub S⟩

theorem iSup_ranges (hx : X.Simple) (he : X.Embeds p.overReal) :
    (⨆ i : X.Hom p.overReal, i.range) = ⊤ := by
  let S := ⨆ i : X.Hom p.overReal, i.range
  have sm (c : ℂ) (x : p.Space) (hx : x ∈ S.toSubmodule) :
      c • x ∈ S.toSubmodule := by
    rw [Subrepresentation.toSubmodule_iSup] at hx
    refine Submodule.iSup_induction _ hx (motive := fun x : p.Space => c • x ∈ S.toSubmodule)
      ?_ (by rw [smul_zero]; exact zero_mem _) (by intros; rw [smul_add]; exact add_mem ‹_› ‹_›)
    rintro i _ ⟨x,rfl⟩
    let u : X →ₗ[ℝ] p.Space := i.toLinearMap
    let j : X.Hom p.overReal := ⟨c • u, by
      intro z; ext y
      change c • u (X.ρ z y) = p.act z (c • u y)
      rw [map_smul, show u (X.ρ z y) = p.act z (u y) from
        LinearMap.congr_fun (i.isIntertwining' z) y]⟩
    exact (le_iSup (fun j : X.Hom p.overReal => j.range) j) ⟨x,rfl⟩
  let T : p.rep.Subrep :=
    ⟨⟨S.toSubmodule.toAddSubmonoid, sm⟩, S.apply_mem_toSubmodule⟩
  rcases p.simple.eq_bot_or_top T with h|h
  · have := hx.nontrivial
    obtain ⟨x,x0⟩ := exists_ne (0 : X)
    obtain ⟨i,hi⟩ := he
    have : i x ∈ S := (le_iSup (fun j : X.Hom p.overReal => j.range) i) ⟨x,rfl⟩
    have : (i x : p.rep) ∈ T := this
    rw [h] at this
    exact (x0 (hi (by rw [map_zero]; exact this))).elim
  · exact top_unique fun x _ => show (x : p.rep) ∈ T by rw [h]; trivial

theorem semisimple_real (p : TimeMode G) : p.overReal.Semisimple := by
  obtain ⟨X,hx,he⟩ := p.exists_simple_real
  exact FRep.semisimple_of_iSup (fun i => hx.semisimple.range i) (iSup_ranges hx he)

theorem unique_simple_real (hx : X.Simple) (hy : Y.Simple)
    (he : X.Embeds p.overReal) (he' : Y.Embeds p.overReal) :
    X.Iso Y := by
  by_contra h
  obtain ⟨i,hi⟩ := he'
  obtain ⟨π,hπ⟩ := p.semisimple_real.exists_leftInverse i hi
  have hker : ⊤ ≤ π.ker := by
    rw [← iSup_ranges hx he]
    apply iSup_le
    rintro j _ ⟨x,rfl⟩
    show (π.comp j) x = 0
    rw [hx.hom_eq_zero hy h (π.comp j)]; rfl
  have := hy.nontrivial
  obtain ⟨y,y0⟩ := exists_ne (0 : Y)
  exact y0 ((hπ y).symm.trans (show i y ∈ π.ker from hker trivial))

theorem dual_real (p : TimeMode G) : p.overReal.Iso p.dual.overReal := by
  obtain ⟨e,he⟩ := p.exists_conjugate
  let i : p.Space ≃ₗ[ℝ] p.dual.Space :=
    { e with
      map_smul' := fun r x => by
        change e (r • x) = r • e x
        simpa using e.map_smulₛₗ (r : ℂ) x }
  exact ⟨FRep.Equiv.mkOf _ _ i he⟩

end TimeMode

namespace HilbRep

variable {H : HilbRep (TimeGroup G)} {p : TimeMode G}

/-- The pair of conjugate modes on an orbit, summed. -/
abbrev pair (H : HilbRep (TimeGroup G)) (p : TimeMode G) := H.mode p ⊔ H.mode p.dual

/-- Underlying real representation. -/
def overReal (H : HilbRep (TimeGroup G)) : Representation ℝ (TimeGroup G) H where
  toFun z := (H.rep z).restrictScalars ℝ
  map_one' := by rw [map_one]; rfl
  map_mul' := fun _ _ => by rw [map_mul]; rfl

/-- Real isotypic subspace, for a simple real representation X. -/
def isotypicReal (H : HilbRep (TimeGroup G)) (X : FRep ℝ (TimeGroup G)) : Submodule ℝ H :=
  ⨆ f : IntertwiningMap X.ρ H.overReal, f.toLinearMap.range

private lemma core (f : p.Space →ₗ[ℝ] H) (hf : ∀ z, Semiconj f (p.act z) (H.ρ z)) (x) :
    f x - Complex.I • f (Complex.I • x) ∈ H.mode p := by
  let I := Complex.I
  let k : p.Space →ₗ[ℝ] H :=
    { toFun := fun x => f x - I • f (I • x)
      map_add' := by intros; simp_rw [smul_add, map_add, smul_add]; abel
      map_smul' := by intros; rw [smul_comm I, map_smul, map_smul, smul_comm I]; simp [smul_sub] }
  have ki (y) : k (I • y) = I • k y := by
    change f _ - _ = I • (_ - _)
    rw [smul_sub]
    simp only [smul_smul, I, Complex.I_mul_I, neg_smul, one_smul, map_neg, smul_neg]
    abel
  let g : p.Space →ₗ[ℂ] H :=
    { k with
      map_smul' := by
        intro c y
        change k (c • y) = c • k y
        rw [← Complex.re_add_im c, add_smul, add_smul, mul_smul, mul_smul,
            map_add, Complex.coe_smul, Complex.coe_smul, map_smul, map_smul,
            ki, Complex.coe_smul, Complex.coe_smul] }
  let g' : H.From p.urep := From.mk g fun z y => by
    change f _ - I • _ = H.ρ z (_ - _)
    rw [← (p.act z).map_smul, hf z, hf z, map_sub, (H.ρ z).map_smul]
  exact H.mem_isotypic _ g' x

private lemma from_pair (f : p.Space →ₗ[ℝ] H)
    (hf : ∀ z, Semiconj f (p.act z) (H.ρ z)) (x) :
    f x ∈ H.pair p := by
  have h := p.dual.exists_conjugate
  rw [p.dual_dual] at h
  obtain ⟨e,he⟩ := h
  let i : p.dual.Space →ₗ[ℝ] p.Space :=
    { e with
      map_smul' := fun r x => by
        change e (r • x) = r • e x
        simpa using e.map_smulₛₗ (r : ℂ) x }
  obtain ⟨x,rfl⟩ := e.surjective x
  have plus := core (f.comp i) (fun z y => by
    change f (e _) = _
    rw [he z, hf z]
    rfl) x
  change f (e x) - Complex.I • f (e _) ∈ _ at plus
  rw [e.map_smulₛₗ, Complex.conj_I, neg_smul, map_neg, smul_neg, sub_neg_eq_add] at plus
  have h := Submodule.add_mem_sup (core f hf (e x)) plus
  rw [sub_add_add_cancel, ← two_smul ℂ] at h
  exact (Submodule.smul_mem_iff _ two_ne_zero).mp h

variable (H) {X : FRep ℝ (TimeGroup G)}

lemma mode_le_isotypicReal (hx : X.Simple) (he : X.Embeds p.overReal) :
    (H.mode p).restrictScalars ℝ ≤ H.isotypicReal X := by
  rw [mode, Isotypic, Submodule.restrictScalars_iSup]
  apply iSup_le
  intro f
  let g : IntertwiningMap p.overReal.ρ H.overReal :=
    ⟨f.toLinearMap.restrictScalars ℝ, fun z => LinearMap.ext fun x => From.apply_act f z x⟩
  have h : (⊤ : p.overReal.Subrep).toSubmodule ≤
      (H.isotypicReal X).comap g.toLinearMap := by
    rw [← TimeMode.iSup_ranges hx he, Subrepresentation.toSubmodule_iSup]
    apply iSup_le
    rintro i _ ⟨x,rfl⟩
    change (g.comp i) x ∈ H.isotypicReal X
    exact Submodule.mem_iSup_of_mem (g.comp i) ⟨x,rfl⟩
  rintro _ ⟨x,rfl⟩
  exact h (show (x : p.overReal) ∈ _ from trivial)

/-- The conjugate pair *is* one real isotypic subspace. -/
theorem isotypicReal_eq (hx : X.Simple) (he : X.Embeds p.overReal) :
    H.isotypicReal X = (H.pair p).restrictScalars ℝ := by
  apply le_antisymm
  · obtain ⟨i,hi⟩ := he
    obtain ⟨π,hπ⟩ := p.semisimple_real.exists_leftInverse i hi
    apply iSup_le
    rintro f _ ⟨x,rfl⟩
    rw [← hπ x]
    exact from_pair (f.comp π).toLinearMap
      (fun z y => LinearMap.congr_fun ((f.comp π).isIntertwining' z) y) (i x)
  · rw [pair, Submodule.restrictScalars_sup]
    exact sup_le (H.mode_le_isotypicReal hx he)
      (H.mode_le_isotypicReal hx (he.trans p.dual_real.embeds))

variable {H}

/-- No other nonzero real isotypic subspaces. -/
theorem TimeDecomp.exists_embeds (d : H.TimeDecomp) (hu : H.Unitary)
    (hx : X.Simple) (hn : H.isotypicReal X ≠ ⊥) :
    ∃ p : TimeMode G, X.Embeds p.overReal := by
  by_contra! h
  apply hn
  apply bot_unique
  apply iSup_le
  rintro f _ ⟨x,rfl⟩
  show f x = 0
  apply d.sum.linearIsometryEquiv.injective
  rw [map_zero]
  ext1
  funext i
  let g : X.Hom i.1.overReal :=
    { toFun y := d.sum.linearIsometryEquiv (f y) i
      map_add' := fun _ _ => by rw [map_add, map_add]; rfl
      map_smul' := fun r y => by
        rw [map_smul]
        have h : d.sum.linearIsometryEquiv (r • f y) i =
            r • d.sum.linearIsometryEquiv (f y) i := by
          rw [← Complex.coe_smul, map_smul]
          exact Complex.coe_smul _ _
        exact h
      isIntertwining' := fun z => LinearMap.ext fun y => by
        change d.sum.linearIsometryEquiv (f _) i = _
        rw [show f (X.ρ z y) = H.ρ z (f y) from LinearMap.congr_fun (f.isIntertwining' z) y,
          d.coord_act hu]
        rfl }
  have hg : g = 0 := not_ne_iff.mp fun h' => h i.1 ⟨g,hx.injective h'⟩
  show g x = 0
  rw [hg]
  rfl

open scoped InnerProductSpace

/-- Hilbert sum over duality orbits of modes, i.e. pairs equal on
an orbit, orthogonal across orbits, dense sum and each complete (even
finite dimensional). -/
structure PairDecomp (H : HilbRep (TimeGroup G)) : Prop where
  dual (p : TimeMode G) : H.pair p.dual = H.pair p
  orthogonal {p q : TimeMode G} : p ≠ q → p ≠ q.dual → H.pair p ⟂ H.pair q
  dense : Dense (↑(⨆ p, H.pair p) : Set H)
  finite (p : TimeMode G) : FiniteDimensional ℂ (H.pair p)
  stable (p : TimeMode G) : H.Stable (H.pair p)

/-- Hilbert sum by pairs, one per duality orbit. -/
theorem TimeDecomp.pairDecomp (d : H.TimeDecomp) (hu : H.Unitary) :
    H.PairDecomp where
  dual p := by rw [pair, TimeMode.dual_dual, sup_comm]
  orthogonal hpq hpq' :=
    Submodule.isOrtho_sup_left.mpr
      ⟨Submodule.isOrtho_sup_right.mpr ⟨hu.orthogonal_mode hpq, hu.orthogonal_mode hpq'⟩,
      Submodule.isOrtho_sup_right.mpr
        ⟨hu.orthogonal_mode (mt (TimeMode.dual_eq_iff ..).mp hpq'),
        hu.orthogonal_mode (TimeMode.dual_injective.ne hpq)⟩⟩
  dense := Dense.mono (SetLike.coe_subset_coe.mpr (iSup_mono fun _ => le_sup_left)) d.denseModes
  finite p := by have := d.finiteDimensional_mode hu; unfold pair; infer_instance
  stable p := by
    intro z x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.add_mem_sup (H.stable_isotypic _ z ha) (H.stable_isotypic _ z hb)

end HilbRep
end OAI.NumberTheory.Langlands
